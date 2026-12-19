# `cargo antt`

**Formal verification for a safe subset of Rust using [Aeneas](https://github.com/AeneasVerif/aeneas/tree/ab0f2177190919e93e9ad19ede397c239ab229eb) and Anthropic's [AnTT](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56) dependent type theory.**

Write contracts, refinement invariants, linear resource obligations, mathematical models, and automated proofs directly in Rust syntax. `cargo antt` translates executable Rust through Charon and Aeneas, checks linear ownership *before* loan erasure, emits explicit proof terms for the AnTT kernel (`0 holes`), and erases every annotation during normal `cargo build`.

> **Jump to:** [60-Second Taste](#60-second-taste) · [Architecture](#how-it-works) · [Verified Examples & Mutations](#whats-actually-verified) · [Proof Automation](#proof-automation-in-rust-syntax) · [Linear Ownership](#how-linear-ownership--exactly-once-settlement-work) · [Quickstart](#quickstart) · [Reference Manual](#contract--proof-authoring-reference) · [Trust Boundary](#trust-boundary--limitations)

> 🤖 AI wrote this README

---

## 60-Second Taste

From [`tests/meter/src/lib.rs`](tests/meter/src/lib.rs) — checked arithmetic, a refinement invariant on `&mut Meter`, and a linear permit that cannot be copied, forged, dropped, forgotten, or returned early:

```rust
use antt_macros::{consumes, ensures, invariant, key, linear, produces, requires, transfers, verify};

#[verify]
#[requires(a < u64::MAX)]
#[ensures(result == a + 1)]
pub fn increment(a: u64) -> u64 {
    a + 1
}

#[invariant(value.used <= value.capacity)]
pub struct Meter {
    pub used: u64,
    pub capacity: u64,
}

#[verify]
#[requires(m.used < m.capacity)]
#[ensures(result.used == old(m).used + 1)]
pub fn charge(m: &mut Meter) {
    m.used += 1;
}
```

And a linear resource protocol enforced over Rust moves before borrow erasure:

```rust
#[linear]
#[key([ value.amount ])]
#[invariant(value.amount <= 100)]
pub struct Permit {
    amount: u64,
}

#[verify]
#[produces]
#[requires(amount <= 100)]
#[ensures((result.amount == amount) && (events == [ Acquire([ amount ]) ]))]
pub fn issue(amount: u64) -> Permit { Permit { amount } }

#[verify]
#[consumes]
#[ensures((result == permit.amount) && (events == [ Release([ permit.amount ]) ]))]
pub fn redeem(permit: Permit) -> u64 { permit.amount }

#[verify]
#[requires(amount <= 100)]
#[ensures((result == amount) && (events == [ Acquire([ amount ]), Release([ amount ]) ]))]
pub fn process(amount: u64) -> u64 {
    let token = issue(amount);
    let moved = forward(token);
    redeem(moved)
}
```

The bare attributes come from [`macros/src/lib.rs`](macros/src/lib.rs) (`antt-macros`), a zero-dependency proc-macro crate that expands each attribute to `#[cfg_attr(antt, antt::<name>(...))]`. Normal `cargo build` erases them completely. Crates that prefer zero Cargo dependencies can still write `#[cfg_attr(antt, antt::verify, ...)]` directly.

Running `cargo antt` on the webhook delivery queue ([`examples/dispatch/rust`](examples/dispatch/rust/src/lib.rs)):

```text
Charon: dispatch  6 annotated functions
LLBC: 3 bodies with linear resources checked
Aeneas: 15 local definitions → examples/dispatch/rust/target/antt/src/Lib.antt
src/Spec.antt: 21 declaration(s) admitted, 0 rejected, 0 with holes
src/Lib.antt: 168 declaration(s) admitted, 0 rejected, 0 with holes
antt-project.json: 1 library checked together: 2 module(s), 189 declaration(s) admitted, 0 not, in 0.85 s
Verified r-Broker-claim, r-Delivery-settle, r-Delivery-drop, r-Broker-new, r-Broker-apply, r-Broker-run
```

Change `a < u64::MAX` to `a <= u64::MAX`, break `m.capacity = 0`, forge `Permit { amount }` outside `#[produces]`, or insert `std::mem::forget(delivery)` inside the worker, and `cargo antt` refuses verification.

---

## How It Works

### End-to-End Pipeline

```text
                                  Rust source
                                       │
                    ┌──────────────────┴──────────────────┐
                    │                                     │
             Executable Rust                Contracts & verification/*.rs
                    │                                     │
       rustc (antt-macros -> cfg(antt),        Rust proof frontend (syn)
       -Funsafe-code, -Coverflow-checks=yes)              │
                    │                              Typed logical IR
                  Charon                           + tactic synthesis
                    │                                     │
                   LLBC                                   │
                    │                                     │
    Linear ownership check (ownership.py)                 │
                    │                                     │
         Aeneas (-emit-pure-json)                         │
                    │                                     │
       Pure IR (aeneas.pure JSON v1)                      │
                    │                                     │
       Fail-closed decoder (pure.py)                      │
                    │                                     │
                    └──────────────────┬──────────────────┘
                                       │
                         AnTT emitter & contract gen
                     (emitter.py, contracts.py, Base.antt)
                                       │
                         Generated Spec.antt / Lib.antt
                                       │
                         AnTT kernel checker (0 holes)
                                       │
                           cargo antt (verified.json)
```

### Dual-Path Analysis from Charon LLBC

Why keep *both* Charon LLBC and Aeneas Pure IR? Because each preserves information the other discards:

```text
                         Charon LLBC
                              │
                ┌─────────────┴─────────────┐
                ▼                           ▼
      Linear ownership analysis          Aeneas
         (pre-loan-erasure)         functionalization
                │                    (-emit-pure-json)
                │                           │
      Resource obligations          Functional Pure IR
      & endpoint checks             (updated values +
                │                    backward continuations)
                └─────────────┬─────────────┘
                              ▼
                        AnTT backend
```

Charon's LLBC still exposes Rust moves, drops, forgets, and branch paths before loan erasure, which [`backend/ownership.py`](backend/ownership.py) walks to enforce linear obligations. Aeneas eliminates mutable borrows into updated values and backward continuations (e.g. `fn(Option<Delivery>) -> Broker`) and translates loops into functional helpers—data that LLBC alone does not give you.

### Architecture Overview

```mermaid
flowchart LR
    RS["Rust crate (cfg(antt))"] --> CH["Charon (LLBC)"]
    RS --> FE["Rust proof frontend (syn)"]
    CH --> OW["Linear ownership checker (ownership.py)"]
    CH --> AE["Aeneas (-backend lean -emit-pure-json)"]
    AE --> PJ["pure.json (aeneas.pure v1)"]
    PJ --> PD["Fail-closed decoder (pure.py)"]
    OW --> EM["AnTT emitter & contract gen"]
    PD --> EM
    FE --> EM
    EM --> AN["AnTT kernel (check --no-cache, 0 holes)"]
    AN --> VJ["verified.json"]
```

### Why Pure JSON Instead of `-backend antt` Inside Aeneas?

```text
Aeneas (OCaml, AnTT-free)  ──[-emit-pure-json]──▶  pure.json (v1)  ──[pure.py]──▶  AnTT backend
```

Rather than maintaining an experimental AnTT backend inside Aeneas, [`aeneas/export-pure-json.patch`](aeneas/export-pure-json.patch) adds an optional, AnTT-independent `-emit-pure-json FILE.json` sidecar export to `Translate.translate_crate`.

- **Zero AnTT coupling upstream:** Aeneas needs no AnTT dependencies, library models, or `antt::*` conventions.
- **Explicit failure boundary:** Unsupported Pure AST constructs serialize as `["unsupported", reason]`, and [`backend/pure.py`](backend/pure.py) validates version/format, duplicate keys, IDs, spans, local signatures, supported types, and concrete `NonZero` trait arguments before lowering—failing closed on anything unknown.
- **Reusable IR:** Any downstream verifier that wants Aeneas's post-translation Pure IR (without writing another OCaml backend) can consume the same versioned document. See [`aeneas/README.md`](aeneas/README.md).

---

## What's Actually Verified

| Crate | Verified behavior | Declarations | Holes | Reference model match | Mutants rejected |
| --- | --- | :---: | :---: | --- | :---: |
| [Byte ranges](examples/byterange/rust/src/lib.rs) | Resolve arbitrary HTTP byte-range requests. Exact membership over all byte indices, empty case, positive length, containment, and inclusive endpoint at `u64::MAX`. | 65 | 0 | Byte-identical (`40,555` bytes) + rechecked vs [`specs/Lib.antt`](examples/byterange/specs/Lib.antt) | 5 / 5 |
| [Webhook queue](examples/dispatch/rust/src/lib.rs) | `new`, `claim`, `settle`, `drop`, `apply`, and arbitrary finite `run` batches. FIFO ordering, 3-attempt retry budget, dead-letter replay, exact receipts, per-ID conservation, and serially paired events. | 189 | 0 | Byte-identical (`108,538` bytes) + rechecked vs [`specs/Lib.antt`](examples/dispatch/specs/Lib.antt) | 12 / 12 |
| [Meter & permits](tests/meter/src/lib.rs) | Checked `u64` arithmetic, `&mut` mutation preserving invariant, linear `issue` / `forward` / `redeem` / `process`. Independent of both examples. | 52 | 0 | — (no separate Rattle spec) | 13 / 13 |

### Mutation Suite Highlights (30 / 30 Rejected)

Every mutant runs against an isolated Rust-only crate copy (zero `.antt` files in input) and must be rejected by the *intended* check, clearing any stale `verified.json`:

| Mutation injected | What it breaks | Rejected by |
| --- | --- | --- |
| `a < u64::MAX` → `a <= u64::MAX` | Checked arithmetic overflow | `contract-r-increment` |
| `m.used += 1; m.capacity = 0;` | Struct refinement invariant | `contract-r-charge` |
| `Some(_delivery) => Receipt::Idle` | Abandoned linear claim | `linear ownership in work` |
| `std::mem::forget(delivery)` | Forgotten linear claim | `linear ownership in work` |
| `if amount == 5 { return 0; }` | Early return holding live permit | `linear ownership in process` |
| Calling `delivery.settle(ok)` twice | Double settlement | `use of moved value` |
| `Permit { amount }` outside `#[produces]` | Forged linear token | `unauthorized resource construction` |
| `self.ready.push_front(job)` | Retry jumps FIFO queue | `contract-r-Delivery-settle` |
| `#[fuel(commands.len())]` | Insufficient loop fuel | `contract-r-Broker-run` |
| `concat(xs, []) == xs` → `[0]` | False induction base case | `append-empty` |
| `get_elem(drop(i, xs), 0)` → `xs` | False induction step | `lookup-suffix` |
| `a.rotate_left(1)` / `"result == a + 1"` | Unmodeled call / raw target string | Fail-closed rejection |

---

## Proof Automation in Rust Syntax

Start with an empty `#[proof]` body and an explicit `#[ensures(...)]`. The [frontend](frontend/src/auto.rs) emits tactic calls that AnTT elaborates into kernel-checked proof terms—if search fails, verification fails.

In [`examples/dispatch/rust/src/verification/proofs.rs`](examples/dispatch/rust/src/verification/proofs.rs), `step_law` previously required **19 match arms**. Proving one `#[hint]` lemma about how the queue view commutes with appending a job collapses the entire theorem:

```rust
#[proof]
#[ensures(jobs(concat(xs, [x])) == concat(jobs(xs), [job(x)]))]
#[hint]
#[induct(xs)]
fn jobs_snoc(xs: Seq<rust::Job>, x: rust::Job) {}

#[proof]
#[ensures(post(exec::Broker::apply(b, c), Transition(b, c)))]
fn step_law(b: rust::Broker, c: rust::Command) {}
```

Across both application `proofs.rs` files (including types, statements, and comments), formatted proof code shrank from **655 to 433 lines** (`392` queue + `41` byte-range). Of `26` formerly handwritten proof bodies, `18` are automatic, `6` redundant helpers were removed, and `2` remain explicit (`paired` and `loop_law`). All `6` model proofs are unchanged.

`#[induct(xs)]` generates base and recursive cases with structural recursion checked by AnTT. `#[hint]` registers a proved lemma for later automatic proofs (forward scope only, including executable contracts). Search tries `grind` with local context first, then retries with registered hints. A failed or circular lemma cannot certify a dependent theorem.

| When default search needs help | What to write |
| --- | --- |
| Only this goal needs another fact | `#[using(length_drop)]` or `#[using(f(x), g(y))]` on an empty proof function. |
| Several goals need the same lemma | `#[hint]` on its declaration. Scope runs forward through `model`, `views`, `proofs`, and generated contracts in the current crate. |
| Recursion consumes one parameter | `#[induct(xs)]` on a direct `Seq<T>` or `Nat` parameter. |
| Each step consumes several inputs together | `#[induct(i, xs)]` — base case per input plus one step reducing all of them. See [`tests/meter/src/verification/proofs.rs`](tests/meter/src/verification/proofs.rs). |
| Accumulator, hypotheses, or custom witness | Write a Rust proof body. See [`loop_law`](examples/dispatch/rust/src/verification/proofs.rs). |

Use one of `#[using]` or `#[induct]` per empty proof. Automatic induction leaves unselected parameters fixed and currently requires a theorem without named hypotheses or introduced binders. To debug a search failure, inspect the theorem in `target/antt/src/Lib.antt` and its nearby Rust source line comment.

---

## How Linear Ownership & Exactly-Once Settlement Work

```mermaid
stateDiagram-v2
    [*] --> Idle
    Idle --> Claimed: "Broker::claim() [produces, Acquire(key)]"
    Claimed --> Idle: "Delivery::settle(ok) [consumes, Release(key)]"
    Claimed --> Rejected: "drop / mem::forget / Copy / early return"
    Claimed --> Rejected: "settle() called twice"
```

1. **Pre-erasure ownership checking:** [`backend/ownership.py`](backend/ownership.py) walks structured Charon LLBC while Rust moves are still visible. It splits paths, tracks the slot owning each obligation, distinguishes an empty `Option` from a live claim, and rejects copies, abandoned values, unverified handoffs, and unmatched returns. Only an authorized `#[consumes]` endpoint can discharge the obligation.
2. **Real Rust API preserved:** [`examples/dispatch/rust/src/delivery.rs`](examples/dispatch/rust/src/delivery.rs) keeps `claim(&mut self) -> Option<Delivery<'_>>`. A successful claim removes the FIFO head immediately. Aeneas's backward function propagates updates back into the borrowed broker. A separate proof checks that `Drop` restores the head slot, while linear ownership still forbids implicit drop inside a verified worker.
3. **Paired event traces:** The emitter records `Acquire(key)` on a successful producer and `Release(key)` on a successful consumer using the same payload projection ([`views.rs`](examples/dispatch/rust/src/verification/views.rs)). The batch theorem matches events against commands, checks ID and attempt, and pairs consecutive events by fresh logical serials (proof-only; never stored in Rust). Identical submissions with identical keys remain distinct occurrences.

> **Scope note:** This guarantee covers **verified normal-return clients only**. It is *not* a distributed or network exactly-once guarantee. External unverified callers can still drop or forget a guard, and panics, process crashes, allocation failures, and remote network retries lie outside the theorem.

---

## How It Fits in the Rust Verification Landscape

| Tool | Primary approach | Core strength | Trade-off |
| --- | --- | --- | --- |
| **Kani** | Bounded model checking (CBMC) | Drop-in harnesses on real Rust | Bounds on inputs/unwinding; not unbounded inductive proofs |
| **Verus** | SMT-backed Rust verification (Z3) | Mature, expressive, tracked ghost state | Solver-trusted proofs; requires Verus toolchain |
| **Aeneas + Lean / Coq / F\*** | Functional translation to proof assistants | Full theorem-proving power, small kernel | Specs & proofs authored in Lean/Coq/F\*, separate from Rust |
| **`cargo antt`** | Aeneas Pure JSON + AnTT kernel + LLBC ownership check | Rust-syntax specs/proofs, explicit kernel-checked proof terms (`0 holes`), linear resource protocol | Research prototype; narrow monomorphic safe subset; experimental TCB |

---

## Quickstart

**Prerequisites:** x86-64 Linux, Python 3.11+, rustup with stable Rust 1.88+, `git`, `curl`, `tar`, a C compiler, `make`, `rsync`, `pkg-config`, and GMP development headers. No full Rattle language compiler bootstrap is needed, and the verifier does not invoke Verus, Kani, Lean, or the prior MIR interpreter.

```sh
./install.sh
export PATH="$PWD:$PATH"
cargo antt --crate examples/byterange/rust
cargo antt --crate examples/dispatch/rust
cargo antt --crate tests/meter
./check.sh
```

[`install.sh`](install.sh) fetches pinned checkouts of `AeneasVerif/aeneas` (`ab0f2177190919e93e9ad19ede397c239ab229eb`), `AeneasVerif/charon` (`bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9`), and `anthropics/rattle` (`3237c1496bb7566637d2bacf51c67d8c984d4e56`), verifies SHA-256 checksums for the Linux Charon archive and opam binary, applies [`aeneas/export-pure-json.patch`](aeneas/export-pure-json.patch), installs `nightly-2026-11-25` (`rustc-dev`, `llvm-tools`, `rust-src`), builds Aeneas in a local OCaml 5.3.0 opam switch ([`aeneas/opam-tested.txt`](aeneas/opam-tested.txt)), builds `frontend/`, and builds the standalone `antt` CLI directly from `rattle/antt/`.

### Environment overrides

| Variable | Purpose | Default |
| --- | --- | --- |
| `CARGO_ANTT_TOOLS` | Root directory for fetched upstream sources and builds | `.tools/` in this checkout |
| `AENEAS_BIN` | Patched Aeneas executable | `$CARGO_ANTT_TOOLS/aeneas/src/_build/default/main.exe` |
| `CHARON_BIN` | Charon executable | `$CARGO_ANTT_TOOLS/ae/charon` |
| `ANTT_BIN` | Standalone AnTT checker executable | `$CARGO_ANTT_TOOLS/rattle/antt/target/release/antt` |
| `ANTT_LIB` | AnTT standard and native library root | `$CARGO_ANTT_TOOLS/rattle/antt/lib` |
| `OPAMROOT` | opam root used by `install.sh` | `$CARGO_ANTT_TOOLS/opam-root` |
| `OPAMJOBS` | Parallelism for opam and Dune builds in `install.sh` | `8` |
| `CARGO_BUILD_JOBS` | Parallelism for the `antt` CLI build in `install.sh` | `6` |

### `cfg(antt)` & testing

`antt-macros` ([`macros/src/lib.rs`](macros/src/lib.rs)) expands each bare attribute (`#[verify]`, `#[requires(...)]`, `#[ensures(...)]`, etc.) to `#[cfg_attr(antt, antt::<name>(...))]` with zero dependencies. `cargo antt` runs Charon on the Cargo library with `--locked`, `-Coverflow-checks=yes`, and `-Funsafe-code`, registering the `antt` tool namespace under `cfg(antt)`. Normal Rust builds erase those attributes; add `'cfg(antt)'` to `[lints.rust].unexpected_cfgs.check-cfg` as in [`tests/meter/Cargo.toml`](tests/meter/Cargo.toml). Crates wanting zero dependencies can still write `#[cfg_attr(antt, antt::...)]` directly.

[`./check.sh`](check.sh) runs:
1. Pure IR decoder unit tests ([`tests/test_pure.py`](tests/test_pure.py))
2. Rust frontend unit tests (`frontend/`)
3. Rust unit and doc tests for all three crates
4. [`tests/check.py`](tests/check.py): verifies all three crates in place and in isolated Rust-only copies (zero `.antt` inputs), compares `antt print --no-cache` model output byte-for-byte against `examples/*/specs/Lib.antt` and rechecks implementation proofs against those reference specs, and asserts all 30 mutants are rejected.

GitHub Actions ([`.github/workflows/ci.yml`](.github/workflows/ci.yml)) runs the lightweight checks (Python decoder tests, frontend `fmt`/`clippy`/tests, crate tests, and `git apply --check` on the Aeneas patch). Full Aeneas + AnTT verification runs locally via `./install.sh && ./check.sh`.

---

## Contract & Proof Authoring Reference

### Contract attributes

| Attribute | Meaning |
| --- | --- |
| `verify` | Start extraction here and prove an `ensures` clause over the translated implementation. |
| `requires(expr)` | Assume a proposition on the inputs. Direct unsigned parameters already have machine upper bounds. |
| `ensures(expr)` | Prove a proposition over the inputs, `result`, and `events`. Parameters denote initial values (`old(m)` makes that explicit). Combine clauses with `&&`. |
| `invariant(expr)` | Define a predicate on `value` and a dependent pair of a value and its evidence. Assumed on direct or optional refined inputs and established on corresponding outputs. Direct unsigned fields of refined structs also get upper bounds. |
| `proof(expr)` | Supply a proof expression or call a lemma. Defaults to automatic proof search. Generated hypotheses are named `h0`, `h1`, ... by zero-based parameter position; an explicit requirement follows the last parameter. |
| `fuel(expr)` | Bound loop evaluation as a function of the inputs. Insufficient fuel fails verification. |
| `linear` | Track each owned value along supported normal paths. Optional `key(expr)` projects `value` to a sequence of naturals for the event trace (defaults to `[]`). |
| `produces`, `transfers`, `consumes` | Authorize construction, forwarding, or consumption. Each role requires a verified function with a behavioral contract. |

For `&mut Meter` methods like `charge`, Aeneas returns the updated meter as `result`. For `claim`, it returns an `Option<Delivery>` paired with a backward function that propagates writes back into the original broker when the loan ends.

### Verification files (`src/verification/`)

Leave these three optional files outside the runtime module tree. The [frontend](frontend/src/main.rs) parses them with `syn` (so `rustfmt` works) and assigns mathematical meanings checked by AnTT. They use a restricted Rust dialect and are not standalone `rustc` modules.

| File | What belongs there |
| --- | --- |
| `model.rs` | Self-contained mathematical specification: aliases, enums, pure functions, predicates, and lemmas. |
| `views.rs` | Maps from extracted Rust types into the model (available when event keys are defined). |
| `proofs.rs` | Properties and proofs connecting translated methods, invariants, and the model. |

Example from [`examples/byterange/rust/src/verification/model.rs`](examples/byterange/rust/src/verification/model.rs):

```rust
#[spec]
fn Certificate(n: Nat, q: Request, result: Option<Span>) -> Prop {
    match result {
        None => forall(|i: Nat| implies(Requested(n, q, i), False)),
        Some(s) => s.0 == n && Fits(n, s.1, s.2)
            && forall(|i: Nat| iff(s.1 <= i && i < s.2, Requested(n, q, i))),
    }
}
```

### Syntax reference

- `Nat` is unbounded with saturating subtraction. Machine arithmetic in executable bodies keeps overflow checks. `Seq<T>` is an immutable list: `[]`, `Cons(x, xs)` in patterns, `cons(x, xs)` in expressions, `concat`, `drop`, `get_elem`, and `.len()`.
- `Prop` denotes a type of evidence. Comparisons in propositions produce logical relations; comparisons directly inside `if` use natural-number Boolean tests. Use `&&`, `implies`, `iff`, `forall`, and `exists` with typed closures. Tuple evidence proves conjunctions and dependent pairs.
- Use `rust::Type` / `rust::Type::Variant` for extracted data types. Struct constructors and patterns use field order. Named projections require one unambiguous local field. Use `exec::Type::method` for extracted bodies (loop helpers carry suffixes such as `_body0` and `_loop0`).
- Top-level `match` splits distinct function parameters with nested patterns. Blocks bind immutable locals and end in one expression. Structural recursion supplies induction. `#[requires(h, expr)]` adds a named proof argument; `#[introduce(id)]` introduces a binder from a quantified conclusion.
- Explicit proof combinators: `omega(...)`, `grind(...)`, `rewrite(eq, ..., proof)`, `sym`, `trans`, `ap`, `subst`, `absurd`. `post(out, predicate)` requires success and passes the value and event list to `predicate`. There is no raw AnTT string escape.
- `#[indexed(...)]` declares an indexed family; each constructor lists implicit parameters as named fields, proof arguments via `#[requires(...)]`, and its resulting index via `#[returns(...)]`.

Unsupported syntax (arbitrary macros, guarded matches, mutable proof locals) is rejected with source positions.

### Inspect or extend the backend

1. [`cargo-antt`](cargo-antt) invokes Charon from `antt::verify` roots, resolves attributes by declaration ID, and runs [`backend/ownership.py`](backend/ownership.py).
2. Aeneas runs with `-backend lean -eval-drops -emit-pure-json pure.json` via [`aeneas/export-pure-json.patch`](aeneas/export-pure-json.patch). [`backend/pure.py`](backend/pure.py) validates the `aeneas.pure` v1 document and rejects unknown or unsupported nodes.
3. [`backend/emitter.py`](backend/emitter.py) lowers typed expressions, matches, checked ops, continuations, and loops to [`backend/Base.antt`](backend/Base.antt). [`backend/contracts.py`](backend/contracts.py) emits theorem types. Proofs unfold translated callees (no modular call-site precondition checking yet).
4. AnTT runs `check --no-cache src`. Inspect `target/antt/{program.llbc,pure.json,src/Lib.antt,verified.json}`. `verified.json` is cleared before a run and written only on success. Use `--out` for concurrent runs. To recheck a generated project alone, run `<antt> check --no-cache src` inside its `target/antt` directory.

---

## Trust Boundary & Limitations

**Inside the trusted computing base:**
- Rust and macro expansion
- Charon and Aeneas (including [`aeneas/export-pure-json.patch`](aeneas/export-pure-json.patch))
- [`backend/pure.py`](backend/pure.py), [`backend/ownership.py`](backend/ownership.py), [`backend/emitter.py`](backend/emitter.py), [`backend/contracts.py`](backend/contracts.py), and [`backend/Base.antt`](backend/Base.antt)
- The Rust proof frontend (`frontend/`)
- AnTT and its native natural-number (`nat`) extension

Review application contracts and proof inputs directly as source code. In the queue example only, `cfg(antt)` omits three zero-sized Verus tracked fields and their initializers to avoid an unsupported function-pointer fallback; computational methods are shared.

**Supported subset & what is outside the proofs:**
- Supported: monomorphic records and enums, booleans, selected unsigned operations, slices, `Option`, and selected `Vec` / `VecDeque` models assuming successful allocation and 64-bit `usize`.
- Unsupported: arbitrary external calls, general recursion, modular call-site precondition checking, deep invariant traversal into nested records/tuples, arbitrary nested linear containers, and loops carrying live linear locals (the queue loop calls a worker that settles its own claim).
- Outside the proofs: parsing, CLI I/O, other build configurations, arbitrary unverified callers, panics, allocation failure, crashes, remote network effects, translation soundness itself, and compiled machine code.

---

## Upstream Projects, AI Disclosure & License

Upstream projects are **not** vendored and are fetched separately at pinned revisions by [`install.sh`](install.sh):

- [AeneasVerif/aeneas](https://github.com/AeneasVerif/aeneas) — Apache-2.0 (notice preserved in [`aeneas/LICENSE.aeneas.md`](aeneas/LICENSE.aeneas.md))
- [AeneasVerif/charon](https://github.com/AeneasVerif/charon) — Apache-2.0
- [anthropics/rattle](https://github.com/anthropics/rattle) — Apache-2.0

No upstream Aeneas pull request has been submitted yet. This project was substantially AI-assisted; inspect all contracts, models, proofs, and trust boundaries directly before relying on them.

**License:** The integration code in this repository is currently **unlicensed** (no license grant is provided at this time). Upstream projects retain their respective Apache-2.0 licenses.
