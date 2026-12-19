# cargo antt

Verify selected Rust library functions with [Aeneas](https://github.com/AeneasVerif/aeneas/tree/ab0f2177190919e93e9ad19ede397c239ab229eb) and the standalone AnTT checker from [Rattle](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56). This research prototype works on a subset of safe Rust. Write all application contracts, models and proofs in Rust. The backend generates AnTT and checks it against the translated executable bodies.

| Crate | Checked behavior | Evidence |
|---|---|---|
| [Byte ranges](examples/byterange/rust/src/lib.rs) | Resolve an arbitrary request. Prove exact membership, the empty case, positive length, containment and the inclusive endpoint at the machine limit. | [Proofs](examples/byterange/rust/src/verification/proofs.rs) · [reference spec](examples/byterange/specs/Lib.antt) |
| [Webhook queue](examples/dispatch/rust/src/lib.rs) | Initialize, claim immediately, settle, restore on drop, apply a command and process arbitrary batches. Prove FIFO, retry budget, exact history, per-ID conservation and paired settlements. | [Proofs](examples/dispatch/rust/src/verification/proofs.rs) · [reference spec](examples/dispatch/specs/Lib.antt) |
| [Meter and permits](tests/meter/src/lib.rs) | Checked arithmetic, mutation preserving capacity, linear issue, transfer and redemption. No handwritten AnTT module needed. | [Proofs](tests/meter/src/verification/proofs.rs) · [mutations](tests/meter/antt/mutations.json) |

Verification of the three crates produces 65, 189 and 52 declarations respectively, including models and helper definitions, with zero rejected declarations and zero holes. The full test suite also verifies byte-for-byte model equivalence against the reference Rattle specifications and rejects 30 deliberate mutations (12 queue, 5 byte-range, 13 meter).

## Install and run

Use x86-64 Linux, Python 3.11+, rustup with stable Rust 1.88 or later, git, curl, tar, a C compiler, make, rsync, pkg-config and GMP development headers. The verifier does not require a full Rattle language compiler bootstrap and does not invoke Verus, Kani, Lean or the prior MIR interpreter.

```sh
./install.sh
export PATH="$PWD:$PATH"
cargo antt --crate examples/byterange/rust
cargo antt --crate examples/dispatch/rust
cargo antt --crate tests/meter
./check.sh
```

[`install.sh`](install.sh) fetches pinned checkouts of `AeneasVerif/aeneas` (`ab0f2177190919e93e9ad19ede397c239ab229eb`), `AeneasVerif/charon` (`bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9`) and `anthropics/rattle` (`3237c1496bb7566637d2bacf51c67d8c984d4e56`), verifies SHA-256 checksums for the Linux Charon release archive and opam binary, applies [`aeneas/export-pure-json.patch`](aeneas/export-pure-json.patch), installs `nightly-2026-11-25` with `rustc-dev`, `llvm-tools` and `rust-src`, builds Aeneas in a local OCaml 5.3.0 opam switch, builds the Rust frontend in `frontend/`, and builds the standalone `antt` CLI directly from `rattle/antt/`. See [`aeneas/README.md`](aeneas/README.md) and [`aeneas/opam-tested.txt`](aeneas/opam-tested.txt) for patch details and tested opam package versions.

Tool directories and executables can be overridden via environment variables:

| Variable | Purpose | Default |
|---|---|---|
| `CARGO_ANTT_TOOLS` | Root directory for fetched upstream sources and builds | `.tools/` in this checkout |
| `AENEAS_BIN` | Patched Aeneas executable | `$CARGO_ANTT_TOOLS/aeneas/src/_build/default/main.exe` |
| `CHARON_BIN` | Charon executable | `$CARGO_ANTT_TOOLS/ae/charon` |
| `ANTT_BIN` | Standalone AnTT checker executable | `$CARGO_ANTT_TOOLS/rattle/antt/target/release/antt` |
| `ANTT_LIB` | AnTT standard and native library root | `$CARGO_ANTT_TOOLS/rattle/antt/lib` |
| `OPAMROOT` | opam root used by `install.sh` | `$CARGO_ANTT_TOOLS/opam-root` |
| `OPAMJOBS` | Parallelism for opam and Dune builds in `install.sh` | `8` |
| `CARGO_BUILD_JOBS` | Parallelism for the `antt` CLI build in `install.sh` | `6` |

`cargo antt` runs Charon on the Cargo library with a lockfile, overflow checks and unsafe code forbidden. It registers the `antt` tool attributes under `cfg(antt)`. Ordinary Rust builds erase those attributes. Add `'cfg(antt)'` to `[lints.rust].unexpected_cfgs.check-cfg` as in the [meter manifest](tests/meter/Cargo.toml).

Lightweight GitHub Actions CI ([`.github/workflows/ci.yml`](.github/workflows/ci.yml)) runs the Python Pure IR decoder tests, frontend formatting/Clippy/unit tests, crate unit tests, and checks that `aeneas/export-pure-json.patch` applies cleanly to the pinned Aeneas commit. Full Aeneas + AnTT verification runs locally via `./install.sh && ./check.sh`.

## Write contracts on Rust declarations

```rust
#[cfg_attr(antt,
    antt::verify,
    antt::requires(a < u64::MAX),
    antt::ensures(result == a + 1)
)]
pub fn increment(a: u64) -> u64 {
    a + 1
}
```

Change `<` to `<=` and run `cargo antt`. The maximum input reaches modeled overflow, which cannot satisfy a successful postcondition. The default arithmetic proof fails. See the [meter mutations](tests/meter/antt/mutations.json).

| Attribute | Meaning |
|---|---|
| `verify` | Start extraction here and prove an `ensures` clause over the translated implementation. |
| `requires(expr)` | Assume a proposition on the inputs. Direct unsigned parameters already have machine upper bounds. |
| `ensures(expr)` | Prove a proposition over the inputs, `result` and `events`. Parameters denote initial values. `old(m)` makes that explicit. Combine clauses with `&&`. |
| `invariant(expr)` | Define a predicate on `value` and a dependent pair of a value and its evidence. Assume it on direct or optional refined inputs and establish it on corresponding outputs. Direct unsigned fields of refined structs also get upper bounds. |
| `proof(expr)` | Supply a proof expression or call a lemma. Defaults to automatic proof search. Generated hypotheses are named `h0`, `h1` and so on by zero-based parameter position. An explicit requirement follows the last parameter. |
| `fuel(expr)` | Bound loop evaluation as a function of the inputs. Insufficient fuel fails verification. |
| `linear` | Track each owned value along supported normal paths. Optional `key(expr)` projects `value` to a sequence of naturals for the event trace. Defaults to `[]`. |
| `produces`, `transfers`, `consumes` | Authorize construction, forwarding or consumption. Each role requires a verified function with a behavioral contract. |

For a method like `charge(&mut Meter)`, Aeneas returns the updated meter as `result`. For `claim`, it returns an optional delivery and a backward function that propagates writes into the original broker at the end of the loan. See [the meter](tests/meter/src/lib.rs) for the simplest complete example.

## Write the model and proofs in Rust

The verifier reads three optional files under `src/verification/`. Leave them out of the runtime module tree. The [Rust frontend](frontend/src/main.rs) parses them with `syn`, so ordinary Rust syntax and `rustfmt` work. The verifier assigns mathematical meanings to the syntax. AnTT checks the resulting types, definitions, termination and proof terms. The files use a restricted Rust dialect with verification-only attributes and names. They are not standalone programs for `rustc`.

| File | What belongs there |
|---|---|
| `model.rs` | A self-contained mathematical specification. Define aliases, enums, pure functions, predicates and lemmas. |
| `views.rs` | Maps from the extracted Rust types into the model, available when event keys are defined. |
| `proofs.rs` | Properties and proofs involving translated methods, invariants and the model. |

For example, the [planner model](examples/byterange/rust/src/verification/model.rs) gives the empty and nonempty cases different proof obligations.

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

### Ask the verifier to find a proof

Start with an empty `#[proof]` body and an explicit `#[ensures(...)]`. On executable functions, omit `antt::proof` to get the same search. The [frontend](frontend/src/auto.rs) emits a tactic call in place of the body. If AnTT cannot produce evidence, verification fails. An empty specification body is an error.

```rust
#[proof]
#[ensures(post(exec::Broker::apply(b, c), Transition(b, c)))]
fn step_law(b: rust::Broker, c: rust::Command) {}
```

Previously this theorem listed 19 match arms. The key missing fact was how the representation map interacts with appending a job. Prove that once, before the first use.

```rust
#[proof]
#[ensures(jobs(concat(xs, [x])) == concat(jobs(xs), [job(x)]))]
#[hint]
#[induct(xs)]
fn jobs_snoc(xs: Seq<rust::Job>, x: rust::Job) {}
```

`#[induct(xs)]` generates an empty-list case and a cons case. In the latter it supplies the same theorem applied to the shorter tail. AnTT checks both cases and structural recursion. `#[hint]` makes the resulting lemma available to later automatic proofs, including executable contracts. Search tries `grind` with the local context first, then retries with registered lemmas. A failed or circular lemma cannot certify a dependent theorem.

| When the default search needs help | What to write |
|---|---|
| Only this goal needs another fact | Put `#[using(length_drop)]` or `#[using(f(x), g(y))]` on an empty proof function. |
| Several goals need the same lemma | Put `#[hint]` on its declaration. Its scope runs forward through model, views, proofs and generated contracts in the current crate. |
| A recursion consumes one parameter | Use `#[induct(xs)]` on a direct `Seq<T>` or `Nat` parameter. |
| Each iteration consumes several inputs together | Use `#[induct(i, xs)]`. There is a base case for each input and one recursive case reducing all of them. See the [meter fixture](tests/meter/src/verification/proofs.rs). |
| The induction changes an accumulator, carries hypotheses or needs a custom witness | Give a Rust proof body. The queue's [loop_law](examples/dispatch/rust/src/verification/proofs.rs) shows the remaining suffix, accumulated receipts and next index. |

Use one of `#[using]` or `#[induct]` per empty proof. Automatic induction leaves unselected parameters fixed and currently requires a theorem without named hypotheses or introduced binders. A registered hint can still help its base and recursive cases. To debug search failure, inspect the theorem in `target/antt/src/Lib.antt` and the nearby Rust source line comment. Supply a more specific fact or replace the request with a manual proof. Limit broad hints, since every fallback tries the accumulated set.

Across both application `proofs.rs` files (including types, statements and comments), formatted proof code shrank from 655 to 433 lines (392 queue + 41 byte-range). Of 26 formerly handwritten proof bodies, 18 are automatic, six redundant helpers were removed and two remain explicit (`paired` and `loop_law`). The six model proofs remain unchanged. The tests independently check both models against the originals.

### Syntax reference

- `Nat` is unbounded. Its subtraction saturates at zero. Machine arithmetic in the executable body keeps its overflow checks. `Seq<T>` is an immutable list. Use `[]`, `Cons(x, xs)` in patterns, `cons(x, xs)` in expressions, `concat`, `drop`, `get_elem` and `.len()`.
- `Prop` denotes a type of evidence. Comparisons in propositions produce logical relations. Comparisons directly inside `if` use natural-number Boolean tests. Use `&&`, `implies`, `iff`, `forall` and `exists`. Quantifiers take typed closures. Tuple evidence proves conjunctions and dependent pairs.
- Use `rust::Type` for the actual extracted data type and `rust::Type::Variant` for its variants. Struct constructors and patterns use field order. Named projections require one unambiguous local field. Use `exec::Type::method` for an extracted body. Generated loop helpers have suffixes such as `_body0` and `_loop0`.
- A top-level `match` splits distinct function parameters. Arms can use nested patterns. Blocks can bind immutable locals and end in one expression. Structural recursion supplies induction. `#[requires(h, expr)]` on a proof gives the assumption a name and adds a proof argument. `#[introduce(id)]` introduces a binder from a quantified conclusion.
- Use `omega(...)` for arithmetic and `grind(...)` for automatic reasoning with optional facts. `rewrite(equality, ..., proof)`, `sym`, `trans`, `ap`, `subst` and `absurd` express explicit proof steps. `post(out, predicate)` requires success and passes the value and event list to the predicate. There is no raw AnTT string escape.
- `#[indexed(...)]` declares a family indexed by values. Each constructor lists its implicit parameters as named fields, takes any required proofs via `#[requires(...)]`, and specifies its resulting index with `#[returns(...)]`.

The frontend rejects unsupported syntax such as arbitrary macros, guarded matches and mutable proof locals. Executable methods and unambiguous field projections are resolved using Aeneas metadata. The logical modules have a shared, restricted namespace, without general Rust imports or trait resolution. Frontend diagnostics include Rust source positions. AnTT diagnostics refer to generated declarations with source file and line comments.

## Verify and test

`./check.sh` runs the Pure IR decoder unit tests ([`tests/test_pure.py`](tests/test_pure.py)), frontend Rust unit tests, Rust unit and doc tests for all three crates, and [`tests/check.py`](tests/check.py) on `examples/dispatch/rust`, `examples/byterange/rust` and `tests/meter`.

The driver reads no application `.antt` inputs. [`tests/check.py`](tests/check.py) verifies fresh isolated copies containing only Cargo manifests, lockfiles and Rust sources. Separately, it compares `antt print --no-cache` output for the generated model and the reference Rattle specification (`examples/*/specs/Lib.antt`) at the same module path. The kernel declarations, including proof bodies, agree byte for byte. It then substitutes the reference file and rechecks the translated implementation proofs. This catches drift even when a changed model is internally consistent. Editing generated output under `target/antt/` cannot change what `cargo antt` proves.

## Why settlement is exactly once

[ownership.py](backend/ownership.py) walks structured LLBC while Rust moves are still visible. It splits paths, tracks the slot owning each obligation, distinguishes an empty option from an outstanding claim, and rejects copies, abandoned values, unverified handoffs and unmatched returns. Only an authorized consumer can discharge the obligation. Rust also enforces exclusive access to the borrowed broker. This analysis is part of the trusted verifier.

The [delivery API](examples/dispatch/rust/src/delivery.rs) retains `claim() -> Option<Delivery<'_>>`. A successful claim removes the head immediately. The backward function propagates updates to that broker. The translated consumer must prove the state and receipt required by the original settlement function. A separate destructor proof checks restoration of the front slot. Allowing an implicit drop in the worker would violate the linear protocol even if it restored the job.

The emitter records acquisition on a successful producer and release on a successful consumer, using the same [payload projection](examples/dispatch/rust/src/verification/views.rs) on both. The batch proof compares these events with the expected work commands, checks the ID and attempt and indexes consecutive pairs by fresh logical serials. Two identical submissions can have identical keys. Slot ownership and successive occurrences distinguish them. These serials are proof data, never stored in the Rust queue.

The guarantee covers verified normal-return clients only. There is no general exactly-once distributed or network guarantee. Any external Rust caller can still drop or forget a guard. Remote receivers, process crashes, panics, allocation failure and network retries are outside the theorem.

## Inspect or extend the backend

1. [The driver](cargo-antt) invokes Charon on marked roots and reachable code, resolves attributes by declaration ID, and runs the ownership check.
2. [`aeneas/export-pure-json.patch`](aeneas/export-pure-json.patch) adds an optional, AnTT-independent `-emit-pure-json FILE.json` sidecar export to pinned Aeneas. The driver invokes Aeneas with `-backend lean -eval-drops -emit-pure-json pure.json`. [`backend/pure.py`](backend/pure.py) validates the `aeneas.pure` v1 document (header, duplicate keys, IDs, spans, local signatures, supported types and concrete `NonZero` trait arguments) and rejects unknown or unsupported nodes. See [`aeneas/README.md`](aeneas/README.md).
3. [The emitter](backend/emitter.py) lowers typed expressions, matches, checked operations, continuations and loops to [AnTT definitions](backend/Base.antt). [contracts.py](backend/contracts.py) generates actual theorem types. Proofs unfold the translated callees. There is no modular call-site checking of every callee's declared precondition. Invariants apply at supported contract boundaries, with no automatic deep traversal of nested records or tuple results.
4. AnTT runs `check --no-cache src`. Inspect `target/antt/program.llbc`, `pure.json`, `src/Lib.antt` and the list of verified roots in `verified.json`. The marker is cleared before a run and written only on success. Use a dedicated `--out` directory per concurrent run. To recheck a generated project alone, run `<antt> check --no-cache src` inside its `target/antt` directory. Regenerate after Rust edits.

## Trust boundary and limitations

The trusted boundary includes Rust and macro expansion, the Rust logical frontend, Charon, Aeneas and the Pure JSON export patch, [`backend/pure.py`](backend/pure.py), ownership analysis, event endpoints, library models, and AnTT with its native natural-number extension. Review application contracts and proof inputs as source code. For the queue example only, `cfg(antt)` omits three zero-sized Verus tracked fields and their initializers to avoid an unsupported function-pointer fallback. The computational methods are shared.

Supported inputs include monomorphic records and enums, booleans, selected unsigned operations, slices, `Option` and selected `Vec` and `VecDeque` operations. The models assume successful allocation, 64-bit `usize` and the supported borrow shapes for `Option::take` and `unwrap`. Arbitrary external calls, general recursion, arbitrary nested linear containers and loops carrying live linear locals are unsupported. The queue loop calls a worker that settles its own claim. The proofs cover the selected library roots. Parsing, CLI I/O, other build configurations, arbitrary external callers, panic paths, crashes, remote network effects, the correctness of the translation itself and machine code remain outside the proofs.

## Upstream projects, AI assistance, and license

This repository contains the `cargo-antt` integration, Rust proof frontend, AnTT library models, examples, tests, and an optional downstream Aeneas patch candidate. Upstream projects are **not** vendored and are fetched separately at pinned revisions by [`install.sh`](install.sh):

- [AeneasVerif/aeneas](https://github.com/AeneasVerif/aeneas) (Apache-2.0; notice preserved in [`aeneas/LICENSE.aeneas.md`](aeneas/LICENSE.aeneas.md))
- [AeneasVerif/charon](https://github.com/AeneasVerif/charon) (Apache-2.0)
- [anthropics/rattle](https://github.com/anthropics/rattle) (Apache-2.0)

No upstream Aeneas pull request has been submitted yet. This project was substantially AI-assisted; review all contracts, models, proofs, and trust boundaries directly before relying on them.

**License:** The integration code in this repository is currently **unlicensed** (no license grant is provided at this time). Upstream projects retain their respective Apache-2.0 licenses.
