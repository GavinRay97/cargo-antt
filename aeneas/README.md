# Aeneas Pure JSON export patch

[`export-pure-json.patch`](export-pure-json.patch) adds an optional, versioned,
AnTT-independent sidecar export (`-emit-pure-json FILE.json`) to Aeneas.
It runs via a post-translation callback in `Translate.translate_crate` and
writes a `aeneas.pure` v1 JSON projection of the typed Pure declarations
alongside the normal output of the selected backend (for example `-backend lean`).

No downstream tool, AnTT dependency, or new backend is added to Aeneas.

## Pinned upstream revisions

- `AeneasVerif/aeneas`: `ab0f2177190919e93e9ad19ede397c239ab229eb`
- `AeneasVerif/charon`: `bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9`

## Apply and build manually

From a clean checkout of `AeneasVerif/aeneas` at the pinned commit above:

```sh
git apply /path/to/cargo-antt/aeneas/export-pure-json.patch
(cd src && dune build main.exe)
```

The tested OCaml 5.3.0 opam package set is recorded in
[`opam-tested.txt`](opam-tested.txt).

## Schema and validation

After applying the patch, the format guide lives at `documentation/pure-json.md`
inside the patched Aeneas checkout. It describes the `aeneas.pure` v1 schema,
output semantics, limitations, and explicit `["unsupported", reason]` markers.

Downstream, [`../backend/pure.py`](../backend/pure.py) validates the format
and version header, rejects duplicate JSON keys, checks declaration IDs, spans,
local signatures, supported types, and concrete `NonZero` trait arguments, and
refuses any unsupported nodes before lowering to AnTT.

## Smoke test

After applying the patch and building Aeneas, run the included CLI regression
script:

```sh
python3 tests/pure_json.py <path/to/charon> <path/to/aeneas>
```

It exercises mutation, a returned mutable loan, loop helper generation,
unsupported syntax, byte-identical ordinary Lean output with `-emit-pure-json`
on versus off, and CLI/I/O error handling.

## Upstream status and third-party notices

This patch is a downstream candidate prepared for future discussion with
Aeneas maintainers. It has **not** been submitted as an upstream pull request.

Aeneas and Charon are licensed under the Apache License 2.0. The upstream
Aeneas license notice is preserved in [`LICENSE.aeneas.md`](LICENSE.aeneas.md).
