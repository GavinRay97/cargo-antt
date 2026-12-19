#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
crates=(examples/dispatch/rust examples/byterange/rust tests/meter)
python3 tests/test_pure.py
cargo test --locked --manifest-path frontend/Cargo.toml
for crate in "${crates[@]}"; do
    cargo test --locked --manifest-path "$crate/Cargo.toml"
done
python3 -u tests/check.py "${crates[@]}"
