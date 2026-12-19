#!/usr/bin/env bash
# Linux x86_64. The default tool directory is local to this checkout.
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
tools=${CARGO_ANTT_TOOLS:-$root/.tools}
mkdir -p "$tools"
tools=$(cd "$tools" && pwd)
[[ $(uname -sm) == "Linux x86_64" ]] || { echo "Expected Linux x86_64" >&2; exit 1; }
tag=nightly-2026.12.19-ab0f217
rev=ab0f2177190919e93e9ad19ede397c239ab229eb
pin=bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9
rattle=3237c1496bb7566637d2bacf51c67d8c984d4e56
checkout() {
    if ! git -C "$1" rev-parse --verify HEAD >/dev/null 2>&1 || [[ ! -d "$1/.git" ]]; then
        git init -q "$1"
        git -C "$1" fetch --depth 1 "https://github.com/$2.git" "$3"
        git -C "$1" checkout --detach FETCH_HEAD
    fi
    if [[ "$(git -C "$1" rev-parse HEAD)" != "$3" ]]; then
        echo "Expected $1 at $3. Use an empty CARGO_ANTT_TOOLS directory." >&2
        exit 1
    fi
}
checkout "$tools/aeneas" AeneasVerif/aeneas "$rev"
checkout "$tools/aeneas/charon" AeneasVerif/charon "$pin"
checkout "$tools/rattle" anthropics/rattle "$rattle"
patch=$root/aeneas/export-pure-json.patch
if ! git -C "$tools/aeneas" apply --reverse --check "$patch" 2>/dev/null; then
    git -C "$tools/aeneas" apply --check "$patch"
    git -C "$tools/aeneas" apply "$patch"
fi
if [[ ! -x "$tools/ae/charon" ]]; then
    curl -fsSL --retry 3 "https://github.com/AeneasVerif/aeneas/releases/download/$tag/aeneas-linux-x86_64.tar.gz" -o "$tools/ae.tgz"
    echo "46d140932de26d90d118986660b98619af7a0c6dd26170fbc42ec0034d62d641  $tools/ae.tgz" | sha256sum -c -
    mkdir -p "$tools/ae"
    tar -xzf "$tools/ae.tgz" -C "$tools/ae"
fi
installed_components=$(rustup component list --installed --toolchain nightly-2026-11-25 2>/dev/null || true)
if ! grep -q '^rustc-dev' <<<"$installed_components" \
    || ! grep -q '^llvm-tools' <<<"$installed_components" \
    || ! grep -q '^rust-src' <<<"$installed_components"; then
    rustup toolchain install nightly-2026-11-25 --profile minimal --component rustc-dev,llvm-tools,rust-src
fi
export OPAMROOT="${OPAMROOT:-$tools/opam-root}" OPAMJOBS="${OPAMJOBS:-8}" PATH="$tools:$PATH"
if [[ ! -x "$tools/opam" ]]; then
    curl -fsSL --retry 3 https://github.com/ocaml/opam/releases/download/2.4.1/opam-2.4.1-x86_64-linux -o "$tools/opam"
    echo "30da8eb20c8f4cfd3818db867d85f26df1ca5ca27cb25910c0235c5a02e12d3b  $tools/opam" | sha256sum -c -
    chmod +x "$tools/opam"
fi
[[ -f "$OPAMROOT/config" ]] || opam init --no-setup --bare -y
[[ -d "$OPAMROOT/ae" ]] || opam switch create ae ocaml-base-compiler.5.3.0 -y
eval "$(opam env --switch ae --set-switch)"
opam install -y --deps-only "$tools/aeneas/src" --assume-depexts
opam install -y ppx_deriving_hash.0.1.5 --assume-depexts

(cd "$tools/aeneas/src" && dune build -j "$OPAMJOBS" main.exe)
cargo build --locked --manifest-path frontend/Cargo.toml
(
    cd "$tools/rattle/antt"
    # Keep the workspace's release overflow checks enabled.
    export CARGO_PROFILE_RELEASE_LTO=false CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
    export CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true
    cargo build --locked --release -p antt --target-dir target -j "${CARGO_BUILD_JOBS:-6}"
)
printf 'Ready. Add this directory to PATH: %s\n' "$root"
