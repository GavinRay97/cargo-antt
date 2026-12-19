#!/usr/bin/env python3
"""Recompile each mutant. A refusal must come from the intended check."""

import json
import os
import sys
from pathlib import Path
from shutil import copyfile, copytree, ignore_patterns
from subprocess import PIPE, STDOUT, run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "backend"))
from toolchain import ANTT

os.environ["PATH"] = str(HERE.parent) + os.pathsep + os.environ["PATH"]


def verify(crate, expected=None):
    p = run(["cargo", "antt"], cwd=crate, stdout=PIPE, stderr=STDOUT, check=False, text=True)
    marker = crate / "target/antt/verified.json"
    if not expected:
        if p.returncode or not marker.exists():
            raise RuntimeError(p.stdout)
        print(p.stdout.strip())
        return
    if not p.returncode or marker.exists() or expected not in p.stdout or "Traceback" in p.stdout:
        raise RuntimeError(f"Expected refusal containing {expected!r}\n{p.stdout[:1700]}")
    print(f"rejected ({expected})")


def compare_model(project, reference):
    # Print the kernel declarations at exactly the same module path. The
    # second run also type-checks the entire translated Rust implementation
    # against the independent model that shipped with the Rattle program.
    checker = ANTT

    def core(directory):
        return run(
            [checker, "print", "--no-cache", "src/Spec.antt"],
            cwd=directory,
            check=True,
            capture_output=True,
        ).stdout

    with TemporaryDirectory(dir=project.parent) as tmp:
        copytree(project / "src", Path(tmp) / "src")
        copyfile(project / "antt-project.json", Path(tmp) / "antt-project.json")
        copyfile(reference, Path(tmp) / "src/Spec.antt")
        compiled = core(project)
        if not compiled or compiled != core(tmp):
            raise RuntimeError(f"Rust and Rattle model cores differ: {reference}")
        print(f"Identical AnTT kernel declarations ({len(compiled)} bytes)")
        check = run(
            [checker, "check", "--no-cache", "src"],
            cwd=tmp,
            check=False,
            stdout=PIPE,
            stderr=STDOUT,
            text=True,
        )
        if check.returncode or "0 rejected, 0 with holes" not in check.stdout:
            raise RuntimeError(check.stdout)
        print("Rust implementation proofs also checked against original Rattle specification")


def check(original):
    print("Testing", original)
    verify(original)
    reference = original.parent / "specs/Lib.antt"
    if original.parent.parent == HERE.parent / "examples" and not reference.is_file():
        raise RuntimeError(f"Missing reference model: {reference}")
    if reference.exists():
        compare_model(original / "target/antt", reference)
    with TemporaryDirectory() as tmp:
        copytree(HERE.parent / "macros", Path(tmp) / "macros", ignore=ignore_patterns("target"))
        rel = (
            original.relative_to(HERE.parent)
            if original.is_relative_to(HERE.parent)
            else Path("project/rust")
        )
        crate = Path(tmp) / rel
        copytree(original / "src", crate / "src")
        assert not list(Path(tmp).rglob("*.antt"))
        print("Isolated Cargo crate with only Rust sources and manifests")
        for file in ["Cargo.toml", "Cargo.lock"]:
            copyfile(original / file, crate / file)
        verify(crate)  # ensure even the first refusal clears an existing marker
        for label, file, old, new, expected in json.loads(
            (original / "antt/mutations.json").read_text()
        ):
            print(" ", label, end=" ... ", flush=True)
            path = crate / "src" / file
            code = path.read_text()
            assert code.count(old) == 1, old
            path.write_text(code.replace(old, new))
            try:
                verify(crate, expected)
            finally:
                path.write_text(code)
        verify(crate)


if __name__ == "__main__":
    for crate in sys.argv[1:] or [HERE / "meter"]:
        check(Path(crate).resolve())
