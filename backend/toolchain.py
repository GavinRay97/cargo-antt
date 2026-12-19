"""Tool locations shared by cargo-antt and the integration tests."""

import os
from pathlib import Path


def location(var, default):
    return Path(os.environ.get(var, default)).expanduser().resolve()


TOOLS = location("CARGO_ANTT_TOOLS", Path(__file__).resolve().parents[1] / ".tools")
AENEAS = location("AENEAS_BIN", TOOLS / "aeneas/src/_build/default/main.exe")
CHARON = location("CHARON_BIN", TOOLS / "ae/charon")
ANTT = location("ANTT_BIN", TOOLS / "rattle/antt/target/release/antt")
LIB = location("ANTT_LIB", TOOLS / "rattle/antt/lib")
