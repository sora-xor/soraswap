"""Build imported Lean modules when tests run outside the proof targets."""

from functools import cache
from pathlib import Path
import subprocess


@cache
def build_lean_modules(*modules: str) -> None:
    result = subprocess.run(
        ["lake", "build", *modules],
        cwd=Path(__file__).resolve().parents[1] / "formal",
        capture_output=True,
        text=True,
    )
    if result.returncode:
        raise AssertionError(result.stdout + result.stderr)
