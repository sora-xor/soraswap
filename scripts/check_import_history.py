#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Pin the reviewed Iroha definitions corresponding to ImportHistory."""

from hashlib import sha256
from pathlib import Path
import re
import sys

REVIEWED = {
    "receiver": "d9444343e0f5ab80e65a3943695525981085bfda3e3c0b24395b8a88b1a0c1fa",
    "calls": "e635514e2b74d2e54ee6920efbc6307c27cad12f071f2e089e54d519f17c5474",
}


def definitions(source: str, names: tuple[str, ...], indent: str) -> str:
    result = []
    for name in names:
        pattern = rf"^{indent}(?:pub\(super\) )?fn {name}\(.*?^{indent}\}}$"
        matches = re.findall(pattern, source, re.MULTILINE | re.DOTALL)
        if len(matches) != 1:
            raise ValueError(f"expected one verifier definition of {name}")
        result.append(matches[0])
    return "\n".join(result)


def reviewed(state: str, builtins: str) -> dict[str, str]:
    if state.count("impl Ledger {") != 1:
        raise ValueError("expected one Ledger implementation")
    ledger = state.split("impl Ledger {")[1].split("\n}")[0]
    return {
        "receiver": definitions(state, ("meet",), "    ") + "\n" + definitions(
            ledger, ("append", "record_child", "queue", "fresh", "ite"), "    "
        ),
        "calls": definitions(builtins, ("call_signature", "nested_call"), ""),
    }


def check(state: str, builtins: str) -> None:
    for name, body in reviewed(state, builtins).items():
        if sha256(body.encode()).hexdigest() != REVIEWED[name]:
            raise ValueError(f"review the {name} definitions against ImportHistory.lean")


def sources(root: Path) -> tuple[str, str]:
    folder = root / "crates/kotodama_lang/src/verify"
    return (folder / "state.rs").read_text(), (folder / "builtins.rs").read_text()


if __name__ == "__main__":
    check(*sources(Path(sys.argv[1])))
    print("Checked imported call binding, ordered history and receiver selection against reviewed definitions")
