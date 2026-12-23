#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Pin protected curl delivery to the reviewed writer and Lean claims."""
from hashlib import sha256

import check_client_echo as echo
from check_native_quantities import definitions, statements

MODEL = echo.MODEL.with_name("CurlDelivery.lean")
REVIEWED = "5bf5d7ce77a4feca063d40e1c9d8c3ccb88a737fe5aa68182654c46330b32fec"


def reviewed(model: str) -> str:
    values = definitions(model, "Target Job Sample Entry Entry.emitted targets permits write issue run "
                         "Delivery deliver Allowed Honest Trace Observed Entry.shape observe")
    claims = statements(model, "permits_iff written issued execution Trace.exact Trace.entry delivered "
                        "entry successful no_config Observed.scan protected_output protected_password "
                        "protected_signer same_observations lengths_suffice")
    return values + "\n" + claims


def check(source: str, shell: str, model: str) -> None:
    # Includes the exact byte loop, destination guard, truncation and close,
    # order of all writes, exception exits, capture checks and scan decision.
    echo.check(source, shell, echo.MODEL.read_text(), echo.SHARED.read_text())
    if sha256(reviewed(model).encode()).hexdigest() != REVIEWED:
        raise ValueError("review protected destination writes and the CurlDelivery guarantees")


if __name__ == "__main__":
    check(echo.CLIENT.read_text(), echo.SHELL.read_text(), MODEL.read_text())
    print("Checked protected curl writes, short-write handling and output exclusions")
