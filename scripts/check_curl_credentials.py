#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Bind the two Basic config reads and both URL origins to CurlCredentials.

Review only source. TOML and URL parsing, successful shell argument handling
and the semantics of the chosen curl binary remain external assumptions.
"""

import ast
from hashlib import sha256

import check_client_echo as echo
import check_client_identity as identity
from check_native_quantities import definitions, statements

MODEL = echo.MODEL.with_name("CurlCredentials.lean")
CLIENT = {
    "_canonical_origin": "afaea2a9e491a074d133ee5108684127b8fc13279584205a46e2a73a58bb5f7c",
    "_parse_http_url": "3b151d7935fad687334756eea0d4b8aae55c43c65d53ecc541d3e34b120d8f7a",
    "load_config": "81a84746f94d7b018d00827efad37a88f60c767d7dd4e7d971de18f70437a42f",
}
INSPECT = "5a8976f1dc3e3df55e94d81ea4158b04dd7050576eb92c6914498888d053b697"
REVIEWED = "06301053a68bf6776a8e784acb6b8b6713411cde882959d92f302323bd6b1932"


def reviewed(model: str) -> str:
    values = definitions(model, "Field Basic clean validate Parsed authority origin request Clean Bound")
    claims = statements(model, "clean_iff anonymous table_iff validated valid authenticated origin_iff secure "
                               "protected_line prelaunch bound changed password_safe")
    return values + "\n" + claims


def check(source: str, shell: str, model: str) -> None:
    # Reuse the exact Basic and nonempty string checks, the CLI branch order,
    # sent descriptor, token selection, request origin and staged shell launch.
    echo.check(source, shell, echo.MODEL.read_text(), echo.SHARED.read_text())
    identity.check(source, shell, identity.MODEL.read_text())
    # In particular the raw table validated in load_config is returned unchanged.
    # Metadata must contain the very origin and auth presence from this read.
    module = ast.parse(source)
    for name, expected in CLIENT.items():
        matches = [n for n in module.body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))
                   and n.name == name]
        if len(matches) != 1 or matches[0].decorator_list:
            raise ValueError(f"review client {name} definition")
        if sha256(ast.get_source_segment(source, matches[0]).encode()).hexdigest() != expected:
            raise ValueError(f"review {name} against the Basic and origin projections")

    start = "soraswap_inspect_client_config() {"
    if shell.count(start) != 1:
        raise ValueError("review the inspection function")
    pos = shell.index(start)
    wrapper = shell[pos:shell.index("\n}", pos) + 2]
    if sha256(wrapper.encode()).hexdigest() != INSPECT:
        raise ValueError("review protected client inspection and mode forwarding")
    if sha256(reviewed(model).encode()).hexdigest() != REVIEWED:
        raise ValueError("review the Basic table, origin and launch or release claims")


if __name__ == "__main__":
    check(echo.CLIENT.read_text(), echo.SHELL.read_text(), MODEL.read_text())
    print("Checked Basic credentials, HTTPS target selection and the release scan against CurlCredentials")
