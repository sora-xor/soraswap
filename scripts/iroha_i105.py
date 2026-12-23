# SPDX-License-Identifier: Apache-2.0
"""Check the converter's Ed25519 authority against the request account ID."""

from __future__ import annotations

import re

from iroha_canonical_request_auth import ED25519_PUBLIC_MULTIHASH_RE, canonical_ed25519_account_header

ALPHABET = (
    "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
    "ｲﾛﾊﾆﾎﾍﾄﾁﾘﾇﾙｦﾜｶﾖﾀﾚｿﾂﾈﾅﾗﾑｳヰﾉｵｸﾔﾏｹﾌｺｴﾃｱｻｷﾕﾒﾐｼヱﾋﾓｾｽ"
)
GENERATORS = (0x3B6A57B2, 0x26508E6D, 0x1EA119FA, 0x3D4233DD, 0x2A1462B3)
SENTINELS = {753: "sora", 369: "test", 0: "dev"}


def _checksum(identifier: bytes) -> str:
    # Bech32m with the Iroha HRP. The 50-byte identifier fills 80 groups.
    hrp = b"snx"
    groups = [c >> 5 for c in hrp] + [0] + [c & 31 for c in hrp]
    buffer = bits = 0
    for byte in identifier:
        buffer = (buffer << 8) | byte
        bits += 8
        while bits >= 5:
            bits -= 5
            groups.append((buffer >> bits) & 31)
        buffer &= (1 << bits) - 1
    state = 1
    for value in groups + [0] * 6:
        top = state >> 25
        state = ((state & 0x01FFFFFF) << 5) ^ value
        for i, generator in enumerate(GENERATORS):
            if (top >> i) & 1:
                state ^= generator
    residue = state ^ 0x2BC830A3
    return "".join(ALPHABET[(residue >> shift) & 31] for shift in range(25, -1, -5))


def ed25519_authority(public_key: str, discriminant: int) -> str:
    if type(discriminant) is not int or not 0 <= discriminant <= 65535:
        raise ValueError("invalid account chain discriminant")
    identifier = bytes.fromhex(canonical_ed25519_account_header(public_key)[2:])
    prefix = SENTINELS.get(discriminant, f"n{discriminant}")
    number = int.from_bytes(identifier, "big")
    # Every current Ed25519 account starts with 04 01 and has 59 digits.
    digits = []
    for _ in range(59):
        number, digit = divmod(number, 105)
        digits.append(ALPHABET[digit])
    return prefix + "".join(reversed(digits)) + _checksum(identifier)


def authority_matches(public_key: str, network_prefix: str, line: str) -> bool:
    """Require exact spelling for every key accepted by the request signer."""
    if not ED25519_PUBLIC_MULTIHASH_RE.fullmatch(public_key):
        # Other account schemes are handled by the CLI and cannot sign here.
        return True
    if not re.fullmatch(r"[+]?[0-9]+", network_prefix):
        return False
    try:
        return line == ed25519_authority(public_key, int(network_prefix))
    except ValueError:
        return False
