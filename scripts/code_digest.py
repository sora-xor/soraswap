# SPDX-License-Identifier: Apache-2.0
"""Generate bounded Lean kernel checks for the complete artifact digest.

Python proposes chaining states every 16 blocks. CodeDigest.resume checks all
eight words of every checkpoint from the raw file. Lean also computes the
last block with its final flag and checks the independently proposed digest.
"""
from hashlib import blake2b
from struct import unpack


DOMAIN = b"iroha:ivm:contract-artifact:v1\0"
STRIDE = 16
MASK = 2**64 - 1
IV = (0x6A09E667F3BCC908, 0xBB67AE8584CAA73B, 0x3C6EF372FE94F82B, 0xA54FF53A5F1D36F1,
      0x510E527FADE682D1, 0x9B05688C2B3E6C1F, 0x1F83D9ABFB41BD6B, 0x5BE0CD19137E2179)
SIGMA = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
]


def _rotate(x, shift):
    return ((x >> shift) | (x << (64 - shift))) & MASK


def _block(state, buf, counter):
    """One nonfinal BLAKE2b-256 block, matching BlakeBlock.compress."""
    words = unpack("<16Q", buf)
    v = list(state) + list(IV)
    v[12] ^= counter & MASK
    v[13] ^= counter >> 64

    def mix(a, b, c, d, x, y):
        v[a] = (v[a] + v[b] + words[x]) & MASK
        v[d] = _rotate(v[d] ^ v[a], 32)
        v[c] = (v[c] + v[d]) & MASK
        v[b] = _rotate(v[b] ^ v[c], 24)
        v[a] = (v[a] + v[b] + words[y]) & MASK
        v[d] = _rotate(v[d] ^ v[a], 16)
        v[c] = (v[c] + v[d]) & MASK
        v[b] = _rotate(v[b] ^ v[c], 63)

    for r in range(12):
        s = SIGMA[r % 10]
        for i in range(4):
            mix(i, 4 + i, 8 + i, 12 + i, s[2 * i], s[2 * i + 1])
        for i in range(4):
            mix(i, 4 + (i + 1) % 4, 8 + (i + 2) % 4, 12 + (i + 3) % 4,
                s[8 + 2 * i], s[9 + 2 * i])
    return tuple(state[i] ^ v[i] ^ v[i + 8] for i in range(8))


def declarations(i: int, raw: bytes) -> str:
    """Prove digest{i} about the existing complete CodeImage.File raw{i}."""
    msg = DOMAIN + raw
    blocks = (len(msg) - 1) // 128  # Reserve even a full final block for Lean.
    digest = bytearray(blake2b(msg, digest_size=32).digest())
    digest[-1] |= 1
    state = (IV[0] ^ 0x01010020, *IV[1:])
    previous = f"(SoraSwap.CodeDigest.start raw{i})"
    lines = []
    start = 0
    for end in range(1, blocks + 1):
        state = _block(state, msg[(end - 1) * 128:end * 128], end * 128)
        if end == blocks or end - start == STRIDE:
            words = ",".join(f"0x{w:016x}" for w in state)
            theorem = f"digestStep{i}_{end}"
            lines += [
                f"theorem {theorem} : SoraSwap.CodeDigest.progress raw{i} {end} = ⟨{words}⟩ :=",
                f"  SoraSwap.CodeDigest.resume {end - start} {previous} (by decide +kernel)",
            ]
            start, previous = end, theorem
    lines += [
        f"theorem digest{i} : SoraSwap.CodeDigest.hash raw{i} = 0x{digest[::-1].hex()} :=",
        f"  SoraSwap.CodeDigest.finalized {previous} (by decide +kernel) (by decide +kernel)",
    ]
    return "\n".join(lines)
