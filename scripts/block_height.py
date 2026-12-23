"""Read committed block heights and apply offsets without shell integer truncation."""

import argparse
import os
import sys

from normalize_contract_view_response import parse_exact_json


def sample(stream, key=None):
    try:
        value = parse_exact_json(stream.read())
        if key is not None:
            value = value[key]
    except (ValueError, KeyError, TypeError, RecursionError):
        return 0
    return value if type(value) is int and 0 <= value < 2**64 else 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("height", type=int)
    parser.add_argument("--offset", nargs="+", type=int)
    args = parser.parse_args()
    if not 0 <= args.height < 2**64:
        parser.error("block height is outside the unsigned 64-bit range")
    if args.offset:
        # Lookbacks stop at the first block. A future deadline must fit.
        target = max(1, args.height + sum(args.offset))
        if target >= 2**64:
            parser.error("target exceeds the maximum block height")
        print(target)
    else:
        with os.fdopen(3) as status, os.fdopen(4) as operator:
            print(max(args.height, sample(sys.stdin), sample(status, "blocks"),
                      sample(operator, "committed_height")))
