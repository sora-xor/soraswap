#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the bare Norito ContractInvocation and Executable::ContractCall bytes.

Fixtures use synthetic Bech32m addresses, synthetic artifact bytes and public
argument examples. Native artifact admission, transaction fields outside the
executable, signing and execution are outside this comparison.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re

import check_argument_record as records
import check_identifier_frames as identifiers
from check_identifier_frames import one

ROOT = Path(__file__).resolve().parents[1]
DEFAULT = ROOT / "formal/SoraSwap"
CASES = (
    ("emptyCall", "dlmm_hooks.hook_manager.native_twamm_tick"),
    ("reserve", records.RESERVE),
    ("fees", "n3x.n3x_hub.claim_fees"),
    ("sale", "launchpad.sale_factory.create_token_sale"),
)
CODE_DOMAIN = b"iroha:ivm:contract-artifact:v1\0"


def address(image: bytes) -> str:
    """Make a V1 fixture. No deployer, deployment or ownership is implied."""
    hrp = b"irohac"
    charset = "qpzry9x8gf2tvdw0s3jn54khce6mua7l"
    raw = b"\1" + bytes(8) + sha256(image).digest()[:20]
    n = int.from_bytes(raw, "big") << 3
    symbols = [(n >> shift) & 31 for shift in range(230, -1, -5)]
    groups = [x >> 5 for x in hrp] + [0] + [x & 31 for x in hrp]
    value = 1
    for digit in groups + symbols + [0] * 6:
        top = value >> 25
        value = ((value & 0x1ffffff) << 5) ^ digit
        for bit, poly in enumerate((0x3b6a57b2, 0x26508e6d, 0x1ea119fa, 0x3d4233dd, 0x2a1462b3)):
            if top & (1 << bit):
                value ^= poly
    value ^= 0x2bc830a3
    symbols.extend((value >> shift) & 31 for shift in range(25, -1, -5))
    return hrp.decode() + "1" + "".join(charset[x] for x in symbols)


def target(root: str) -> tuple[str, bytes, str]:
    contract, _, method = root.rpartition(".")
    image = b"synthetic:" + contract.encode()
    return address(image), records.marked(CODE_DOMAIN + image), method


def arguments(params: tuple, maximum: bool) -> tuple[list, bytes | None]:
    if not params:
        return [], None
    if all(kind in records.NUMERIC for _, kind in params):
        values = {k: str(2**511 - 1) if maximum else "1" for k, _ in params}
        return list(values.items()), records.live(params, values)[2]
    return identifiers.row(params, maximum)


def encode(literal: str, code: bytes, method: str, record: bytes | None) -> tuple[bytes, bytes]:
    """Encode already admitted fields under the SoraSwap writer bounds."""
    if len(literal.encode()) != 60 or len(code) != 32 or code[-1] & 1 == 0:
        raise ValueError("review fixture address length or marked hash")
    if not re.fullmatch("[a-zA-Z_][a-zA-Z_0-9]{0,31}", method) or (record is not None and len(record) > 4659):
        raise ValueError("review writer selector or record size")
    part = records.part
    argument = b"\0" if record is None else b"\1" + part(len(record).to_bytes(8, "little") + record)
    invocation = part(part(literal.encode())) + part(code) + part(part(method.encode())) + part(argument)
    executable = b"\1\0\0\0" + part(invocation)
    return invocation, executable


def render(roots: dict) -> str:
    lines = identifiers.header("Call", "live")
    for case, root in CASES:
        literal, code, method = target(root)
        fields, record = arguments(roots[root], maximum=False)
        args = ",".join(f'("{k}","{v}")' for k, v in reversed(fields))
        hashes = ",".join(map(str, code))
        identifiers.theorem(lines, case, f'live 369 "{root}" [{args}] "{literal}" [{hashes}]',
                            encode(literal, code, method, record))
    return "\n".join([*lines, "end SoraSwap.CallVectors", ""])


# SHA-256 of the following rows also obtained by streaming and buffering bare
# Norito from equivalent Rust carriers using the native wire methods and derives.
LAYOUTS = "1b3a026952f27884b252bf677b046b7e47ee166dd921134e89c6d9763a30344c"


def inventory(roots: dict) -> None:
    rows, absent = [], 0
    for root, params in roots.items():
        _, record = arguments(params, maximum=True)
        absent += record is None
        invocation, executable = encode(*target(root), record)
        rows.append(f"{root} {invocation.hex()} {executable.hex()}\n")
    if len(rows) != 87 or absent != 3 or sha256("".join(rows).encode()).hexdigest() != LAYOUTS:
        raise ValueError("review bare call inventory")


def sources(iroha: Path) -> dict[str, str]:
    extra = {
        "account_address": "iroha_data_model/src/account/address",
        "smart": "iroha_data_model/src/smart_contract", "bech32": "iroha_data_model/src/bech32",
        "signed": "iroha_data_model/src/transaction/signed",
        "ordered": "iroha_data_model/src/transaction/signed/ordered_intent",
        "admission": "ivm_artifact_admission/src/lib", "deploy": "iroha_contract_deploy/src/lib",
    }
    result = identifiers.sources(iroha)
    result["client"] = (ROOT / "tools/contract_deploy/src/call_intent.rs").read_text(encoding="utf-8")
    for key, path in extra.items():
        result[key] = (iroha / "crates" / f"{path}.rs").read_text(encoding="utf-8")
    return result


def reviewed(src: dict[str, str]) -> dict[str, str]:
    def functions(key, names, pad=""):
        return "\n".join(one(src[key], rf"^{pad}(?:pub(?:\(\w+\))? )?(?:const )?fn {name}[<(].*?^{pad}\}}$")
                         for name in names.split())

    tx, signed = src["transaction"], src["signed"]
    return {
        # The local verifier checks the selected authority before creating the
        # builder. Successful upstream artifact and argument checks are inputs.
        "client": "\n".join([
            one(src["client"], r"^use iroha::\{.*?^use norito::json::\{Map, Value\};$"),
            one(src["client"], r"^struct Call \{.*?^\}$"),
            one(src["client"], r"^struct VerifiedCall \{.*?^\}$"),
            functions("client", "verify_authority verified_call_json read_intent verify_payload verify"),
            functions("call", "admit_arguments verified_call_artifact trusted_contract_intent"),
        ]),
        "builder": "\n".join([
            one(signed, r"^    pub struct TransactionPayload \{.*?^    \}$"),
            one(signed, r"^    pub fn new\(network_id: NetworkId,.*?^    \}$"),
            functions("signed", "new_with_time new_with_time_source set_ttl set_creation_time "
                      "with_metadata with_executable encode_payload", "    "),
            functions("ordered", "rebind_attachments", "    "),
            one(signed, r"^    pub fn payload_hash_bytes\([^\n]*\n.*?^    pub fn hash_as_entrypoint\([^\n]*\n.*?^    \}$"),
            one(signed, r"^impl norito::core::SerializePayload for ExternalEntrypointRef<'_> \{.*?^\}$"),
        ]),
        "artifact": "\n".join([
            one(src["deploy"], r"^pub const MAX_DEPLOYMENT_ARTIFACT_BYTES: [^\n]+;$"),
            # The C10 profile verifier now validates the production interface
            # and literal table directly in verify_contract_artifact_owned.
            functions("admission", "verify_contract_artifact_with_declared_profile verify_contract_artifact_for_profile "
                      "verify_contract_artifact_owned verified_from_parts"),
            one(src["smart"], r"^pub const CONTRACT_CODE_HASH_DOMAIN: [^\n]+;$"),
            functions("smart", "contract_code_hash"),
            functions("crypto", "new_from_chunks is_lsb_1 from_marked_bytes", "    "),
            one(src["crypto"], r"^impl norito::core::SerializePayload for Hash \{.*?^\}$"),
        ]),
        "address": "\n".join([
            one(src["smart"], r"^pub const CONTRACT_ADDRESS_HRP: .*?^pub const CONTRACT_ADDRESS_LITERAL_LEN_V1: .*?;$"),
            one(src["smart"], r"^    pub struct ContractAddress\([^\n]+;$"),
            *(one(src["smart"], rf"^impl {trait} for ContractAddress \{{.*?^\}}$")
              for trait in ("FromStr", "AsRef<str>", "norito::core::SerializePayload")),
            functions("smart", "decode_contract_address"),
            functions("smart", "derive dataspace_id", "    "),
            functions("account", "to_account_address", "    "),
            functions("account_address", "from_account_id canonical_bytes", "    "),
            src["bech32"].split("\n#[cfg(test)]")[0],
        ]),
        "invocation": "\n".join([
            one(tx, r"^    /// An executable transaction or trigger payload\..*?^    \}$"),
            one(tx, r"^    /// Bounded canonical bytes for one schema-bound Kotodama argument record\..*?"
                    r"^    pub struct ContractInvocation \{.*?^    \}$"),
            one(tx, r"^    pub fn try_new\(bytes: Vec<u8>\).*?^    \}$"),
            one(tx, r"^impl ncore::SerializePayload for ContractArgumentRecord \{.*?^\}$"),
            one(src["core"], r"^impl<T: SerializePayload> SerializePayload for Option<T> \{.*?^\}$"),
            functions("core", "tagged_len_prefixed_payload_len"),
            # The framed byte sink appends through the ordinary buffer now.
            functions("encoder", "for_byte_sink for_buffer write_array", "    "),
        ]),
        "bare": "\n".join([
            functions("lib", "encode_adaptive encode_adaptive_with_flags encode_adaptive_into "
                      "encode_adaptive_into_with_flags", "    "),
            functions("core", "encode_bare_with_flags"),
            one(src["crypto"], r"^impl<T: norito::codec::Encode> HashOf<T> \{.*?^\}$"),
            one(src["crypto"], r"^impl HashWriter \{.*?^impl std::io::Write for HashWriter \{.*?^\}$"),
        ]),
    }


REVIEWED = {
    "client": "6b4e9db9e78f6a532622d0b7aaf2de5d10742e47d925a839245b80ddc2f7b3ed",
    "builder": "7f8dd27eced5aa94e70d4f4706a9ac0ccd83184c5381c32a66507e1a3237cb32",
    "artifact": "2160a6d821ecf958645ff0313e0f2b61f33375c60f76be11492ad30d0a835ec1",
    "address": "f37d4cab939947cf4090ad0b1e4eb619f32873bad0c6230570e55b6095b32976",
    "invocation": "4e603ac8762b387718d645fae9d44c9456aa02acf57f155d87bbb45304ec01cf",
    "bare": "d913156f3f57870332c22e2b487f0a9270deaa1bd3807b5aa7d0a7aeef4023f1",
}


def check(src: dict[str, str]) -> None:
    for name, source in reviewed(src).items():
        if sha256(source.encode()).hexdigest() != REVIEWED[name]:
            raise ValueError(f"review call frame source for {name}")
    # Includes the entrypoint's optional record, scalar codecs, Norito
    # derives, compact field prefixes, counts and the hash marker.
    identifiers.check(src)


def compare(roots: dict, lean: str) -> None:
    if lean != render(roots):
        raise ValueError("review CallVectors.lean against the reconstructed bare calls")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path)
    parser.add_argument("--vectors", type=Path, default=DEFAULT, help="formal/SoraSwap directory")
    args = parser.parse_args()
    try:
        check(sources(args.iroha))
        roots = records.signatures((args.vectors / "AssetSignatures.lean").read_text(encoding="utf-8"))
        inventory(roots)
        compare(roots, (args.vectors / "CallVectors.lean").read_text(encoding="utf-8"))
    except (OSError, ValueError, KeyError) as exc:
        parser.exit(1, f"{exc}\n")
    print("Checked 87 bare contract calls, three absent records and four Lean vectors.")


if __name__ == "__main__":
    main()
