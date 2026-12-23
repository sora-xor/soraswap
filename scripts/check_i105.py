#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the I105 projection, Rust codec and authority conversion path.

The checks assume successful public-key parsing, adequate resources and the
selected binaries corresponding to the reviewed sources. They read sources
only. The signer commitment checker covers key-to-account derivation.
"""
import argparse
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
REVIEWED = {
    "canonical": "60bf3f40f7024a70f15951c9dbf5412b21b85cf4792b3fe6c82a4820273c5fba",
    "payload": "8491dcba1f79dc71509ff060c02cae7c23aed1b4b45be37b99844500b4e25f13",
    "readings": "160adb9558ac91503536f96a2b3060aff13a111a97fe24c793d378eae7945b09",
    "binding": "b70ac0a58ca4653db611b341b9fbc5e8c9a33dc0abf12174e1d189e310cbdc7a",
    "guard": "3d621fa3ee1f70cdf2a4b09619547ea0a70d97dac6a6f7704543e0b9885b716b",
    "symbols": "8955614ae9a7224595c8913e6a41cf2ef2e661c65a456cba6d4b286b5bfd6792",
    "radix": "32ffa492bd8921591b9114d167bebacff76adf886b54bdbf2a532077a08a311c",
    "groups": "91f4c81261ddc970252e20b21b9b7a452effe7ddeac170ba10944764233fbe59",
    "horner": "0bc666f14b3e594c2824217d10028623d7d89983b5c77a3ce50e9d9041037fd2",
    "alphabet": "aff3c35f049af5e5aa77217beab2d1b8086af3f92b825013fc5f172224a7ce7a",
    "checksum": "bce3d34e3b9c46a344c41aa553a84d281ea2a1fb11dc3534993a00e427ada353",
    "sentinels": "7c22374e03d0c4ac464c1955d10907a1daf6271fcb97c0b7083e1004d3825fc8",
    "conversion": "3d4b5f3d19f08b9da7527669feb7b517e800a40c5e07def6a8f01c19919c8e95",
    "parser": "d24958a5f12b8b1c733ac8210580bc964039fe6225f4c578f905c5a545f2c26d",
    "address": "f4858d26c953a4fe1496e590b4b2ae771840879a9b154a04f11a057564ee0605",
    "cli": "6cd633339ed3f7bbaba35f331a77897143b4c9a1e25be4d3dea98092f6a4b7cb",
    "console": "8ca4e4030bdfe177d3c389503d5977ee57131b64bd1cc9c682112410124ccf76",
    "native": "f83b0f2bf74de13f2c7ba0cbad9577890158014dce7b05053265d21073846fa8",
}


def sources(iroha: Path) -> dict[str, str]:
    formal = ROOT / "formal/SoraSwap"
    model = iroha / "crates/iroha_data_model/src"
    deploy = ROOT / "tools/contract_deploy/src"
    return {
        "canonical": (formal / "I105.lean").read_text(),
        "payload": (formal / "I105Payload.lean").read_text(),
        "readings": (formal / "I105Readings.lean").read_text(),
        "binding": (formal / "Authority.lean").read_text(),
        "guard": (ROOT / "scripts/iroha_i105.py").read_text(),
        "symbols": (formal / "I105Symbols.lean").read_text(),
        "radix": (formal / "I105Radix.lean").read_text(),
        "groups": (formal / "I105Groups.lean").read_text(),
        "horner": (formal / "I105Horner.lean").read_text(),
        "address": (model / "account/address.rs").read_text(),
        "commitment": (model / "account/commitment.rs").read_text(),
        "account": (model / "account.rs").read_text(),
        "bech32": (model / "bech32.rs").read_text(),
        "cli": (iroha / "crates/iroha_cli/src/address.rs").read_text(),
        "console": (ROOT / "scripts/serve_contract_console.py").read_text(),
        "main": (deploy / "main.rs").read_text(),
        "verifier": (deploy / "call_intent.rs").read_text(),
    }


# Keep repeated in-memory mutation checks cheap. Cache by full source text
# so replacing even one character forces that source to be read again.
@lru_cache(maxsize=256)
def single(source: str, pattern: str) -> str:
    matches = list(re.finditer(pattern, source, re.M | re.S))
    if len(matches) != 1:
        raise ValueError(f"expected one I105 definition matching {pattern}")
    return matches[0].group()


def block(source: str, declaration: str) -> str:
    return single(source, rf"^{re.escape(declaration)} \{{.*?^\}}$")


def functions(source: str, names: str, *, within: str = "") -> str:
    if within:
        source = block(source, within)
    indent = "    " if within else ""
    return "\n".join(
        single(source, rf"^{indent}(?:pub(?:\(super\)|\(crate\))? )?(?:const )?fn "
               rf"{name}[<(].*?^{indent}\}}$") for name in names.split()
    )


def constants(source: str, names: str) -> str:
    return "\n".join(
        single(source, rf"^(?:pub(?:\(super\)|\(crate\))? )?(?:const|static) {name}: .*?;$")
        for name in names.split()
    )


def definitions(source: str, names: str) -> str:
    return "\n".join(single(source, rf"^def {re.escape(name)} [^\n]*(?:\n [^\n]*)*")
                     for name in names.split())


def projection(source: str, names: str) -> str:
    return "\n".join([single(source, r"^namespace Projection$.*?^end Projection$"),
                      *(single(source, rf"^theorem {name}\b.*? := by$") for name in names.split())])


def reviewed(s: dict[str, str]) -> dict[str, str]:
    a, c, b = s["address"], s["commitment"], s["bech32"]
    account, cli = s["account"], s["cli"]
    return {
        "canonical": projection(s["canonical"], "ed_valid ed_width range round_trip parse_iff no_extra_digit "
                                               "unique parse_render_iff wrong_chain"),
        "payload": projection(s["payload"], "decode_number decode_body body_decode check_iff native_iff native_eq"),
        "readings": projection(s["readings"], "candidate_iff candidate_bounds reading_iff unique_reading resolve_iff decode_eq"),
        "binding": "\n".join([
            projection(s["binding"], "read_iff agree binding_iff matching converted rejected load_exact loaded delivered from_loader"),
            single(s["binding"], r"^structure Exact .*?(?=^$)"),
        ]),
        "guard": s["guard"],
        "symbols": single(s["symbols"], r"^namespace Projection$.*?^end Projection$"),
        "radix": definitions(s["radix"], "value digits number bytes push little limbs"),
        "groups": "\n".join([
            projection(s["groups"], "byte_join head_eq chunks_eq input bounds cons_value carry_loop "
                       "finish_ok push_eq consume_eq represented capacity"),
            definitions(s["groups"], "magnitude"),
            single(s["groups"], r"^structure Represents .*?(?=^$)"),
        ]),
        "horner": projection(s["horner"], "block_eq padded top trim significant shortest projection "
                             "space leading restore round_trip exact_body renderer checked authority"),
        "alphabet": "\n".join([
            constants(a, "I105_BASE_U8 I105_BASE BASE58_ALPHABET IROHA_POEM_KANA_HALFWIDTH "
                      "I105_SYMBOLS I105_DIGITS_BY_SYMBOL"),
            functions(a, "i105_symbols i105_symbol_char i105_digits_by_symbol i105_symbol lookup_i105_digit"),
        ]),
        "checksum": "\n".join([
            constants(a, "I105_CHECKSUM_LEN"),
            functions(a, "i105_checksum_digits"),
            constants(b, "GENERATOR CHECKSUM_LEN"),
            block(b, "impl Variant"),
            block(b, "impl Polymod"),
            functions(b, "create_checksum"),
            block(b, "pub(crate) struct BytesToValues<'a>"),
            block(b, "impl<'a> BytesToValues<'a>"),
            block(b, "impl Iterator for BytesToValues<'_>"),
        ]),
        "sentinels": "\n".join([
            constants(a, "I105_SENTINEL_SORA I105_SENTINEL_TEST I105_SENTINEL_DEV "
                      "I105_SENTINEL_FALLBACK_PREFIX CHAIN_DISCRIMINANT_SORA "
                      "CHAIN_DISCRIMINANT_TEST CHAIN_DISCRIMINANT_DEV"),
            functions(a, "write_i105_sentinel"),
            constants(c, "NAMED_CHAIN_DISCRIMINANTS NUMERIC_SENTINEL_PREFIX MAX_NUMERIC_SENTINEL_DIGITS"),
            functions(c, "numeric_sentinel strip_ascii_prefix"),
        ]),
        "conversion": "\n".join([
            single(c, r"^use super::\{\n    address::\{.*?^\};$"),
            constants(c, "ACCOUNT_ID_LEN MAX_ID_DIGITS LONGEST_ID_PAYLOAD_SYMBOLS MAX_I105_PAYLOAD_SYMBOLS"),
            functions(c, "to_i105 visit_i105", within="impl AccountIdBytes"),
            functions(c, "base105_digits base105_to_bytes check_i105_payload decode_i105_payload"),
            functions(c, "i105_allocation_failure", within="impl AccountIdBytesError"),
        ]),
        # Parse every eligible numeric reading and reject ambiguity before
        # comparing the resolved discriminant with the expected one.
        "parser": "\n".join([
            constants(c, "ACCOUNT_ID_NORM_VERSION HEADER_VERSION"),
            functions(c, "from_bits", within="impl AccountClass"),
            functions(c, "parse from_i105 from_i105_for_discriminant", within="impl AccountIdBytes"),
            functions(c, "header_class named_i105_payload decode_i105 decode_numeric_i105 resolve_numeric_readings"),
        ]),
        "address": "\n".join([
            functions(a, "from_account_id to_account_id to_i105 to_i105_for_discriminant "
                      "from_i105 from_i105_for_discriminant parse_encoded parse_precharged_i105",
                      within="impl AccountAddress"),
            functions(c, "has_i105_sentinel i105_decode_scratch"),
            functions(account, "new id_bytes from_id_bytes to_account_address to_i105_for_discriminant "
                      "canonical_i105 parse_encoded", within="impl AccountId"),
        ]),
        "cli": "\n".join([
            block(cli, "impl Run for Command"),
            block(cli, "pub struct Convert"),
            block(cli, "impl Convert"),
            block(cli, "enum OutputFormat"),
            functions(cli, "resolve_address_network_context resolve_address_expect_prefix "
                      "parse_address_input encode_address_literal"),
        ]),
        "console": "\n".join([
            single(s["console"], r"^from iroha_i105 import authority_matches$"),
            *(single(s["console"], rf"^{name}_NETWORK_PREFIX = [^\n]+$") for name in
              ("DEFAULT", "TESTNET", "TAIRA")),
            *(single(s["console"], rf"^def {name}\(.*?(?=^(?:def |@dataclass))") for name in
              ("infer_network_prefix", "derive_authority_from_public_key")),
            single(s["console"], r"^    authority = authority_override$.*?^    return SignerBinding\(.*?^    \)$"),
        ]),
        "native": "\n".join([
            constants(a, "DEFAULT_CHAIN_DISCRIMINANT CHAIN_DISCRIMINANT"),
            block(a, "thread_local!"),
            block(a, "impl ChainDiscriminantGuard"),
            block(a, "impl Drop for ChainDiscriminantGuard"),
            functions(a, "chain_discriminant"),
            functions(c, "i105_decode_scratch"),
            block(account, "impl norito::json::JsonDeserialize for AccountId"),
            functions(account, "account_id_from_json_str reserve_account_literal_json_decode"),
            single(s["main"], r"^fn run\(args: Arguments\).*?^    if args.command == Command::VerifyCall \{.*?^    \}$"),
            block(s["verifier"], "struct Call"),
            single(s["verifier"], r"^pub fn verify\(.*?^    call\.fee_payment\.validate\(\)\?;$"),
            functions(s["verifier"], "verify_authority"),
        ]),
    }


def check(src: dict[str, str]) -> None:
    selected = reviewed(src)
    if selected.keys() != REVIEWED.keys():
        raise ValueError("incomplete I105 source coverage")
    for name, body in selected.items():
        if sha256(body.encode()).hexdigest() != REVIEWED[name]:
            raise ValueError(f"review {name} against I105")
    alphabet = "".join(re.findall(r'"([^"])"', selected["alphabet"]))
    if len(set(alphabet)) != 105 or len(alphabet) != 105:
        raise ValueError("expected 105 distinct I105 characters")
    if "".join(re.findall(r'"([^"]+)"\.toList', definitions(src["symbols"], "alphabet"))) != alphabet:
        raise ValueError("Lean and Iroha disagree on I105 symbol order")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path)
    check(sources(parser.parse_args().iroha))
    print("Checked I105 symbols, checksum, account conversion and native authority parsing")
