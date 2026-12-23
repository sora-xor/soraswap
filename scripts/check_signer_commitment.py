#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check single-key account derivation, account headers and the native signer's binding.

Only source files are read. Pin how verify-call loads its own configuration,
checks the canonical file record and compares the derived Ed25519 public bytes.
TOML decoding, filesystem guarantees, cryptographic primitives and
correspondence of a running binary to these sources remain external.
"""
import argparse
import ast
from hashlib import sha256
from pathlib import Path
import re

import check_privacy

ROOT = Path(__file__).resolve().parents[1]
REVIEWED = {
    "identity": "ea173bf4b8f8646aa73c6fc5c098ce04dd9a017c1ab8c09004c20f8825ae2352",
    "projection": "fc71b19e838b108d9bff3eaf23422d2e252c8d1505f29d4110742a7439eef311",
    "account": "943f276fb8ccbbb95558764663bde564156a3768d5cf52745b1dc81b31f9dd41",
    "header": "8f706c12d9451bd727db9083f59d145c2b532e6fea8b69283e60e0e336a3f76f",
    "framing": "f416624755e5f893aaee019809b9dd1bc0d0044144a1494eb97cd218fb1f0588",
    "digest": "0a970aac5fdb5866132db97475ae301ddfcb2d4cc36de75b6467626638b5e274",
    "curve": "58c8631478c1b24c179d3dc62c3fb29d0aba348428aeac8e9bbd63b3a0a5232f",
    "borrowing": "c2100015c0a90a22a7b12a4edd2ef387ae4ffa3c92474524254112ea4c0273a7",
    "binding": "884a6a0304e6ae79be7e2d1309e2917c863b11dd1b1c3d365c917d5b8bb782dc",
    "verifier": "5fda137301d7932616b335f5d7d94f39c300a79c69b36890b5ee40cb5d3179f8",
    "dispatch": "edfec5ffe1d8243a797ea4497897205ff54777736ceae3e2b1dd933f8b35352b",
    "loader": "52cc89470ec4b51a64a2895366e7849452bb98811e10ea9521c4cd77ca6f613c",
    "key_source": "c36ba89163e134411732ddcb7d7e0475179c296d9c57d78f8f2da8809c1b276a",
    "account_pair": "c6d81968637db022eb5c8a73211de9dacf308819e626c0033232f058f3d51e64",
    "pair_check": "b90fefa4248f84bee57ea7ecf9724b5312c7fb1dd5178c7e1029d40f5b0c7edb",
    "ed25519": "352e72e4bf84922357c9beaa1ce9dd7dbde01541da61ea3c39839b2953ec6131",
    "multicodec": "6e828be2a36001d59e47ca6d62398d0dfb2fcebbd52b24d57ff5f1eb51239ccc",
    "multihash_input": "16d7881a67be4ca644dde8f5a66567bbdaf6d36da23085f750ceff0b8d90c4c0",
    "seed_input": "204329787fcdcb267da659a1143173fa6a6bb224c10ebddc0821ae7db6489726",
    "seed_text": "775d8a4f224320ab39821ce696c999974133337a4ce42072ecd127b327ec9eec",
    "public_text": "d822b3a454a5bf16d19fcde5ae0abed1a6e65797b74bca6bff8b475b2dbaa658",
}


def sources(iroha: Path) -> dict[str, str]:
    model = iroha / "crates/iroha_data_model/src"
    crypto = iroha / "crates/iroha_crypto/src"
    client = iroha / "crates/iroha/src"
    return {
        "lean": (ROOT / "formal/SoraSwap/SignerCommitment.lean").read_text(),
        "identity": (ROOT / "formal/SoraSwap/BrowserIdentity.lean").read_text(),
        "console": (ROOT / "scripts/serve_contract_console.py").read_text(),
        "verifier": (ROOT / "tools/contract_deploy/src/call_intent.rs").read_text(),
        "deploy": (ROOT / "tools/contract_deploy/src/main.rs").read_text(),
        "client": (client / "client.rs").read_text(),
        "auth": (client / "client/canonical_request_auth.rs").read_text(),
        "config": (client / "config.rs").read_text(),
        "user": (client / "config/user.rs").read_text(),
        "key_file": (client / "config/private_key_file.rs").read_text(),
        "file_source": (iroha / "crates/iroha_config_base/src/file_source.rs").read_text(),
        "private_reader": (iroha / "crates/iroha_fs/src/lib.rs").read_text(),
        "account": (model / "account.rs").read_text(),
        "commitment": (model / "account/commitment.rs").read_text(),
        "curve": (model / "account/curve.rs").read_text(),
        "signer": (model / "account/signer_binding.rs").read_text(),
        "witness": (model / "account/witness.rs").read_text(),
        "crypto": (crypto / "lib.rs").read_text(),
        "algorithm": (crypto / "algorithm.rs").read_text(),
        "envelope": (crypto / "public_key_input.rs").read_text(),
        "ed25519": (crypto / "signature/ed25519.rs").read_text(),
        "multihash": (crypto / "multihash.rs").read_text(),
        "varint": (crypto / "varint.rs").read_text(),
        "public_text": (crypto / "public_key_text.rs").read_text(),
    }


def unique(source: str, pattern: str) -> str:
    matches = list(re.finditer(pattern, source, re.MULTILINE | re.DOTALL))
    if len(matches) != 1:
        raise ValueError(f"expected one signer commitment definition matching {pattern}")
    return matches[0].group()


def block(source: str, declaration: str) -> str:
    return unique(source, rf"^{re.escape(declaration)} \{{.*?^\}}$")


def functions(source: str, names: str, *, within: str = "") -> str:
    # Both owned and borrowed witnesses have binds and commitment_id_bytes.
    # bind_signer_key uses the borrowed witness.
    indent = ""
    if within:
        source = block(source, within)
        indent = "    "
    return "\n".join(
        unique(source, rf"^{indent}(?:pub(?:\(super\))? )?(?:const )?fn {name}[<(].*?^{indent}\}}$")
        for name in names.split()
    )


def reviewed_record(s: dict[str, str]) -> dict[str, str]:
    """Match the file parser's byte-for-byte reformatting check back to the seed."""
    crypto, mh = s["crypto"], s["multihash"]
    # PublicKey is implemented across several blocks. Select one definition
    # per method across those blocks, excluding same-named PrivateKey methods.
    public = "\n".join(re.findall(r"^impl PublicKey \{.*?^\}$", crypto, re.MULTILINE | re.DOTALL))
    return {
        # ULEB128 0x1300 and 0xed followed by length 32 give 802620 and ed0120.
        "multicodec": "\n".join([
            unique(s["algorithm"], r"^pub const ED_25519: [^\n]+;$"),
            block(s["algorithm"], "impl FromStr for Algorithm"),
            block(mh, "mod digest_function_private"),
            block(mh, "mod digest_function_public"),
        ]),
        "multihash_input": "\n".join([
            block(crypto, "impl FromStr for PrivateKey"),
            block(crypto, "impl FromStr for PublicKey"),
            functions(mh, "with_private_key_str with_public_key_str with_key_str "
                      "checked_hex_pairs decode_hex_pairs decode_multihash"),
            unique(s["varint"], r"^macro_rules! try_from_var_uint\(.*?^try_from_var_uint!\([^\n]+;$"),
            functions(s["varint"], "new", within="impl<B: AsRef<[u8]>> VarUint<B>"),
        ]),
        # FromStr accepts a nonzero seed or a consistent seed/public pair.
        # Only the native file path also compares the unprefixed seed spelling.
        "seed_input": "\n".join([
            functions(crypto, "from_bytes", within="impl PrivateKey"),
            functions(s["ed25519"], "parse_private_key", within="impl Ed25519Sha512"),
            functions(s["ed25519"], "validate_ed25519_seed_not_all_zero"),
        ]),
        "seed_text": "\n".join([
            block(crypto, "impl fmt::Display for ExposedPrivateKey"),
            functions(crypto, "normalize try_to_multihash_string encode_text "
                      "malformed_private_key_marker", within="impl ExposedPrivateKey"),
            functions(crypto, "try_to_bytes try_payload", within="impl PrivateKey"),
            functions(crypto, "zeroizing_secret_bytes_to_vec"),
            functions(mh, "encode_private_key_parts encode_key_parts multihash_hex_len "
                      "push_lower_varint_hex push_hex_byte upper_hex_into"),
        ]),
        # PublicKey::Display uses a separate streaming header formatter and
        # the same uppercase payload encoder as the private record.
        "public_text": "\n".join([
            unique(public, r"^    pub fn from_bytes\(.*?^    \}$"),
            unique(public, r"^    fn structural_components\(.*?^    \}$"),
            functions(crypto, "structural_components try_algorithm try_payload",
                      within="impl PublicKeyCompact"),
            block(crypto, "impl fmt::Display for PublicKey"),
            functions(s["public_text"], "new", within="impl<'a> PublicKeyText<'a>"),
            block(s["public_text"], "impl fmt::Display for PublicKeyText<'_>"),
            functions(crypto, "fmt_lower_varint_hex"),
            functions(mh, "public_key_digest_function fmt_upper_hex"),
        ]),
    }


def reviewed_pair(s: dict[str, str]) -> dict[str, str]:
    """The native read is independent of the console's earlier observation."""
    deploy, user, crypto = s["deploy"], s["user"], s["crypto"]
    return {
        # The CLI parses --config, reads that path once, and returns the
        # verify-call result before entering the deployment service.
        "dispatch": "\n".join([
            unique(deploy, r"^use iroha::\{.*?^\};$"),
            unique(deploy, r"^mod call_intent;$"),
            functions(deploy, "main"),
            functions(deploy, "parse", within="impl Arguments"),
            unique(deploy, r"^fn run\(args: Arguments\).*?"
                   r"^    if args\.command == Command::VerifyCall \{.*?^    \}$"),
        ]),
        "loader": "\n".join([
            functions(s["config"], "load_bytes_with_musubi_publication "
                      "load_bytes_with_musubi_publication_and_file_source "
                      "load_source_with_musubi_publication_and_file_source", within="impl Config"),
            unique(user, r"^    #\[config\(nested\)\]\n    /// Account configuration\.\n"
                   r"    pub account: Account,$"),
            unique(user, r"^#\[derive\([^\n]+\]\npub struct Account \{.*?^\}$"),
            unique(user, r"^    pub\(crate\) fn parse_with_musubi_file_source\(.*?^    \}$"),
        ]),
        # Exactly one source. A referenced file uses the configuration's
        # origin and the bounded private reader, with no inline fallback.
        "key_source": "\n".join([
            functions(user, "resolve_account_private_key"),
            unique(user, r"^impl ConfigFileSource for NativeConfigFiles \{.*?"
                   r"^        if request\.access == ConfigFileAccess::Private \{.*?^        \}$"),
            functions(s["file_source"], "read_checked"),
            functions(s["private_reader"], "read_private read_external"),
            unique(crypto, r"^pub const MAX_PRIVATE_KEY_FILE_BYTES: [^\n]+;$"),
            unique(s["key_file"], r"^pub\(super\) fn parse\(.*?^\}$"),
        ]),
        # The same configured public key feeds KeyPair::new and AccountId::of.
        # Include the emitter check and the returned account and pair fields.
        "account_pair": "\n".join([
            unique(user, r"^use crate::\{.*?^\};$"),
            functions(user, "parse_with_musubi_sections", within="impl Root"),
            functions(s["account"], "of", within="impl AccountId"),
        ]),
        "pair_check": "\n".join([
            block(crypto, "pub struct KeyPair"),
            unique(crypto, r"^    pub fn new\(public_key: PublicKey, private_key: PrivateKey\)"
                   r".*?^    \}$"),
            functions(crypto, "algorithm", within="impl PrivateKey"),
            functions(s["envelope"], "try_to_bytes", within="impl PublicKey"),
            functions(crypto, "parse_public_key_material"),
        ]),
        # The Ed25519 arm returns immediately. Derived equality compares
        # the compact algorithm tag and payload used by the borrowed view.
        "ed25519": "\n".join([
            unique(crypto, r"^enum PrivateKeyInner \{\n    Ed25519\([^\n]+,$"),
            unique(s["ed25519"], r"^pub type PrivateKey = [^\n]+;$"),
            block(crypto, "impl From<PrivateKey> for PublicKey"),
            unique(crypto, r"^    pub fn from_private_key\(private_key: &PrivateKey\).*?"
                   r"^            PrivateKeyInner::Ed25519\(secret\) => \{.*?^            \}$"),
            unique(crypto, r"^#\[derive\([^\n]+\]\n#\[norito_schema\([^\n]+\]\n"
                   r"#\[repr\(transparent\)\]\npub struct PublicKey\([^\n]+;$"),
            unique(crypto, r"^#\[derive\([^\n]+\]\n#\[norito_schema\([^\n]+\]\n"
                   r"#\[repr\(transparent\)\]\npub struct PublicKeyCompact \{.*?^\}$"),
            functions(crypto, "algorithm_tag new from_payload_parts", within="impl PublicKeyCompact"),
        ]),
    }


def reviewed(s: dict[str, str]) -> dict[str, str]:
    c = s["commitment"]
    return {
        **reviewed_pair(s),
        **reviewed_record(s),
        "identity": "\n".join([
            unique(s["identity"], r"^def ValidV1\b.*?\n\n"),
            *(unique(s["identity"], rf"^theorem {name}\b.*? := by$") for name in
              ("valid", "literal", "inputs", "delivered")),
            unique(s["lean"], r"^theorem wire_identity\b.*? := by$"),
        ]),
        "projection": unique(s["lean"], r"^namespace Projection$.*?^end Projection$"),
        "account": "\n".join([
            unique(s["account"], r"^    #\[derive\(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, "
                   r"norito::NoritoSchema\)\]\n    #\[norito_schema\([^\n]+\]\n"
                   r"    pub struct AccountId \{.*?^    \}$"),
            functions(s["account"], "new from_id_bytes id_bytes class", within="impl AccountId"),
            unique(c, r"^#\[derive\([^\n]+\]\npub struct AccountIdBytes\([^\n]+;$"),
        ]),
        # V1 renders the 50 account bytes as 0x and 100 lowercase hex
        # digits. The client checks its literal bound and ASCII grammar.
        "header": "\n".join([
            unique(s["client"], r'^include!\("client/canonical_request_auth\.rs"\);$'),
            unique(s["client"], r"^const CANONICAL_REQUEST_MAX_ACCOUNT_LITERAL_BYTES_V1: [^\n]+;$"),
            unique(s["client"], r"^const CANONICAL_REQUEST_MAX_SIGNATURE_BYTES_V1: [^\n]+;$"),
            functions(s["auth"], "encode_bounded_canonical_base64_value "
                      "canonical_request_public_key_header_value canonical_request_signature_header_value"),
            functions(s["auth"], "canonical_request_account_header_value "
                      "validate_canonical_request_account_literal"),
            functions(s["account"], "to_canonical_hex", within="impl AccountId"),
            functions(c, "to_canonical_hex", within="impl AccountIdBytes"),
            unique(c, r"^const LOWER_HEX_DIGITS: [^\n]+;$"),
        ]),
        # Single-key IDs have header 4, class 0, normalization version 2.
        # A one-byte length uses tag 0 and a big-endian u16 length uses tag 2.
        "framing": "\n".join([
            *(unique(c, rf"^(?:pub )?const {name}: [^\n]+;$") for name in (
                "ACCOUNT_ID_LEN", "ACCOUNT_ID_DIGEST_LEN", "ACCOUNT_ID_PERSONALIZATION",
                "ACCOUNT_ID_NORM_VERSION", "HEADER_VERSION", "CONTROLLER_SINGLE_KEY_TAG",
                "CONTROLLER_SINGLE_KEY_EXTENDED_TAG")),
            functions(c, "bits header from_bits", within="impl AccountClass"),
            functions(c, "write_single_key single_key_preimage header_class"),
            functions(c, "single_key assemble parse class as_bytes to_array", within="impl AccountIdBytes"),
        ]),
        "digest": "\n".join([
            unique(c, r"^use blake2::\{.*?^\};$"),
            unique(c, r"^struct DigestSink\([^\n]+;$"),
            block(c, "impl DigestSink"),
            block(c, "impl PreimageSink for DigestSink"),
            block(c, "impl PreimageSink for Vec<u8>"),
            functions(c, "commitment_digest"),
        ]),
        # The compact public-key tag for Ed25519 is 0. Its account curve is 1.
        "curve": "\n".join([
            block(s["algorithm"], "pub enum Algorithm"),
            block(s["algorithm"], "impl TryFrom<u8> for Algorithm"),
            unique(s["curve"], r"^impl CurveId \{.*?^    pub const fn as_u8\(.*?^    \}$"),
        ]),
        "borrowing": "\n".join([
            unique(s["crypto"], r"^impl KeyPair \{\n    /// Public key\.\n    #\[inline\]\n"
                   r"    pub fn public_key\(.*?^    \}$"),
            functions(s["envelope"], "algorithm payload"),
            functions(s["envelope"], "borrowed_algorithm borrowed_parts", within="impl PublicKey"),
        ]),
        "binding": "\n".join([
            functions(s["signer"], "bind_signer_key", within="impl AccountId"),
            functions(s["witness"], "try_from_controller commitment_id_bytes binds",
                      within="impl<'a> AuthorityWitnessRef<'a>"),
        ]),
        "verifier": "\n".join([
            unique(s["verifier"], r"^use iroha::\{.*?^\};$"),
            functions(s["verifier"], "verify_authority"),
            unique(s["verifier"], r"^pub fn verify\(.*?^    call\.fee_payment\.validate\(\)\?;$"),
        ]),
    }


def check(src: dict[str, str]) -> None:
    for name, text in reviewed(src).items():
        if sha256(text.encode()).hexdigest() != REVIEWED[name]:
            raise ValueError(f"review {name} against SignerCommitment and BrowserIdentity")
    # Also require the existing success path, including the console handoff,
    # the exact selected config operands and propagation of binding errors.
    check_privacy.native_checks(ast.parse(src["console"]), src["verifier"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path)
    check(sources(parser.parse_args().iroha))
    print("Checked Ed25519 key records and pairs, single-key commitments, canonical headers and signer binding")
