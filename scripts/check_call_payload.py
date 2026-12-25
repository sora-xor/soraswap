#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare browser contract-call payloads with the fixed compact Norito layout.

Only public fixture bytes are used. These comparisons assume successful native
admission, resolved fee components and public metadata. They never sign or
submit and cannot establish what a live client or node encoded.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

import check_call_frames as calls
import check_identifier_frames as ids
from check_argument_record import marked, part, sequence, signatures
from check_identifier_frames import one

ROOT = Path(__file__).resolve().parents[1]
DEFAULT = ROOT / "formal/SoraSwap"
NETWORK = bytes(range(32))  # Synthetic marked genesis hash
AUTHORITY = ids.account(369)[1][8:]  # Public RFC 8032 test 1 commitment
CREATED = 1700000000000
TTL = 900000
GAS = 1500000
CASES = (
    ("emptyCall", "dlmm_hooks.hook_manager.native_twamm_tick", ()),
    ("reserve", "cover.policy_manager.fund_reserve", ((0, ids.BASE, 125, 2),)),
    ("fees", "n3x.n3x_hub.claim_fees", ((0, ids.BASE, 128, 0), (1, ids.SECOND, 2**80 + 1, 28))),
)


def u64(n: int) -> bytes:
    if type(n) is not int or not 0 < n < 2**64:
        raise ValueError("expected a positive u64 in a browser fixture")
    return n.to_bytes(8, "little")


def some(n: int) -> bytes:
    return b"\1" + part(u64(n))


def quantity(mantissa: int, scale: int) -> bytes:
    """Ordinary Quantity has two compact fields and a four-byte scale."""
    if (type(mantissa) is not int or type(scale) is not int or not 0 < mantissa < 2**511
            or not 0 <= scale <= 28 or (scale and mantissa % 10 == 0)):
        raise ValueError("expected a positive canonical fee quantity")
    value = mantissa.to_bytes(1 + mantissa.bit_length() // 8, "little", signed=True)
    return part(len(value).to_bytes(4, "little") + value) + part(scale.to_bytes(4, "little"))


def fee(gas: int, charges: tuple) -> bytes:
    rows = []
    previous = -1
    for kind, uuid, mantissa, scale in charges:
        if type(kind) is not int or not previous < kind <= 1:
            raise ValueError("review charge order")
        previous = kind
        rows.append(part(kind.to_bytes(4, "little")) + part(ids.asset(uuid)[1]) + part(quantity(mantissa, scale)))
    return bytes(4) + part(part(sequence(rows)) + part(some(gas)))


def metadata(addr: str, code: bytes, method: str, fields: list) -> bytes:
    entries = {"contract_address": addr, "contract_code_hash": code.hex(), "contract_entrypoint": method}
    if fields:
        if len(dict(fields)) != len(fields):
            raise ValueError("duplicate metadata argument")
        entries["contract_payload"] = dict(fields)
    rows = []
    for name, value in sorted(entries.items()):
        # Metadata stores a Name and Json in each length-prefixed tuple.
        # JsonWireRef wraps a single string containing the canonical JSON.
        text = json.dumps(value, ensure_ascii=False, separators=(",", ":"), sort_keys=True).encode()
        rows.append(part(part(name.encode())) + part(part(part(text))))
    return sequence(rows)


def payload(network: bytes, authority: bytes, created: int, executable: bytes, ttl: int,
            payment: bytes, meta: bytes) -> bytes:
    if len(network) != 32 or network[-1] & 1 == 0 or len(authority) != 50:
        raise ValueError("expected marked network and 50-byte authority")
    domain = bytes(4) + part(network)
    account = u64(len(authority)) + authority
    # The browser uses an explicit lifetime, no nonce and no attachments.
    return b"".join(map(part, (domain, account, u64(created), executable, some(ttl), b"\0", payment, meta, b"\0")))


def hashes(raw: bytes) -> tuple[bytes, bytes]:
    """The signing message covers the bare payload. The transaction ID adds the external-entrypoint tag."""
    return marked(raw), marked(bytes(4) + part(raw))


def example(root: str, params: tuple, charges: tuple, maximum: bool = False) -> tuple[list, tuple]:
    target = calls.target(root)
    entries, record = calls.arguments(params, maximum)
    fields = list(reversed(entries))
    executable = calls.encode(*target, record)[1]
    payment = fee(GAS, charges)
    meta = metadata(*target, fields)
    raw = payload(NETWORK, AUTHORITY, CREATED, executable, TTL, payment, meta)
    return fields, (payment, meta, raw, *hashes(raw))


def vector(data: bytes) -> str:
    return "[" + ",".join(map(str, data)) + "]"


def render(roots: dict) -> str:
    lines = ids.header("CallPayload", "live")
    for case, root, charges in CASES:
        fields, data = example(root, roots[root], charges)
        args = ",".join(f'("{k}","{v}")' for k, v in fields)
        limits = ",".join(f'({k},"{ids.asset(a)[0]}",{m},{s})' for k, a, m, s in charges)
        expression = (f'live 369 "{root}" [{args}] "{calls.target(root)[0]}" '
                      f'{vector(NETWORK)} {vector(AUTHORITY)} {CREATED} {TTL} {GAS} [{limits}]')
        ids.theorem(lines, case, expression, data)
    return "\n".join([*lines, "end SoraSwap.CallPayloadVectors", ""])


# SHA-256 over the rows obtained from equivalent Rust carriers, streaming
# and buffering the bare payload. Use both charge slots, the largest signed
# positive V1 mantissa and the smallest positive unit at scale 28.
LAYOUTS = "bfcc7a96fd7d59f22d2e88beec3cc8db305ac3a821dcf05d526923a6044a732a"


def inventory(roots: dict) -> None:
    charges = ((0, ids.BASE, 2**511 - 1, 0), (1, ids.SECOND, 1, 28))
    rows = []
    for root, params in roots.items():
        _, data = example(root, params, charges, maximum=True)
        rows.append(" ".join([root, *(field.hex() for field in data)]) + "\n")
    if len(rows) != 87 or sha256("".join(rows).encode()).hexdigest() != LAYOUTS:
        raise ValueError("review signed payload layout inventory")


def sources(iroha: Path) -> dict[str, str]:
    src = calls.sources(iroha)
    src["browser"] = (ROOT / "scripts/serve_contract_console.py").read_text(encoding="utf-8")
    extra = {
        "id": "iroha_data_model/src/id", "meta": "iroha_model_base/src/metadata",
        "json": "iroha_primitives/src/json", "conststr": "iroha_primitives/src/conststr",
        "routes": "iroha_torii_shared/src/route_catalog", "torii": "iroha_torii/src/lib",
        "routing": "iroha_torii/src/routing", "accepted": "iroha_core/src/tx",
        "construction": "iroha_data_model/src/transaction/signed/builder_construction",
    }
    for key, path in extra.items():
        src[key] = (iroha / "crates" / f"{path}.rs").read_text(encoding="utf-8")
    return src


def reviewed(src: dict[str, str]) -> dict[str, str]:
    # AdmittedEntrypoint also has an entrypoint method. Pin both accessors
    # together on the AcceptedTransaction used by the ingress comparison.
    src = {**src, "accepted": one(src["accepted"], r"^impl<'tx> AcceptedTransaction<'tx> \{.*?^\}$")}

    def functions(key, names, pad=""):
        return "\n".join(one(src[key], rf"^{pad}(?:pub(?:\(\w+\))? )?(?:const )?(?:unsafe )?"
                             rf"fn {name}[<(].*?^{pad}\}}$") for name in names.split())

    def blocks(key, declarations):
        return "\n".join(one(src[key], rf"^impl {re.escape(decl)} \{{.*?^\}}$") for decl in declarations)

    signed, num, browser = src["signed"], src["num"], src["browser"]
    return {
        "timing": "\n".join([
            *(one(browser, rf"^{key} = [^\n]+$") for key in
              ("BROWSER_CALL_TTL_MS", "CANONICAL_QUANTITY_RE", "FEE_CHARGE_KIND_ORDER")),
            *(one(browser, rf"^def {name}\(.*?(?=^def )") for name in
              ("iroha_transaction_signing_message", "validate_authority_fee_payment_intent",
               "validate_prepared_transaction", "validate_contract_call_response", "verify_local_call_intent")),
            one(browser, r"^    if preserve_shell_timing:\n.*?^        signature_b64 = sign_transaction_message_ed25519\(.*?^        \)$"),
            one(signed, r"^pub const DEFAULT_TRANSACTION_TIME_TO_LIVE: [^\n]+;$"),
        ]),
        "payload": "\n".join([
            one(signed, r"^    /// Closed security domain signed into every transaction payload\."
                        r".*?^    pub struct TransactionPayload \{.*?^    \}$"),
            one(src["id"], r"^    pub struct NetworkId\([^\n]+;$"),
            one(src["id"], r"^    impl core::str::FromStr for NetworkId \{.*?^    \}$"),
            functions("id", "as_genesis_hash", "        "),
            blocks("id", ("norito::core::SerializePayload for NetworkId",)),
            one(src["crypto"], r"^impl<T> norito::core::SerializePayload for HashOf<T> \{.*?^\}$"),
            # Creation time and TTL use the fixed-width scalar encoder.
            # Check both macro bodies and the actual type instantiations.
            one(src["core"], r"^macro_rules! impl_le_scalar \{.*?^\}$"),
            one(src["core"], r"^impl_le_scalar!\(u64\);$"),
            one(src["core"], r"^macro_rules! impl_checked_scalar \{.*?^\}$"),
            one(src["core"], r"^impl_checked_scalar!\(NonZeroU64 as u64, .*?^\}\);$"),
        ]),
        # The browser submits the bare payload and a detached signature.
        # Torii compares the decoded value AND its bytes against the rebuilt
        # call, then carries that payload through the signed envelope. The
        # C10 asset_custody review pins the V1 and payload slice decoders.
        # Authentication, admission and later execution remain separate.
        "handoff": "\n".join([
            *(one(src[key], r"^ +CONTRACTS_CALL_POST => [^\n]+;$") for key in ("routes", "torii")),
            one(src["torii"], r"^async fn handler_post_contract_call\(.*?^\}$"),
            functions("routing", "app_api_transaction_draft prepare_contract_call_request "
                      "decode_app_api_transaction_payload_b64"),
            one(src["lib"], r"^    pub trait Decode: .*?^    \}$"),
            functions("lib", "decode_adaptive", "    "),
            functions("core", "decode_canonical_value validate_decode_consumption"),
            one(signed, r"^impl<'de> norito::DeserializePayload<'de> for model::TransactionPayload \{.*?^\}$"),
            one(signed, r"^    pub const fn payload\(&self\) -> &TransactionPayload \{.*?^    \}$"),
            functions("construction", "from_payload", "    "),
            functions("signed", "with_fee_payment_intent try_build_with_signature build_with_witness", "    "),
            one(src["torii"], r"^async fn submit_prepared_contract_call\(.*?^\}$"),
            one(src["torii"], r"^pub\(crate\) async fn submit_signed_transaction_for_ingress\(.*?^\}$"),
            one(src["torii"], r"^async fn admit_signed_transaction_for_ingress\(.*?^\}$"),
            blocks("signed", ("iroha_version::codec::EncodeVersioned for SignedTransaction",)),
            functions("torii", "decode_signed_transaction_for_ingress"),
            functions("accepted", "entrypoint external", "    "),
        ]),
        "fees": "\n".join([
            one(signed, r'^    #\[norito_schema\(name = "[^"]+::FeeChargeKind"\)\].*?'
                        r'^    pub enum FeePaymentIntent \{.*?^    \}$'),
            functions("signed", "charge_limits", "    "),
            one(signed, r"^    pub fn validate\(&self\) -> Result<\(\), FeePaymentIntentError> \{.*?^    \}$"),
            blocks("asset", ("norito::json::JsonDeserialize for AssetDefinitionId",)),
            functions("asset", "parse_json_address_text", "    "),
        ]),
        "quantity": "\n".join([
            one(num, r"^const MAX_QUANTITY_MANTISSA_DECIMAL_DIGITS: .*?^const MAX_CANONICAL_QUANTITY_TEXT_BYTES: [^\n]+;$"),
            functions("num", "from_canonical_json_text from_canonical_json_text_with", "    "),
            functions("num", "quantity_mantissa_from_canonical_le_bytes_with quantity_mantissa_from_canonical_le_bytes"),
            blocks("num", ("JsonDeserialize for Quantity", "SerializePayload for Quantity", "SerializePayload for Numeric")),
            one(num, r"^    impl norito::core::SerializePayload for BigIntView<'_> \{.*?^    \}$"),
            one(num, r"^    /// Borrowed wire-compatible view used to serialize and size a canonical numeric\."
                     r".*?^    pub\(super\) struct NumericScaleHelperView<'a> \{.*?^    \}$"),
        ]),
        "metadata": "\n".join([
            one(src["meta"], r"^    pub struct Metadata\([^\n]+;$"),
            functions("meta", "insert", "    "),
            blocks("meta", ("ncore::SerializePayload for Metadata", "ncore::SerializePayload for MetadataEntryRef<'_>")),
            one(src["name"], r"^    #\[derive\(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, IntoSchema\)\]"
                            r"\n    #\[repr\(transparent\)\].*?^    pub struct Name\([^\n]+;$"),
            one(src["json"], r"^pub const MAX_JSON_BYTES: [^\n]+;$"),
            blocks("conststr", ("Ord for ConstString",)),
            blocks("crypto", ("core::fmt::Display for Hash",)),
            functions("crypto", "fmt_hex", "    "),
            # MetadataEntryRef uses the default non-byte sequence path.
            one(src["core"], r"^    fn __norito_byte_elements\(values: &\[Self\]\) -> Option<&\[u8\]>\n"
                             r"    where\n.*?^    \}$"),
            one(src["core"], r"^impl EntryCount \{.*?^\}$"),
            functions("core", "write_element_sequence write_entry_count write_framed_payload"),
            one(src["core"], r"^macro_rules! impl_text_payload \{.*?^\}$"),
            one(src["core"], r"^impl_text_payload!\(Cow<'_, str>\);$"),
            one(src["json"], r"^#\[derive\(Encode, norito::NoritoSchema\)\]\n#\[norito_schema\(name = [^\n]+\n"
                             r"struct JsonWireRef<'a>\([^\n]+;$"),
            blocks("json", ("norito::core::SerializePayload for Json",)),
            functions("json", "new try_new canonicalize_text serialize_canonical_value from_norito_value_ref "
                      "try_from_canonical_string", "    "),
        ]),
    }


REVIEWED = {
    "timing": "2d6c6de00e87e9e4f2848658f2b4a2d1406b3ab3c1a75be5c90b517a3180bf2e",
    "payload": "cacc4c0ef1e859a1b6c82f11fca91e6389e7ec03fd9a013f52e1fdac7a269a54",
    "handoff": "a926b34cda9f214ed37d52b213000f7e5b80adfbabcfc005632bcbd8c7a44804",
    "fees": "0d3da79b373047f8126fe65d0a179109d1ab19e7bfbdb4856119e4e5f4e18b51",
    "quantity": "e48dd1203d0a509a402701b0eba6dc4fba028ba5b14362561ec293a757dba545",
    "metadata": "1a251ba4788314512748e5a1749cab781b819e6aefbbff9f78ad0bd688c8dcaf",
}


def check(src: dict[str, str]) -> None:
    for name, source in reviewed(src).items():
        if sha256(source.encode()).hexdigest() != REVIEWED[name]:
            raise ValueError(f"review payload source for {name}")
    # Reuse the client builder, authority, executable and typed-hash paths.
    calls.check(src)


def compare(roots: dict, lean: str) -> None:
    if lean != render(roots):
        raise ValueError("review CallPayloadVectors.lean against the reconstructed bare payloads")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path)
    parser.add_argument("--vectors", type=Path, default=DEFAULT, help="formal/SoraSwap directory")
    args = parser.parse_args()
    try:
        check(sources(args.iroha))
        roots = signatures((args.vectors / "AssetSignatures.lean").read_text(encoding="utf-8"))
        inventory(roots)
        compare(roots, (args.vectors / "CallPayloadVectors.lean").read_text(encoding="utf-8"))
    except (OSError, ValueError, KeyError) as exc:
        parser.exit(1, f"{exc}\n")
    print("Checked 87 browser payload layouts, three Lean vectors and both marked hashes.")


if __name__ == "__main__":
    main()
