# SPDX-License-Identifier: Apache-2.0
"""Source checks and a differential test of the native I105 encoder."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_i105 as proof


def reference_digits(raw):
    leading = len(raw) - len(raw.lstrip(b"\0"))
    number = int.from_bytes(raw, "big")
    digits = []
    while number:
        number, digit = divmod(number, 105)
        digits.append(digit)
    return [0] * leading + digits[::-1]


class I105(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = subprocess.check_output(
            ["zsh", "-c", 'source scripts/common.sh; print -r -- "$SORASWAP_IROHA_ROOT"'],
            cwd=ROOT, text=True)
        cls.iroha = Path(root.strip())
        cls.src = proof.sources(cls.iroha)

    def test_reviewed(self):
        proof.check(self.src)

    def test_grouped_digits_against_big_integer(self):
        # All 51 zero-prefix lengths, including the all-zero ID. Distinct
        # bytes expose word ordering, and 0xff tails exercise long carries.
        samples = {bytes(50 - n) + tail[:n] for n in range(51)
                   for tail in (bytes(range(1, 51)), b"\xff" * 50)}
        # Bracket every significant-digit transition, including all powers
        # of 105^4 that fit in 400 bits, and the 32-bit input word boundaries.
        for base, powers in [(105, range(60)), (2, range(0, 400, 32))]:
            for power in powers:
                for offset in (-1, 0, 1):
                    samples.add((base**power + offset).to_bytes(50, "big"))
        cases = sorted(samples)

        # Preserve the visibility of the actual address constants. Only the
        # outer driver is synthetic. The encoder is extracted verbatim.
        source = "\n".join([
            "mod address {",
            proof.constants(self.src["address"], "I105_BASE_U8 I105_BASE"),
            "}",
            "use address::I105_BASE;",
            proof.constants(self.src["commitment"], "ACCOUNT_ID_LEN MAX_ID_DIGITS"),
            proof.functions(self.src["commitment"], "base105_digits"),
            """
fn main() {
    use std::io::Read;
    let mut input = Vec::new();
    std::io::stdin().read_to_end(&mut input).unwrap();
    let (ids, tail) = input.as_chunks::<ACCOUNT_ID_LEN>();
    assert!(tail.is_empty());
    for id in ids {
        let (digits, count) = base105_digits(id);
        assert!(count <= 60);
        println!("{:?}", &digits[..count]);
    }
}
""",
        ])
        with tempfile.TemporaryDirectory() as directory:
            tmp = Path(directory)
            (tmp / "probe.rs").write_text(source)
            subprocess.run(
                ["rustc", "--edition=2024", tmp / "probe.rs", "-o", tmp / "digits"],
                cwd=self.iroha, check=True, timeout=90,
            )
            rows = subprocess.check_output([tmp / "digits"], input=b"".join(cases), timeout=10)
        for raw, row in zip(cases, rows.splitlines(), strict=True):
            with self.subTest(raw=raw.hex()):
                self.assertEqual(json.loads(row), reference_digits(raw))

    def test_missing_or_ambiguous_definition(self):
        source = self.src["commitment"]
        function = proof.functions(source, "resolve_numeric_readings")
        for changed in (source.replace(function, ""), source + "\n" + function):
            with self.assertRaisesRegex(ValueError, "resolve_numeric_readings"):
                proof.check({**self.src, "commitment": changed})

    def test_changed_sources(self):
        for key, before, after, section in [
            ("canonical", "h = 4 ∧ curve ≠ 0", "h = 4", "canonical"),
            ("canonical", "chain.toNat = 369", "chain.toNat = 370", "canonical"),
            ("canonical", "digits 105 (width id)", "digits 104 (width id)", "canonical"),
            ("canonical", "render chain id = s", "True", "canonical"),
            ("canonical", "d = e ∧ a = b", "a = b", "canonical"),
            ("payload", "ws.reverse.flatMap word", "ws.flatMap word", "payload"),
            ("payload", "List.replicate zeros 0", "[]", "payload"),
            ("payload", "ds.drop (ds.length - 6) = checksum id", "True", "payload"),
            ("payload", "s.toList.take (sentinel chain).length = sentinel chain", "True", "payload"),
            ("readings", "List.range' 1 5", "List.range' 1 4", "readings"),
            ("readings", "≤ 16384", "≤ 10", "readings"),
            ("readings", "if d = expected", "if True", "readings"),
            ("binding", "line == authority chain pk", "true", "binding"),
            ("binding", "discriminant : cliChain = nativeChain", "discriminant : True", "binding"),
            ("binding", "header : d.wire.headers.account", "header : other", "binding"),
            ("binding", "readBinding d.input.pub", "readBinding otherPub", "binding"),
            ("guard", "range(59)", "range(58)", "guard"),
            ("guard", "0x2BC830A3", "1", "guard"),
            ("guard", "return line == ed25519_authority", "return True or line == ed25519_authority", "guard"),
            ("guard", "ED25519_PUBLIC_MULTIHASH_RE.fullmatch", "other.match", "guard"),
            ("console", "if not authority_matches(public_key", "if authority_matches(public_key", "console"),
            ("symbols", "ｳヰﾉ", "ｳｲﾉ", "symbols"),
            ("symbols", "5 * (5 - i)", "5 * i", "symbols"),
            ("radix", "digits 256 50 x", "digits 256 49 x", "radix"),
            ("radix", "limb.toNat * 105", "limb.toNat * 106", "radix"),
            ("groups", "105 ^ 4", "105 ^ 3", "groups"),
            ("groups", "2 ^ 32", "2 ^ 31", "groups"),
            ("groups", "number [a,b,c,d]", "number [d,c,b,a]", "groups"),
            ("groups", "bs.take 2", "bs.take 4", "groups"),
            ("groups", "bs.drop 2", "bs.drop 1", "groups"),
            ("groups", "(group <<< 32) ||| carry", "group ||| carry", "groups"),
            ("groups", "carry % radix,carry / radix", "carry / radix,carry % radix", "groups"),
            ("groups", "pushWord (v / radix) rest", "pushWord 0 rest", "groups"),
            ("groups", "join group carry < 2 ^ 64", "True", "groups"),
            ("groups", "x < radix ^ n → gs.length ≤ n", "True", "groups"),
            ("groups", "(consume [] left).length ≤ 15", "True", "groups"),
            ("horner", "match groups.reverse with", "match groups with", "horner"),
            ("horner", "rest.flatMap block", "[]", "horner"),
            ("horner", "List.replicate (zeros bs) 0", "[]", "horner"),
            ("horner", "(base105 bs).length ≤ 60", "True", "horner"),
            ("horner", "decode (base105 bs) = bs", "decode (base105 bs) = []", "horner"),
            ("horner", "base105 bs = body bs", "True", "horner"),
            ("horner", "Authority.Projection.authority chain pk", "Authority.Projection.authority 0 pk", "horner"),
            ("address", "I105_BASE_U8: u8 = 105", "I105_BASE_U8: u8 = 104", "alphabet"),
            ("address", '"ｲ", "ﾛ"', '"ﾛ", "ｲ"', "alphabet"),
            ("address", "I105_DIGITS_BY_SYMBOL[index].1", "0", "alphabet"),
            ("address", '"snx"', '"sor"', "checksum"),
            ("address", "Variant::Bech32m", "Variant::Bech32", "checksum"),
            ("bech32", "0x2bc8_30a3", "1", "checksum"),
            ("bech32", "0x3b6a_57b2", "0x3b6a_57b3", "checksum"),
            ("bech32", "let top = self.0 >> 25", "let top = self.0 >> 24", "checksum"),
            ("bech32", "self.buffer << (5 - self.bits)", "self.buffer << 1", "checksum"),
            ("bech32", "5 * (CHECKSUM_LEN - 1 - index)", "5 * index", "checksum"),
            ("address", "CHAIN_DISCRIMINANT_TEST: u16 = 0x0171", "CHAIN_DISCRIMINANT_TEST: u16 = 0x0172",
             "sentinels"),
            ("address", "reversed[digits - 1 - index]", "reversed[index]", "sentinels"),
            ("commitment", "canonical.split_first() !=", "canonical.split_first() ==", "sentinels"),
            ("commitment", ".iter().chain(&checksum)", ".iter().chain(&[])", "conversion"),
            ("commitment", "(I105_BASE as u64).pow(4)", "(I105_BASE as u64).pow(3)", "conversion"),
            ("commitment", "MAX_ID_DIGITS / 4", "MAX_ID_DIGITS / 5", "conversion"),
            ("commitment", "bytes.as_rchunks::<4>()", "bytes.as_chunks::<4>()", "conversion"),
            ("commitment", "n << 8 | u32::from(byte)", "n << 7 | u32::from(byte)", "conversion"),
            ("commitment", "std::iter::once(first)", "std::iter::once(0)", "conversion"),
            ("commitment", "words.iter().copied()", "words.iter().rev().copied()", "conversion"),
            ("commitment", "map(u32::from_be_bytes)", "map(u32::from_le_bytes)", "conversion"),
            ("commitment", "u64::from(*group) << 32", "u64::from(*group) << 31", "conversion"),
            ("commitment", "value % RADIX", "value / RADIX", "conversion"),
            ("commitment", "carry = value / RADIX", "carry = value % RADIX", "conversion"),
            ("commitment", "while carry != 0", "if carry != 0", "conversion"),
            ("commitment", "carry /= RADIX", "carry /= 105", "conversion"),
            ("commitment", "let mut count = zeros", "let mut count = 0", "conversion"),
            ("commitment", "groups[..used].iter().rev()", "groups[..used].iter()", "conversion"),
            ("commitment", "block.iter_mut().rev()", "block.iter_mut()", "conversion"),
            ("commitment", "group % I105_BASE", "group % 104", "conversion"),
            ("commitment", "let skip = if i == 0", "let skip = if true", "conversion"),
            ("commitment", "count += 4 - skip", "count += 4", "conversion"),
            ("commitment", "carry = value >> 32", "carry = value >> 31", "conversion"),
            ("commitment", "for byte in limb.to_be_bytes()", "for byte in limb.to_le_bytes()", "conversion"),
            ("commitment", "checksum != i105_checksum_digits", "checksum == i105_checksum_digits", "conversion"),
            ("commitment", "AccountIdBytesError::i105_allocation_failure(capacity)",
             "AccountIdBytesError::DecodeResourceLimit", "conversion"),
            ("commitment", "strip_ascii_prefix(literal, sentinel).map(|payload| (discriminant, payload))",
             "None", "parser"),
            ("commitment", "Err(error @ AccountIdBytesError::AllocationFailed { .. })",
             "Err(error @ AccountIdBytesError::DecodeResourceLimit)", "parser"),
            ("commitment", "symbols.checked_mul(3)", "Some(symbols)", "address"),
            ("address", "Self::parse_precharged_i105(input, expected_discriminant)",
             "Self::parse_precharged_i105(input, None)", "address"),
            ("commitment", "curve == 0", "curve == 1", "parser"),
            ("commitment", "if found == expected", "if found != expected", "parser"),
            ("commitment", "numeric_sentinel(rest, index + 1)", "numeric_sentinel(rest, index)", "parser"),
            ("commitment", "decoded.replace((*discriminant, *id)).is_some()", "false", "parser"),
            ("address", "Ok(Self(*account.id_bytes()))", "Err(AccountAddressError::InvalidLength)", "address"),
            ("account", "from_i105_for_discriminant(input, address::chain_discriminant())",
             "from_i105_for_discriminant(input, 0)", "address"),
            ("cli", "default_value_t = OutputFormat::I105", "default_value_t = OutputFormat::Json", "cli"),
            ("cli", "chain_discriminant: network_prefix,", "chain_discriminant: 753,", "cli"),
            ("cli", "AccountId::new(public_key)", "AccountId::new(other_key)", "cli"),
            ("cli", "parsed.address.to_i105_for_discriminant(network_prefix)",
             "parsed.address.to_i105_for_discriminant(0)", "cli"),
            ("console", '"--network-prefix",\n        network_prefix,', '"--network-prefix",\n        "0",', "console"),
            ("console", "return lines[-1], None", "return lines[0], None", "console"),
            ("console", "authority_override != derived_authority", "authority_override == derived_authority", "console"),
            ("address", "cell.set(Some(discriminant))", "cell.set(None)", "native"),
            ("account", "AccountId::parse_encoded(value)", 'AccountId::parse_encoded("dev")', "native"),
            ("main", "config.account_chain_discriminant,", "0,", "native"),
            ("verifier", "authority: AccountId,", "authority: String,", "native"),
            ("verifier", "authority == account", "authority != account", "native"),
        ]:
            with self.subTest(file=key, change=before):
                source = self.src[key]
                self.assertTrue(before in source, f"{key} no longer contains {before}")
                with self.assertRaisesRegex(ValueError, f"review {section} against I105"):
                    proof.check({**self.src, key: source.replace(before, after)})
