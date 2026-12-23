# SPDX-License-Identifier: Apache-2.0
"""Source drift controls for the borrowed single-key commitment path."""
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_signer_commitment as proof


class SignerCommitment(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = subprocess.check_output(
            ["zsh", "-c", 'source scripts/common.sh; print -r -- "$SORASWAP_IROHA_ROOT"'],
            cwd=ROOT, text=True,
        )
        cls.src = proof.sources(Path(root.strip()))

    def test_reviewed_path(self):
        proof.check(self.src)
        self.assertEqual(proof.reviewed(self.src).keys(), proof.REVIEWED.keys())

    def test_reject_changed_sources(self):
        # Each edit is confined to an in-memory copy of one source file.
        for name, before, after in [
            ("identity", "36 * 1024", "1024"),
            ("identity", "payload.length % 2", "payload.length % 3"),
            ("identity", "c.toNat ≤ 102", "c.toNat ≤ 122"),
            ("identity", "d.wire.headers.account.utf8ByteSize = 102", "True"),
            ("identity", "d.input.prep.raw.scope.account", "d.exchange.selected"),
            ("lean", "wire.headers.account = AccountHeader.hex id", "True"),
            ("lean", "⟨1, key.val⟩", "⟨0, key.val⟩"),
            ("lean", "if n ≤ 255", "if n < 255"),
            ("lean", "account hash key == some id", "true"),
            ("crypto", "&self.public_key\n    }", "&self.other_public_key\n    }"),
            ("envelope", ".get(1..)", ".get(0..)"),
            ("envelope", "self.borrowed_algorithm()?", "Algorithm::Ed25519"),
            ("algorithm", "0 => Ok(Algorithm::Ed25519)", "0 => Ok(Algorithm::Secp256k1)"),
            ("curve", "ED25519: Self = Self(1)", "ED25519: Self = Self(2)"),
            ("curve", "Algorithm::Ed25519 => Self::ED25519", "Algorithm::Ed25519 => Self::SECP256K1"),
            ("account", "AccountIdBytes::single_key(algorithm, payload)",
             "AccountIdBytes::single_key(algorithm, &[0xA5; 32])"),
            ("account", "self.id.class()", "AccountClass::SingleKey"),
            ("client", 'include!("client/canonical_request_auth.rs");', ""),
            ("client", "MAX_ACCOUNT_LITERAL_BYTES_V1: usize = 36 * 1024",
             "MAX_ACCOUNT_LITERAL_BYTES_V1: usize = 101"),
            ("auth", ".to_canonical_hex()", ".canonical_i105()"),
            ("auth", "validate_canonical_request_account_literal(&value)?;", ""),
            ("auth", "payload.iter().all(|byte| *byte == 0)", "false"),
            ("auth", "base64::engine::general_purpose::STANDARD", "other"),
            ("auth", 'public_key\n        .try_to_bytes()', 'public_key.to_bytes()'),
            ("auth", "b'a'..=b'f'", "b'A'..=b'F'"),
            ("account", "Ok(self.id.to_canonical_hex())", "self.canonical_i105()"),
            ("commitment", 'b"0123456789abcdef"', 'b"0123456789ABCDEF"'),
            ("commitment", 'text.push_str("0x")', 'text.push_str("0X")'),
            ("commitment", "for byte in self.0 {", "for byte in self.0.into_iter().rev() {"),
            ("commitment", "usize::from(byte >> 4)", "usize::from(byte & 0x0f)"),
            ("commitment", "usize::from(byte & 0x0f)", "usize::from(byte >> 4)"),
            ("commitment", "ACCOUNT_ID_LEN: usize = 50", "ACCOUNT_ID_LEN: usize = 51"),
            ("commitment", "ACCOUNT_ID_DIGEST_LEN: usize = 48", "ACCOUNT_ID_DIGEST_LEN: usize = 32"),
            ("commitment", "ACCOUNT_ID_NORM_VERSION: u8 = 2", "ACCOUNT_ID_NORM_VERSION: u8 = 1"),
            ("commitment", "CONTROLLER_SINGLE_KEY_TAG: u8 = 0x00", "CONTROLLER_SINGLE_KEY_TAG: u8 = 0x01"),
            ("commitment", "iroha:acct:id:v1", "iroha:acct:id:v2"),
            ("commitment", "self.bits() << 3", "self.bits() << 2"),
            ("commitment", "len.to_be_bytes()", "len.to_le_bytes()"),
            ("commitment", "sink.put(key);", "sink.put(&[0x33; 32]);"),
            ("commitment", "write_single_key(&mut sink, algorithm, key)?;",
             "write_single_key(&mut sink, algorithm, &[0x33; 32])?;"),
            ("commitment", "bytes[1] = curve", "bytes[1] = 1"),
            ("commitment", "None, &[], ACCOUNT_ID_PERSONALIZATION", "None, &[], &[]"),
            ("commitment", "Mac::update(&mut self.0, bytes)", "Mac::update(&mut self.0, &[])"),
            ("commitment", "digest.copy_from_slice(&tag);", "digest.fill(0);"),
            ("signer", "class != AccountClass::SingleKey", "class == AccountClass::SingleKey"),
            ("signer", "if bound {", "if !bound {"),
            ("signer", "key: key_bytes,", "key: &[0xA5; 32],"),
            ("witness", "AccountIdBytes::single_key(*algorithm, key)",
             "AccountIdBytes::single_key(*algorithm, &[0x33; 32])"),
            ("witness", "committed == *account.id_bytes()", "committed != *account.id_bytes()"),
            ("verifier", "authority == account", "authority != account"),
            ("verifier", "authority.bind_signer_key(signer)?;", "authority.bind_signer_key(signer);"),
            ("verifier", "config.key_pair.public_key()", "other.key_pair.public_key()"),
            # Existing privacy checks cover the remaining verifier and handoff.
            ("verifier", "digest == call.signing_message_hex", "digest != call.signing_message_hex"),
            ("console", 'verified["network_id"] != signer.network_id',
             'verified["network_id"] == signer.network_id'),
        ]:
            with self.subTest(source=name, change=before):
                original = self.src[name]
                self.assertIn(before, original)
                with self.assertRaises(ValueError):
                    proof.check({**self.src, name: original.replace(before, after)})

    def test_missing_or_ambiguous_definition(self):
        original = self.src["commitment"]
        function = proof.functions(original, "write_single_key")
        for changed in (original.replace(function, ""), original + "\n" + function):
            with self.assertRaisesRegex(ValueError, "write_single_key"):
                proof.check({**self.src, "commitment": changed})
