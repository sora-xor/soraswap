# SPDX-License-Identifier: Apache-2.0
"""Check source substitutions in verify-call's independent Ed25519 key read."""
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_signer_commitment as proof


class SignerPair(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = subprocess.check_output(
            ["zsh", "-c", 'source scripts/common.sh; print -r -- "$SORASWAP_IROHA_ROOT"'],
            cwd=ROOT, text=True,
        )
        cls.src = proof.sources(Path(root.strip()))
        proof.check(cls.src)

    def rejected(self, group, edits):
        # Change one source in memory. Requiring the named digest avoids
        # accepting a failure caused by an unrelated part of the checker.
        for name, old, new in edits:
            with self.subTest(source=name, change=old):
                self.assertIn(old, self.src[name])
                changed = self.src[name].replace(old, new)
                with self.assertRaisesRegex(ValueError, f"review {group} against"):
                    proof.check({**self.src, name: changed})

    def test_selected_native_configuration(self):
        self.rejected("dispatch", [
            ("deploy", '"verify-call" => Command::VerifyCall', '"verify-call" => Command::Inspect'),
            ("deploy", 'config: config.into()', 'config: other.into()'),
            ("deploy", "iroha_fs::read_private(&args.config", "iroha_fs::read_regular(&args.config"),
            ("deploy", "(&args.config, &config_bytes)", "(&args.config, &other_bytes)"),
            ("deploy", "call_intent::verify(&config,", "call_intent::verify(&other,"),
            ("deploy", "std::process::exit(1)", "std::process::exit(0)"),
        ])
        self.rejected("loader", [
            ("config", "&user::NativeConfigFiles", "&OtherFiles"),
            ("config", "TomlSource::new(path.as_ref().to_path_buf(), table)",
             "TomlSource::new(other_path, table)"),
            ("config", ".with_env(|_: &str| None::<std::borrow::Cow<'static, str>>)", ""),
            ("config", ".parse_with_musubi_file_source(files)", ".parse_with_musubi_file_source(other)"),
            ("user", "pub public_key: WithOrigin<PublicKey>", "pub other: WithOrigin<PublicKey>"),
            ("user", "self.parse_with_musubi_sections(files)", "self.parse_with_musubi_sections(other)"),
        ])

    def test_exclusive_source_and_file_admission(self):
        self.rejected("key_source", [
            ("user", "(Some(_), Some(_)) => {",
             "(Some(inline), Some(_)) => {\n            return Some(inline.into_tuple());"),
            ("user", "(None, None) => {", "(None, None) => {\n            return default_key();"),
            ("user", "return Some(inline.into_tuple())", "return None"),
            ("user", "(None, Some(file)) => file", "(None, Some(file)) => other"),
            ("user", "file.resolve_relative_path()", "other_path()"),
            ("user", "access: ConfigFileAccess::Private", "access: ConfigFileAccess::Public"),
            ("user", "iroha_fs::read_private(path, request.maximum)", "read_other(path)"),
            ("crypto", "MAX_PRIVATE_KEY_FILE_BYTES: usize = 10 * 1024",
             "MAX_PRIVATE_KEY_FILE_BYTES: usize = 1024"),
            ("user", "maximum: iroha_crypto::MAX_PRIVATE_KEY_FILE_BYTES", "maximum: usize::MAX"),
            ("private_reader", "read_external(path.as_ref(), maximum, true)",
             "read_external(path.as_ref(), maximum, false)"),
            ("private_reader", "platform::read_external(parent, name, maximum, private)",
             "platform::read_external(parent, name, usize::MAX, private)"),
            ("file_source", "bytes.len() > request.maximum", "false"),
            ("user", "super::private_key_file::parse(&bytes)", "parse_other(&bytes)"),
            ("key_file", "std::str::from_utf8(encoded)", "decode_lossy(encoded)"),
            ("key_file", r"text.strip_suffix('\n').unwrap_or(text)", "text.trim_end()"),
            ("key_file", "text.is_empty()", "false"),
            ("key_file", r"text.contains(['\r', '\n'])", "false"),
            ("key_file", ".parse::<PrivateKey>()", ".trim().parse::<PrivateKey>()"),
            ("key_file", "ExposedPrivateKey(key.clone()).to_string() != text", "false"),
        ])

    def test_multihash_inputs(self):
        self.rejected("multicodec", [
            ("algorithm", 'ED_25519: &str = "ed25519"', 'ED_25519: &str = "other"'),
            ("multihash", "ED_25519: DigestFunction = 0x1300", "ED_25519: DigestFunction = 0x1301"),
            ("multihash", "ED_25519: DigestFunction = 0xed", "ED_25519: DigestFunction = 0xee"),
            ("multihash", "ED_25519 => Algorithm::Ed25519", "ED_25519 => Algorithm::Secp256k1"),
            ("multihash", "Algorithm::Ed25519 => ED_25519", "Algorithm::Ed25519 => SECP_256_K1"),
        ])
        self.rejected("multihash_input", [
            ("crypto", "multihash::with_private_key_str(key,", "multihash::with_public_key_str(key,"),
            ("crypto", "multihash::with_public_key_str(key,", "multihash::with_private_key_str(key,"),
            ("multihash", "digest_function_private::decode,", "digest_function_public::decode,"),
            ("multihash", "prefix != algorithm", "false"),
            ("multihash", "encoded.len() / 2 != bytes.len()", "false"),
            ("multihash", "header.iter().any(u8::is_ascii_uppercase)", "false"),
            ("multihash", "lower | digit.is_ascii_lowercase()", "lower"),
            ("multihash", "valid & digit.is_ascii_hexdigit()", "valid"),
            ("multihash", "(nibble(hi) << 4) | nibble(lo)", "(nibble(lo) << 4) | nibble(hi)"),
            ("multihash", "payload.len() as u64 != digest_size", "false"),
            ("varint", "idx.checked_mul(7)", "idx.checked_mul(8)"),
            ("varint", "payload.len() > 1 &&", "false &&"),
        ])

    def test_native_seed_input(self):
        self.rejected("seed_input", [
            ("crypto", "ed25519::Ed25519Sha512::parse_private_key(payload)", "parse_other(payload)"),
            ("ed25519", "seed.iter().all(|&byte| byte == 0)", "false"),
            ("ed25519", "validate_ed25519_seed_not_all_zero(&seed)?;", ""),
            ("ed25519", "seed.as_mut().copy_from_slice(payload)", "seed.fill(0)"),
            ("ed25519", "public.copy_from_slice(&payload[32..])",
             "public.copy_from_slice(&payload[..32])"),
            ("ed25519", "signing_key.verifying_key().to_bytes() != public", "false"),
        ])

    def test_canonical_ed25519_text(self):
        self.rejected("seed_text", [
            ("crypto", "f.write_str(&self.normalize())", "f.write_str(&self.to_prefixed_string())"),
            ("crypto", "self.encode_text(false)", "self.encode_text(true)"),
            ("crypto", "zeroizing_secret_bytes_to_vec(key.to_bytes())", "other_bytes()"),
            ("crypto", "Ok((self.algorithm(), self.try_payload()?))", "Ok((self.algorithm(), other()))"),
            ("multihash", "digest_function_private::encode(algorithm)",
             "digest_function_public::encode(algorithm)"),
            ("multihash", "push_lower_varint_hex(len as u64,", "push_lower_varint_hex(0,"),
            ("multihash", 'b"0123456789abcdef"', 'b"0123456789ABCDEF"'),
            ("multihash", "7 * u8::from(nibble > 9)", "39 * u8::from(nibble > 9)"),
            ("multihash", "[digit(byte >> 4), digit(byte & 15)]", "[digit(byte & 15), digit(byte >> 4)]"),
        ])
        self.rejected("public_text", [
            ("crypto", "PublicKeyText::new(algorithm, payload)", "PublicKeyText::new(algorithm, other)"),
            ("public_text", "public_key_digest_function(self.algorithm)",
             "public_key_digest_function(other)"),
            ("public_text", "fmt_lower_varint_hex(self.payload.len() as u64,", "fmt_lower_varint_hex(0,"),
            ("public_text", "fmt_upper_hex(self.payload, f)", "fmt_upper_hex(other, f)"),
            ("crypto", 'write!(output, "{byte:02x}")', 'write!(output, "{byte:02X}")'),
        ])

    def test_account_and_pair(self):
        self.rejected("account_pair", [
            ("user", "resolve_account_private_key(private_key, private_key_file,",
             "resolve_account_private_key(private_key, None,"),
            ("user", "KeyPair::new(public_key.clone(), private_key)", "KeyPair::new(other, private_key)"),
            ("user", "KeyPair::new(public_key.clone(), private_key)",
             "KeyPair::new(public_key.clone(), other)"),
            ("user", "AccountId::of(public_key)", "AccountId::of(other)"),
            ("account", "Self::new(signatory)", "Self::new(other)"),
            ("user", '"[REDACTED]", private_key_origin', '"other", private_key_origin'),
            ("user", ".ok_or_emit(&mut emitter)", ".ok()"),
            ("user", "emitter.into_result()?;", ""),
            ("user", "account: account_id,", "account: other,"),
            ("user", "key_pair: key_pair.unwrap()", "key_pair: other"),
        ])

    def test_ed25519_comparison(self):
        self.rejected("pair_check", [
            ("crypto", "PrivateKeyInner::Ed25519(_) => Algorithm::Ed25519",
             "PrivateKeyInner::Ed25519(_) => Algorithm::Secp256k1"),
            ("envelope", "self.borrowed_parts()", "other.borrowed_parts()"),
            ("crypto", "Ed25519ParsedPublicKey::parse_cached(payload)", "parse_other(payload)"),
            ("crypto", "if algorithm != public_algorithm", "if false"),
            ("crypto", "if PublicKey::from(private_key.clone()) != public_key", "if false"),
            ("crypto", 'return Err(Error::KeyGen(String::from("Key pair mismatch")));',
             "return Ok(other);"),
        ])
        self.rejected("ed25519", [
            ("ed25519", "pub type PrivateKey = ed25519_dalek::SigningKey", "pub type PrivateKey = Other"),
            ("crypto", "Self::from_private_key(&private_key)", "Self::from_private_key(&other)"),
            ("crypto", "secret.verifying_key().as_bytes()", "other.verifying_key().as_bytes()"),
            ("crypto", "Clone, PartialEq, Eq, TypeId", "Clone, TypeId"),
            ("crypto", "bytes.push(Self::algorithm_tag(algorithm))", "bytes.push(1)"),
            ("crypto", "bytes.extend_from_slice(part)", "bytes.extend_from_slice(other)"),
        ])
