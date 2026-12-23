# SPDX-License-Identifier: Apache-2.0
"""Native registration word boundaries and in-memory source drift controls."""
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_native_registration as registration


class NativeRegistration(unittest.TestCase):
    def test_word_boundaries(self):
        words = registration.words()
        self.assertEqual(words, sorted(set(words)))
        self.assertEqual((words[0], words[-1]), (0, 2**64 - 1))
        self.assertTrue(set(range(31)).issubset(words))
        for payload in (0, 1, 2, 3, 2**31, 2**32 - 1, 2**32, 2**62 - 1):
            for tag in range(4):
                self.assertIn(4 * payload + tag, words)

    def test_differential_control(self):
        # Once and Limited(1) have equal budgets but different encodings.
        words = [1, 2, 3, 7, 11, 29]
        rows = ["registration 1 1/0 1/1>2/0", "registration 2 2/1 2/0>refused",
                "registration 3 3/2 -", "registration 7 7/6 7/1>2/0",
                "registration 11 11/10 11/2>7/1", "registration 29 29/28 -"]
        registration.compare(words, rows, rows)
        for change in [rows[1:], rows[::-1], [r.replace("7/1", "1/1") for r in rows],
                       [r.replace("refused", "2/0") for r in rows],
                       [r.replace("29/28", "29/29") for r in rows]]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                registration.compare(words, rows, change)
        with self.assertRaises(ValueError):
            registration.compare(words, rows[::-1], rows[::-1])

    def test_source_changes(self):
        root = subprocess.check_output(
            ["zsh", "-c", 'source scripts/common.sh; print -r -- "$SORASWAP_IROHA_ROOT"'],
            cwd=ROOT, text=True)
        original = registration.sources(Path(root.strip()))
        registration.check(original)
        for key, before, after in [
            ("sale", "NumericSpec::fractional(28)", "NumericSpec::fractional(27)"),
            ("sale", "Mintable::Once", "Mintable::Infinitely"),
            ("sale", "amount: initial_supply,", "amount: claim_inventory,"),
            ("registration", "some n => n + 1", "some n => n"),
            ("registration", "w - 1 ≤ Iroha.maxScale", "w ≤ Iroha.maxScale"),
            ("registration", "some n → n ≤ 28", "some n → n ≤ 29"),
            ("registration", "((n + 1) <<< 2)", "(n <<< 2)"),
            ("registration", "n + 1 < 2 ^ 32", "n + 1 ≤ 2 ^ 32"),
            ("registration", "payload - 1", "payload"),
            ("registration", "tag = 0 ∧ payload = 0", "tag = 0"),
            ("model", "maxScale : Nat := 28", "maxScale : Nat := 29"),
            ("guards", ".once | .limited 0 => .ok .never", ".once | .limited 0 => .ok .once"),
            ("guards", ".limited n => some (n+1)", ".limited n => some n"),
            ("cache", "lastMint := some (d,m)", "lastMint := none"),
            ("cache", "consume (t.mintability d)", "consume .infinitely"),
            ("definition", "MINTABLE_TAG_ONCE: u64 = 1", "MINTABLE_TAG_ONCE: u64 = 2"),
            ("definition", "MINTABLE_TAG_MASK: u64 = 0b11", "MINTABLE_TAG_MASK: u64 = 0b01"),
            ("definition", "if payload == 0", "if payload == 1"),
            ("definition", "word >> 2", "word >> 3"),
            ("definition", "u32::from(tokens)) << 2", "u32::from(tokens)) << 1"),
            ("definition", "scale as u64 + 1", "scale as u64 + 2"),
            ("definition", "u32::try_from(word - 1)", "u32::try_from(word)"),
            ("definition", "numeric_spec_from_word(spec_word)", "numeric_spec_from_word(mintable_word)"),
            ("definition", "mintable_from_word(mintable_word)", "mintable_from_word(spec_word)"),
            ("definition", "Self::new(self.value() - 1)", "Self::new(self.value())"),
            ("definition", "NonZeroU32::new(value)", "NonZeroU32::new(1)"),
            ("definition", "*self = Self::Not;", "*self = Self::Once;"),
            ("definition", "self.mintable.consume_one()", "Ok(false)"),
            ("numeric", "MAX_DECIMAL_SCALE: u32 = 28", "MAX_DECIMAL_SCALE: u32 = 29"),
            ("numeric", "if scale > MAX_DECIMAL_SCALE", "if scale >= MAX_DECIMAL_SCALE"),
            ("numeric", "Self { scale: Some(0) }", "Self { scale: None }"),
            ("surface", 'Self::MintableOnce => "Mintable::Once"', 'Self::MintableOnce => "Mintable::Not"'),
            ("surface", '"mintable",\n                "owning_domain"',
             '"owning_domain",\n                "mintable"'),
            ("semantic", "constant(1..=u64::from(u32::MAX))", "constant(0..=u64::from(u32::MAX))"),
            ("semantic", "constant(0..=u64::from(ivm_registration::MAX_SCALE))", "constant(0..=29)"),
            ("semantic", "ivm_registration::mintable_word(Mintable::Once)", "0"),
            ("semantic", "nominal_argument_word(context, builtin, index,",
             "nominal_argument_word(context, builtin, 0,"),
            ("ir", "let mintable = lower_expr_as_u64(ctx, &args[3]", "let mintable = lower_expr_as_u64(ctx, &args[2]"),
            ("compiler", "isa::encode_addi(12, r_spec, 0)", "isa::encode_addi(12, r_mint, 0)"),
            ("compiler", "isa::encode_addi(13, r_mint, 0)", "isa::encode_addi(14, r_mint, 0)"),
            ("compiler", "push_syscall(&mut code, syscalls::SYSCALL_REGISTER_ASSET)", "push_syscall(&mut code, 0)"),
            ("compiler", "push_word(code, isa::encode_scall(number))", "push_word(code, isa::encode_scall(0))"),
            ("compiler", "code.extend_from_slice(&word.to_le_bytes())", "code.extend_from_slice(&word.to_be_bytes())"),
            ("isa", "encoding::wide as c10_encoding", "encoding::other as c10_encoding"),
            ("isa", "c10_isa::IMM14_MIN..=c10_isa::IMM14_MAX", "0..=0"),
            ("isa", "encode_ri(c10_isa::arithmetic::ADDI, rd, rs1, imm)",
             "encode_ri(c10_isa::arithmetic::ADDI, rs1, rd, imm)"),
            ("abi", "SYSCALL_REGISTER_ASSET: u32 = 0x20", "SYSCALL_REGISTER_ASSET: u32 = 0x21"),
            ("verifier", "path.get(12)?, path.get(13)?", "path.get(13)?, path.get(12)?"),
            ("verifier", "mintable_from_word(mintable).is_err()", "false"),
            ("verifier", "word(spec),", "word(mintable),"),
            ("host", "vm.public_register(12)?,", "vm.public_register(13)?,"),
            ("host", "vm.public_register(13)?,", "vm.public_register(12)?,"),
            ("host", "vm.public_register(14)?, PointerType::DomainId", "0, PointerType::DomainId"),
            ("host", "Register::asset_definition(definition)", "Register::asset_definition(other)"),
            ("host", "Some(owning_domain),", "None,"),
            ("host", ".with_mintable(registration.mintable)", ".mintable_once()"),
            ("asset", "def_mut.consume_mintability()", "Ok(true)"),
            ("asset", "last_mintable = Some((id.clone(), updated))", "last_mintable = None"),
            ("state", "self.mintable_cache.entry(id.clone()).or_insert(m)", "self.mintable_cache.remove(id)"),
        ]:
            with self.subTest(source=key, change=before):
                self.assertIn(before, original[key])
                changed = original[key].replace(before, after)
                with self.assertRaises(ValueError):
                    registration.check({**original, key: changed})
