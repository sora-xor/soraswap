# SPDX-License-Identifier: Apache-2.0
"""Compare the authority draft projection with Iroha's fee validation methods."""
from pathlib import Path
import os
import re
import subprocess
import sys
import tempfile
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_manifest_signing as guard


# Small equality domains for identifiers and quantities. The draft has no
# sponsor. A sponsor-capacity check must never be reachable from this draft.
SUPPORT = """
use std::num::NonZeroU64;
type AssetDefinitionId = u8;
type FeeSponsorProgramId = u8;
type FeeQuoteCapacity = u8;
mod iroha_data_model { pub mod account { pub type AccountId = u8; } }
#[derive(PartialEq,Eq,Clone)]
struct Quantity(u64);
impl Quantity { fn is_zero(&self) -> bool { self.0 == 0 } }
enum FeePaymentIntentError {
    ZeroProgramRevision,
    ZeroChargeLimit { kind: FeeChargeKind, asset_definition_id: AssetDefinitionId },
    DuplicateChargeKind(FeeChargeKind),
    NonCanonicalChargeLimitOrder,
}
impl std::fmt::Display for FeePaymentIntentError {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.write_str("invalid") }
}
enum FeeDebitSource { Account(u8), SponsorProgram(u8) }
struct FeeQuoteObservation { next_block_height: u64 }
struct TransactionPayload(FeePaymentIntent);
impl TransactionPayload {
    fn fee_payment_intent(&self) -> &FeePaymentIntent { &self.0 }
    fn authority(&self) -> &u8 { &3 }
}
impl FeeQuoteResponse {
    fn validate_sponsor_capacities(&self) -> Result<(), String> {
        panic!("sponsored fee branch on an authority draft")
    }
}
"""

DRIVER = """
fn decision(ls: &[FeeChargeLimit], cs: &[FeeChargeLimit], mask: u8) -> char {
    let gas = NonZeroU64::new(u64::from(mask & 2 != 0));
    let intent = if mask & 1 == 0 { FeePaymentIntent::authority(ls.to_vec(), gas) }
        else { FeePaymentIntent::sponsor(9, 1, ls.to_vec(), gas) };
    let debit_source = if mask & 16 != 0 { FeeDebitSource::SponsorProgram(9) }
        else { FeeDebitSource::Account(if mask & 8 != 0 { 4 } else { 3 }) };
    let components = cs.iter().map(|c| FeeQuoteComponent {
        kind: c.kind, asset_definition_id: c.asset_definition_id, max_amount: c.max_amount.clone()
    }).collect();
    let q = FeeQuoteResponse {
        intent, components,
        observation: FeeQuoteObservation { next_block_height: u64::from(mask & 4 == 0) },
        decision: FeeQuoteDecision::Accepted {
            debit_source, program_revision: (mask & 32 != 0).then_some(1),
        },
        capacities: if mask & 64 != 0 { vec![1] } else { vec![] },
    };
    let draft = TransactionPayload(FeePaymentIntent::authority(vec![], None));
    if q.validate_for_draft(&draft).is_ok() { '1' } else { '0' }
}

fn main() {
    let mut components = Vec::new();
    for amount in 0..=2 {
        for asset in 0..=1 {
            for kind in [FeeChargeKind::Nexus, FeeChargeKind::PipelineGas] {
                components.push(FeeChargeLimit::new(kind, asset, Quantity(amount)));
            }
        }
    }
    let mut rows = vec![vec![]];
    for a in &components { rows.push(vec![a.clone()]); }
    for a in &components {
        for b in &components { rows.push(vec![a.clone(), b.clone()]); }
    }
    rows.push(components[4..7].to_vec());
    for limits in &rows {
        let mut line = String::new();
        for charges in &rows { line.push(decision(limits, charges, 0)); }
        for mask in 1..=127 { line.push(decision(limits, limits, mask)); }
        println!("{line}");
    }
}
"""


def validator(src):
    guard.check(src)
    signed, quote = src["signed"], src["quote"]

    def data(text, name):
        return re.sub(r"(?m)^ +#\[norito\(.*\)\]\n", "", guard.item(text, name))

    return "\n".join((
        SUPPORT,
        "#[derive(PartialEq,Eq,PartialOrd,Ord,Clone,Copy)]",
        data(signed, "    pub enum FeeChargeKind {"),
        "#[derive(Clone)]",
        data(signed, "    pub struct FeeChargeLimit {"),
        data(signed, "    pub struct AuthorityFeePayment {"),
        data(signed, "    pub struct SponsorFeePayment {"),
        data(signed, "    pub enum FeePaymentIntent {"),
        guard.item(signed, "impl FeeChargeLimit {"),
        guard.span(signed, "impl FeePaymentIntent {", "    fn validate_metadata(") + "}",
        data(quote, "pub struct FeeQuoteComponent {"),
        data(quote, "pub enum FeeQuoteDecision {"),
        data(quote, "pub struct FeeQuoteResponse {"),
        "impl FeeQuoteResponse {",
        guard.item(quote, "    pub fn validate_for_draft("),
        guard.item(quote, "    pub fn validate_for_authority("),
        "}",
        DRIVER,
    ))


class ManifestFees(unittest.TestCase):
    def test_authority_quotes(self):
        configured = os.environ.get("SORASWAP_IROHA_ROOT")
        iroha = Path(configured) if configured else next(
            (p / "iroha" for p in ROOT.parents if (p / "iroha/Cargo.toml").is_file()), None)
        if iroha is None:
            self.skipTest("fee validation requires an Iroha workspace")
        fixture = validator(guard.sources(iroha))
        with tempfile.TemporaryDirectory() as tmp:
            exe = Path(tmp) / "validate"
            subprocess.run(
                ["rustc", "--edition=2024", "-Adead_code", "-Aprivate_interfaces",
                 "--crate-name=manifest_fees", "-", "-o", exe],
                cwd=tmp, input=fixture, text=True, check=True, timeout=90,
            )
            rust = subprocess.check_output([exe], cwd=tmp, timeout=30).splitlines()
        build_lean_modules("SoraSwap.ManifestFees")
        lean = subprocess.check_output(
            ["lake", "env", "lean", "-DwarningAsError=true", "--run", "ManifestFeeVectors.lean"],
            cwd=ROOT / "formal", timeout=90,
        ).splitlines()
        # Only matching, unmodified rows can pass. There is one empty row,
        # eight positive singletons, and four choices for each ordered kind.
        self.assertEqual((len(rust), len(lean)), (158, 158))
        self.assertEqual(sum(row.count(b"1") for row in rust), 1 + 8 + 4 * 4)
        for i, (expected, actual) in enumerate(zip(rust, lean, strict=True)):
            with self.subTest(limits=i):
                self.assertRegex(expected, rb"^[01]{285}$")
                self.assertEqual(actual, expected)
                self.assertEqual(actual[:i] + actual[i + 1:], b"0" * 284)
