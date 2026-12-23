// SPDX-License-Identifier: Apache-2.0
// Offline harness. check_fee_vectors.py inserts the reviewed executor methods.
use iroha_data_model::{
    ValidationFail,
    account::AccountId,
    asset::AssetDefinitionId,
    block::consensus::{RootFeeExemptions, RootFeePolicy},
    nexus::FeeRejectionCode,
    sorafs::{pin_registry::StorageClass, pricing::PricingScheduleRecord},
    transaction::{FeeChargeKind, FeeChargeLimit, FeePaymentIntent},
};
use iroha_primitives::{
    bigint::BigInt,
    numeric::{Numeric, Quantity},
};
use std::io::{self, BufRead};

// This comparison observes only the admission decision.
struct NexusFeeAdmissionError;
impl NexusFeeAdmissionError {
    fn sponsor(_: FeeRejectionCode, _: String) -> Self {
        Self
    }
}

// __EXECUTOR__

fn number(mantissa: &str, scale: &str) -> Quantity {
    let m = mantissa.parse::<BigInt>().unwrap();
    let d = scale.parse::<u32>().unwrap();
    let q = Quantity::from_canonical_numeric(Numeric::try_new(m, d).unwrap()).unwrap();
    assert_eq!(q.scale(), d);
    q
}

fn units(q: &Quantity) -> String {
    if q.is_zero() {
        return "0".to_owned();
    }
    format!("{}{}", q.mantissa(), "0".repeat((28 - q.scale()) as usize))
}

fn charge(units: &str) -> Quantity {
    if units == "0" {
        return Quantity::zero();
    }
    let places = units
        .bytes()
        .rev()
        .take(28)
        .take_while(|&c| c == b'0')
        .count();
    number(&units[..units.len() - places], &(28 - places).to_string())
}

fn asset(index: &str) -> AssetDefinitionId {
    let mut bytes = [0; 16];
    bytes[6] = 0x40;
    bytes[8] = 0x80;
    bytes[15] = index.parse::<u8>().unwrap();
    AssetDefinitionId::from_uuid_bytes(bytes).unwrap()
}

fn limits(fields: &[&str]) -> bool {
    assert_eq!((fields.len() - 4) % 3, 0);
    let caps = fields[4..]
        .chunks_exact(3)
        .map(|row| {
            let kind = match row[0] {
                "0" => FeeChargeKind::Nexus,
                "1" => FeeChargeKind::PipelineGas,
                _ => panic!("unexpected charge kind"),
            };
            FeeChargeLimit::new(kind, asset(row[1]), charge(row[2]))
        })
        .collect();
    // Deliberately exercise the lower-level first-match check even on
    // duplicate or reordered kinds. Signing has its own validity check.
    let intent = FeePaymentIntent::authority(caps, None);
    for (kind, id, amount) in [
        (FeeChargeKind::PipelineGas, fields[0], fields[1]),
        (FeeChargeKind::Nexus, fields[2], fields[3]),
    ] {
        let actual = FeeChargeBound {
            kind,
            asset_definition_id: asset(id),
            max_bound: charge(amount),
        };
        if !actual.max_bound.is_zero() && validate_signed_charge_limits(&intent, &[actual]).is_err()
        {
            return false;
        }
    }
    true
}

fn main() {
    // Public key from RFC 8032 section 7.1 test 1, only to fill the policy.
    let account = AccountId::new(
        "ed0120D75A980182B10AB7D54BFED3C964073A0EE172F3DAA62325AF021A68F707511A"
            .parse()
            .unwrap(),
    );
    for raw in io::stdin().lock().lines() {
        let line = raw.unwrap();
        let fields = line.split_ascii_whitespace().collect::<Vec<_>>();
        match fields.as_slice() {
            ["compare", a, da, b, db] => {
                println!(
                    "{}",
                    u8::from(fee_exceeds_signed_limit(&number(a, da), &number(b, db)))
                );
            }
            [
                "fees",
                a,
                da,
                b,
                db,
                c,
                dc,
                d,
                dd,
                bytes,
                count,
                direct,
                control,
                rate,
            ] => {
                let policy = RootFeePolicy {
                    fee_asset_id: asset("0"),
                    fee_sink_account_id: account.clone(),
                    sponsor_vault_custody_account_id: account.clone(),
                    successful_claim_fee_exempt_authorities: RootFeeExemptions::new(),
                    base_fee: number(a, da),
                    per_byte_fee: number(b, db),
                    per_instruction_fee: number(c, dc),
                    per_gas_unit_fee: number(d, dd),
                };
                let gas = direct
                    .parse::<u64>()
                    .unwrap()
                    .saturating_add(control.parse().unwrap());
                let fee = compute_nexus_fee_amount(
                    &policy,
                    bytes.parse().unwrap(),
                    count.parse().unwrap(),
                    gas,
                );
                let price = rate.parse::<u64>().unwrap();
                let pipeline = Quantity::from(u128::from(gas) * u128::from(price));
                println!(
                    "{} {}",
                    fee.as_ref()
                        .map(units)
                        .unwrap_or_else(|_| "none".to_owned()),
                    units(&pipeline)
                );
            }
            [
                "pin",
                enabled,
                m,
                scale,
                bytes,
                replicas,
                submitted,
                retention,
                window,
            ] => {
                let mut schedule = PricingScheduleRecord::launch_default();
                let class = StorageClass::Hot;
                let hot = schedule
                    .tiers
                    .iter_mut()
                    .find(|tier| tier.storage_class == class)
                    .unwrap();
                hot.storage_price_per_gib_month = number(m, scale);
                schedule.credit.settlement_window_secs = window.parse().unwrap();
                schedule.credit.settlement_grace_secs = 0;
                schedule.validate().unwrap();
                let price = match *enabled {
                    "1" => PricingScheduleRecord::public_pin_byte_fee,
                    "0" => PricingScheduleRecord::public_pin_fee,
                    _ => panic!("unexpected pin selection"),
                };
                let fee = price(
                    &schedule,
                    class,
                    bytes.parse().unwrap(),
                    replicas.parse().unwrap(),
                    submitted.parse().unwrap(),
                    retention.parse().unwrap(),
                );
                println!(
                    "{}",
                    fee.as_ref()
                        .map(units)
                        .unwrap_or_else(|_| "none".to_owned())
                );
            }
            ["limits", args @ ..] => println!("{}", u8::from(limits(args))),
            _ => panic!("unexpected fee vector"),
        }
    }
}
