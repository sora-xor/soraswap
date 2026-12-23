// SPDX-License-Identifier: Apache-2.0
// Synthetic, ordered identities for the store inserted by check_fee_queue_vectors.py.
use iroha_data_model::nexus::FeeRejectionCode;
use iroha_primitives::{
    bigint::BigInt,
    numeric::{Numeric, Quantity},
};
use std::{
    collections::BTreeMap,
    io::{self, BufRead},
};

type EntrypointHash = u8;
type AssetId = u8;
type AssetDefinitionId = u8;
type AccountId = u8;
type FeeSponsorProgramId = u8;
type Hash = u8;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct FeeSponsorBudgetCounterKey {
    program_id: FeeSponsorProgramId,
    asset_definition_id: AssetDefinitionId,
    window: FeeSponsorBudgetWindow,
}

#[allow(dead_code)]
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum FeeSponsorBudgetWindow {
    Block(u8),
    ProgramEpoch(u8),
    BeneficiaryEpoch(u8),
}

#[allow(dead_code)]
enum Error {
    IsInQueue,
    NexusFeeAdmissionConfigInvalid {
        code: FeeRejectionCode,
        reason: String,
    },
    NexusFeeAdmissionRejected {
        code: FeeRejectionCode,
        reason: String,
    },
}

// __STORE__

fn quantity(units: &str) -> Quantity {
    if units == "0" {
        return Quantity::zero();
    }
    let zeros = units
        .bytes()
        .rev()
        .take(28)
        .take_while(|b| *b == b'0')
        .count();
    let m = units[..units.len() - zeros].parse::<BigInt>().unwrap();
    Quantity::from_canonical_numeric(Numeric::try_new(m, (28 - zeros) as u32).unwrap()).unwrap()
}

fn request(fields: &mut std::str::SplitWhitespace<'_>) -> FeeAdmissionReservation {
    let mut quote = FeeAdmissionReservation {
        program_revision: Some(7),
        beneficiary: 1,
        asset_charges: BTreeMap::new(),
        asset_remaining: BTreeMap::new(),
        window_charges: BTreeMap::new(),
        window_remaining: BTreeMap::new(),
        relay_lease_charges: BTreeMap::new(),
        relay_lease_remaining: BTreeMap::new(),
    };
    let n = fields.next().unwrap().parse::<usize>().unwrap();
    for _ in 0..n {
        let family = fields.next().unwrap();
        let index = fields.next().unwrap().parse::<u8>().unwrap();
        let charge = quantity(fields.next().unwrap());
        let limit = quantity(fields.next().unwrap());
        let old = match family {
            "0" | "1" => {
                let key = if family == "0" {
                    FeeReservationAssetSource::Authority(index)
                } else {
                    FeeReservationAssetSource::SponsorProgram {
                        program_id: index,
                        asset_definition_id: 1,
                    }
                };
                quote.asset_remaining.insert(key.clone(), limit);
                quote.asset_charges.insert(key, charge)
            }
            "2" => {
                let key = FeeSponsorBudgetCounterKey {
                    program_id: 1,
                    asset_definition_id: 1,
                    window: FeeSponsorBudgetWindow::Block(index),
                };
                quote.window_remaining.insert(key.clone(), limit);
                quote.window_charges.insert(key, charge)
            }
            "3" => {
                quote.relay_lease_remaining.insert(index, limit);
                quote.relay_lease_charges.insert(index, charge)
            }
            _ => panic!("unknown family"),
        };
        assert!(old.is_none());
    }
    quote
}

fn unchanged(before: &FeeAdmissionReservationStore, after: &FeeAdmissionReservationStore) {
    assert_eq!(before.assets.0, after.assets.0);
    assert_eq!(before.windows.0, after.windows.0);
    assert_eq!(before.leases.0, after.leases.0);
    assert_eq!(
        before.live_by_entrypoint.len(),
        after.live_by_entrypoint.len()
    );
    for (key, old) in &before.live_by_entrypoint {
        let new = &after.live_by_entrypoint[key];
        assert_eq!(old.asset_charges, new.asset_charges);
        assert_eq!(old.window_charges, new.window_charges);
        assert_eq!(old.relay_lease_charges, new.relay_lease_charges);
    }
}

fn main() {
    let mut store = FeeAdmissionReservationStore::default();
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut fields = line.split_whitespace();
        let accepted = match fields.next().unwrap() {
            "reset" => {
                store = FeeAdmissionReservationStore::default();
                true
            }
            "drop" => {
                let id = fields.next().unwrap().parse().unwrap();
                store.release(&id);
                assert!(!store.live_by_entrypoint.contains_key(&id));
                true
            }
            "hold" => {
                let id = fields.next().unwrap().parse().unwrap();
                let before = store.clone();
                let accepted = store.reserve(id, request(&mut fields)).is_ok();
                if !accepted {
                    unchanged(&before, &store);
                } else {
                    assert_eq!(
                        before.live_by_entrypoint.len() + 1,
                        store.live_by_entrypoint.len()
                    );
                }
                accepted
            }
            _ => panic!("unknown command"),
        };
        assert!(fields.next().is_none());
        if store.live_by_entrypoint.is_empty() {
            assert!(
                store.assets.0.is_empty()
                    && store.windows.0.is_empty()
                    && store.leases.0.is_empty()
            );
        }
        println!("{}", if accepted { "ok" } else { "no" });
    }
}
