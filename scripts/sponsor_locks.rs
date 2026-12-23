// SPDX-License-Identifier: Apache-2.0
// Synthetic storage for the original lock calculation inserted by check_sponsor_locks.py.
use iroha_data_model::{account::AccountId, asset::AssetDefinitionId, nexus::FeeSponsorProgramId};
use iroha_primitives::{
    bigint::BigInt,
    numeric::{Numeric, Quantity},
};
use std::io::{self, BufRead};

struct Row {
    decoded: bool,
    program_id: FeeSponsorProgramId,
    asset_definition_id: AssetDefinitionId,
    expires_at_height: u64,
    verified_allocation: Quantity,
    lease_id: usize,
    usage: [u64; 2],
}

mod state {
    use super::Row;

    pub(super) trait WorldReadOnly {
        fn rows(&self) -> &[Row];
    }
    impl WorldReadOnly for Vec<Row> {
        fn rows(&self) -> &[Row] {
            self
        }
    }
    pub(super) fn verified_fee_sponsor_vault_allocation_rows(
        world: &impl WorldReadOnly,
    ) -> impl Iterator<Item = (usize, &Row)> {
        world.rows().iter().enumerate()
    }
}

fn decode_verified_fee_sponsor_vault_allocation_state(row: &Row) -> Result<&Row, String> {
    row.decoded.then_some(row).ok_or_else(|| "bad row".into())
}

fn fee_sponsor_vault_allocation_usage(
    world: &impl state::WorldReadOnly,
    id: &usize,
    settled: bool,
) -> Result<Quantity, String> {
    match world.rows()[*id].usage[usize::from(settled)] {
        0 => Err("bad usage".into()),
        1 => Ok(Quantity::zero()),
        n => Ok(quantity(&(n - 2).to_string())),
    }
}

// __LOCKED__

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

fn asset(index: u8) -> AssetDefinitionId {
    let mut bytes = [0; 16];
    bytes[6] = 0x40;
    bytes[8] = 0x80;
    bytes[15] = index;
    AssetDefinitionId::from_uuid_bytes(bytes).unwrap()
}

fn main() {
    // RFC 8032 section 7.1 public fixture identity.
    let owner = AccountId::new(
        "ed0120D75A980182B10AB7D54BFED3C964073A0EE172F3DAA62325AF021A68F707511A"
            .parse()
            .unwrap(),
    );
    let program =
        |id: u8| FeeSponsorProgramId::new(owner.clone(), format!("fixture{id}").parse().unwrap());
    for raw in io::stdin().lock().lines() {
        let line = raw.unwrap();
        let fields: Vec<_> = line.split_ascii_whitespace().collect();
        assert_eq!(fields[0], "row");
        let height = fields[1].parse().unwrap();
        assert_eq!(fields.len(), 3 + 7 * fields[2].parse::<usize>().unwrap());
        let world: Vec<_> = fields[3..]
            .chunks_exact(7)
            .enumerate()
            .map(|(lease_id, f)| Row {
                decoded: f[0] == "1",
                program_id: program(f[1].parse().unwrap()),
                asset_definition_id: asset(f[2].parse().unwrap()),
                expires_at_height: f[3].parse().unwrap(),
                verified_allocation: quantity(f[4]),
                lease_id,
                usage: [f[5].parse().unwrap(), f[6].parse().unwrap()],
            })
            .collect();
        match locked_fee_sponsor_vault_capacity(&world, &program(2), &asset(1), height) {
            Err(_) => println!("error"),
            Ok(v) if v.is_zero() => println!("0"),
            Ok(v) => println!("{}{}", v.mantissa(), "0".repeat((28 - v.scale()) as usize)),
        }
    }
}
