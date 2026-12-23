// SPDX-License-Identifier: Apache-2.0
// Synthetic, already-decoded string leaves from check_asset_numbers.py.
use iroha_primitives::{
    bigint::BigInt,
    numeric::{Numeric, Quantity},
    numeric_abi::{DecimalValueV1, IntValueV1, QuantityValueV1},
};
use std::io::{self, Read};

fn units(value: &Numeric) -> String {
    let mantissa = value.mantissa().to_string();
    if mantissa == "0" {
        return mantissa;
    }
    mantissa + &"0".repeat(28 - value.scale() as usize)
}

fn integer(raw: &str) -> Option<String> {
    let n = raw.parse::<BigInt>().ok()?;
    if n.to_string() != raw {
        return None;
    }
    IntValueV1::prepare_frame(&n).ok()?.encode_frame().ok()?;
    Some(n.to_string())
}

fn decimal(raw: &str) -> Option<String> {
    let n = raw.parse::<Numeric>().ok()?;
    if n.to_string() != raw {
        return None;
    }
    let d = DecimalValueV1::try_from_numeric(n).ok()?;
    DecimalValueV1::prepare_frame(d.as_numeric())
        .encode_frame()
        .ok()?;
    Some(units(d.as_numeric()))
}

fn quantity(raw: &str) -> Option<String> {
    let n = raw.parse::<Numeric>().ok()?;
    if n.to_string() != raw {
        return None;
    }
    let q = Quantity::try_from_numeric(n).ok()?;
    QuantityValueV1::prepare_frame(&q).encode_frame().ok()?;
    Some(units(q.as_numeric()))
}

fn main() {
    let mut data = String::new();
    io::stdin().read_to_string(&mut data).unwrap();
    for raw in data.split_terminator('\0') {
        let [i, d, q] =
            [integer(raw), decimal(raw), quantity(raw)].map(|v| v.unwrap_or("-".into()));
        println!("{i} {d} {q}");
    }
}
