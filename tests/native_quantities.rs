// SPDX-License-Identifier: Apache-2.0
// Synthetic canonical inputs from scripts/check_native_quantities.py.
use iroha_primitives::{
    bigint::BigInt,
    numeric::{Numeric, NumericOperationError, NumericSpec, Quantity},
};
use std::io::{self, BufRead};

fn result(value: Result<Quantity, NumericOperationError>) -> String {
    match value {
        Ok(q) => format!("{}:{}", q.mantissa(), q.scale()),
        Err(NumericOperationError::MantissaOverflow | NumericOperationError::QuantityUnderflow) => {
            "-".into()
        }
        Err(error) => panic!("unexpected arithmetic rejection {error:?}"),
    }
}

fn main() {
    assert!(NumericSpec::try_fractional(29).is_err());
    let mut inputs = Vec::new();
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let (m, s) = line.split_once(' ').unwrap();
        let n = Numeric::new(m.parse::<BigInt>().unwrap(), s.parse().unwrap());
        let q = Quantity::from_canonical_numeric(n).unwrap();
        NumericSpec::unconstrained().check(q.as_numeric()).unwrap();
        let mut mask = 0u32;
        for scale in 0..=28 {
            let spec = NumericSpec::try_fractional(scale).unwrap();
            if spec.check(q.as_numeric()).is_ok() {
                mask |= 1 << scale;
            }
        }
        println!("{}:{} {mask}", q.mantissa(), q.scale());
        inputs.push(q);
    }
    for x in &inputs {
        for y in &inputs {
            println!(
                "{} {} {}",
                u8::from(x < y),
                result(x.checked_add(y)),
                result(x.checked_sub(y))
            );
        }
    }
}
