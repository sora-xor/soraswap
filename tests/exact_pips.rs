// SPDX-License-Identifier: Apache-2.0
// All valid fee and bin-step numerators plus synthetic options payout boundaries.
use iroha_primitives::{
    bigint::BigInt,
    numeric::{
        ExactDivisionClass, Numeric, NumericError, NumericOperationError, Quantity, RoundingMode,
    },
};

fn power_of_two(bits: u32) -> BigInt {
    (0..bits).fold(BigInt::one(), |n, _| n.checked_add(&n).unwrap())
}

fn option_payouts() {
    // The old product of two separately representable rates cannot be stored.
    let rate = Numeric::new(power_of_two(499), 0)
        .try_decimal_div_exact(&Numeric::new(10_000u32, 0))
        .unwrap();
    assert_eq!(
        rate.try_decimal_mul(&Numeric::new(9_999u32, 4)),
        Err(NumericOperationError::MantissaOverflow)
    );

    let threshold = Quantity::from_canonical_numeric(Numeric::new(100_000_000u32, 0)).unwrap();
    let divisor = Numeric::new(100_000_000u32, 0);
    let below = BigInt::pow10(36)
        .unwrap()
        .checked_sub(&BigInt::one())
        .unwrap();
    let mut checked = 0;
    let mut overflow = 0;
    for (notional, multiplier) in [
        (Numeric::new(625u32, 0), power_of_two(499)),
        (Numeric::one(), BigInt::from(19_999u32)),
        (Numeric::new(below, 28), BigInt::from(12_345u32)),
        (Numeric::new(100_000_000u32, 0), BigInt::from(12_345u32)),
        (Numeric::new(power_of_two(500), 0), BigInt::from(10_000u32)),
    ] {
        let q = Quantity::from_canonical_numeric(notional).unwrap();
        for d in [0u32, 1, 9_999] {
            let (value, factor) = if q < threshold {
                let weighted = q.try_mul_decimal(&Numeric::new(d, 0)).unwrap();
                (weighted, Numeric::new(multiplier.clone(), 0))
            } else {
                let product = multiplier.checked_mul(&BigInt::from(d)).unwrap();
                (q.clone(), Numeric::new(product, 0))
            };
            // Compare to integer division in the wider BigInt domain. These
            // fixtures need fewer than 700 bits, including the output scale.
            let numerator = q
                .mantissa()
                .checked_mul(&multiplier)
                .unwrap()
                .checked_mul(&BigInt::from(d))
                .unwrap();
            let denominator = BigInt::pow10(q.scale() + 8).unwrap();
            for scale in 0..=28 {
                let actual =
                    value.try_mul_div_decimal_round(&factor, &divisor, scale, RoundingMode::Floor);
                let scaled = numerator
                    .checked_mul(&BigInt::pow10(scale).unwrap())
                    .unwrap();
                let expected = scaled.checked_div_rem(&denominator).unwrap().0;
                match Numeric::try_new(expected, scale) {
                    Ok(n) => {
                        let amount = actual.unwrap();
                        assert_eq!(amount.scale(), n.scale());
                        assert_eq!(amount.mantissa(), n.mantissa());
                    }
                    Err(NumericError::MantissaTooLarge) => {
                        assert_eq!(actual, Err(NumericOperationError::MantissaOverflow));
                        overflow += 1;
                    }
                    Err(error) => panic!("invalid reference result {error:?}"),
                }
                checked += 1;
            }
        }
    }
    // The 2^500 ticket with d = 9999 fails at every scale from 4 through 28.
    assert_eq!((checked, overflow), (435, 25));
    println!(
        "checked {checked} options floors at scales 0 to 28, including {overflow} final overflows"
    );
}

fn shout_bps(q: &Quantity, bps: &BigInt, scale: u32) -> Result<Quantity, NumericOperationError> {
    let rate = Numeric::new(bps.clone(), 0).try_decimal_div_exact(&Numeric::new(10_000u32, 0))?;
    q.try_mul_div_decimal_round(&rate, &Numeric::one(), scale, RoundingMode::Floor)
}

// Independently normalize an integer count of settlement ticks. All reference
// products fit the wider BigInt domain, even when a Numeric cannot store them.
fn check_ticks(
    actual: &Result<Quantity, NumericOperationError>,
    mut ticks: BigInt,
    mut scale: u32,
) {
    while scale > 0 {
        let (quotient, remainder) = ticks.checked_div_rem(&BigInt::from(10u32)).unwrap();
        if !remainder.is_zero() {
            break;
        }
        ticks = quotient;
        scale -= 1;
    }
    if ticks.bit_len() > 511 {
        assert_eq!(*actual, Err(NumericOperationError::MantissaOverflow));
    } else {
        let q = actual.as_ref().unwrap();
        assert_eq!(q.scale(), scale);
        assert_eq!(q.mantissa(), &ticks);
    }
}

fn shout_payouts() {
    let strike = BigInt::from(10_000u32);
    let denominator = BigInt::from(10_000u32);
    let mut cases = vec![];
    for (floor, mark) in [
        (0u32, 9_999u32),
        (0, 10_000),
        (0, 10_001),
        (13_981, 12_000),
        (12_000, 13_981),
        (25_436, 0),
        (0, 25_437),
        (25_438, 25_437),
    ] {
        cases.push((
            BigInt::from(11u32),
            15_437u32,
            BigInt::from(floor),
            BigInt::from(mark),
        ));
    }
    // At this mark the old desired amount first reaches 2^511 whole units.
    let boundary = power_of_two(510).checked_add(&strike).unwrap();
    for high in [
        boundary.checked_sub(&BigInt::one()).unwrap(),
        boundary.clone(),
        boundary.checked_add(&BigInt::one()).unwrap(),
        power_of_two(511).checked_sub(&BigInt::one()).unwrap(),
    ] {
        for (floor, mark) in [(high.clone(), BigInt::zero()), (BigInt::zero(), high)] {
            cases.push((BigInt::from(20_000u32), 10_000, floor, mark));
        }
    }
    // A partial close can still overflow on the writer remainder (1 bps)
    // or the payout (9,999 bps). Half the lock is exact at every scale.
    for mark in [10_001u32, 15_000, 19_999] {
        cases.push((
            power_of_two(510),
            10_000,
            BigInt::zero(),
            BigInt::from(mark),
        ));
    }

    let (mut checked, mut recovered, mut partial, mut residual) = (0, 0, 0, 0);
    for (units, multiplier, floor, mark) in cases {
        let q = Quantity::from_canonical_numeric(Numeric::new(units.clone(), 0)).unwrap();
        let multiplier = BigInt::from(multiplier);
        let intrinsic = (&floor).max(&mark).checked_sub(&strike).unwrap();
        let positive = floor
            .max(mark)
            .max(strike.clone())
            .checked_sub(&strike)
            .unwrap();
        for scale in 0..=28 {
            let ticks = units.checked_mul(&BigInt::pow10(scale).unwrap()).unwrap();
            let price = |bps: &BigInt| {
                ticks
                    .checked_mul(bps)
                    .unwrap()
                    .checked_div_rem(&denominator)
                    .unwrap()
                    .0
            };
            let funded = price(&multiplier);
            let desired = price(&positive);
            let paid = desired.clone().min(funded.clone());
            let lock = shout_bps(&q, &multiplier, scale);
            check_ticks(&lock, funded.clone(), scale);
            let lock = lock.unwrap();
            let old = if intrinsic <= BigInt::zero() {
                Ok(Quantity::zero())
            } else {
                shout_bps(&q, &intrinsic, scale)
            };
            let guarded = if intrinsic <= BigInt::zero() {
                Ok(Quantity::zero())
            } else if intrinsic >= multiplier {
                Ok(lock.clone())
            } else {
                shout_bps(&q, &intrinsic, scale)
            };
            check_ticks(&old, desired, scale);
            check_ticks(&guarded, paid.clone(), scale);
            if let Ok(previous) = old {
                assert_eq!(guarded, Ok(previous.min(lock.clone())));
            } else if guarded.is_ok() {
                assert_eq!(guarded, Ok(lock.clone()));
                recovered += 1;
            }
            if let Ok(value) = guarded {
                let remainder = lock.try_sub(&value);
                check_ticks(&remainder, funded.checked_sub(&paid).unwrap(), scale);
                residual += usize::from(remainder.is_err());
            } else {
                assert!(paid < funded);
                partial += 1;
            }
            checked += 1;
        }
    }
    assert_eq!((checked, recovered, partial, residual), (551, 174, 28, 28));
    println!(
        "checked {checked} shout payouts, {recovered} recovered, {partial} partial overflows, {residual} writer remainder overflows"
    );
}

fn main() {
    option_payouts();
    shout_payouts();
    let million = Numeric::new(1000000u32, 0);
    let mut scales = [0usize; 7];
    for n in 1..=1_100_000u32 {
        let mut q = n;
        let mut s = 6u32;
        while q % 10 == 0 && s > 0 {
            s -= 1;
            q /= 10;
        }
        let dividend = Numeric::new(n, 0);
        assert_eq!(
            dividend.classify_exact_division(&million).unwrap(),
            ExactDivisionClass::Representable {
                minimum_scale: s as u8
            }
        );
        let actual = dividend.try_decimal_div_exact(&million).unwrap();
        assert_eq!(actual.scale(), s);
        assert_eq!(actual.mantissa(), Numeric::new(q, 0).mantissa());
        scales[s as usize] += 1;
    }
    println!("checked 1100000 class and quotient pairs, scale 0 to 6: {scales:?}");
}
