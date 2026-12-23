// SPDX-License-Identifier: Apache-2.0
//! Public bare V1 balances and asset-definition vectors for the keyed State reader.
//! All inputs are synthetic. Run from SoraSwap with a coherent local Iroha build.
//!
//! ```bash
//! set -eu
//! deps=../iroha/target/debug/deps
//! mkdir -p tmp
//! work=$(mktemp -d "$PWD/tmp/keyed-assets.XXXXXXXX")
//! flags=()
//! for crate in hex iroha_crypto iroha_data_model iroha_primitives norito; do
//!   libs=("$deps"/lib"$crate"-*.rlib)
//!   test "${#libs[@]}" = 1 && test -f "${libs[0]}" || exit 1
//!   flags+=(--extern "$crate=${libs[0]}")
//! done
//! compiler=$(cd ../iroha && rustup which rustc)
//! "$compiler" --edition 2024 -D warnings -L "dependency=$deps" "${flags[@]}" scripts/keyed_asset_vectors.rs -o "$work/generate"
//! "$work/generate"
//! ```

use iroha_crypto::{Algorithm, PublicKey};
use iroha_data_model::{
    Registrable,
    account::AccountId,
    asset::{AssetBalancePolicy, AssetDefinition, AssetDefinitionId, AssetValue, Mintable},
};
use iroha_primitives::{
    bigint::BigInt,
    numeric::{Numeric, Quantity},
};
use norito::{
    codec::{Encode, decode_bare_with_layout, encode_adaptive_into},
    core::WireLayout,
};

// Match iroha_core::state::authority_registry::complete::original_stream::bare.
fn bare<T: Encode>(value: &T) -> Vec<u8> {
    let mut bytes = Vec::new();
    let written = encode_adaptive_into(value, &mut bytes).expect("encode bare V1 value");
    assert_eq!(written, bytes.len());
    bytes
}

fn balance(label: &str, quantity: Quantity) {
    let owned = AssetValue::new(quantity.clone());
    let bytes = bare(&owned);
    // Owned contributes no field prefix. Also exercise the generic Numeric
    // codec even when the Quantity serializer can use its u64 fast path.
    assert_eq!(bytes, bare(&quantity));
    assert_eq!(bytes, bare(quantity.as_numeric()));
    let decoded: AssetValue = decode_bare_with_layout(&bytes, WireLayout::Compact).unwrap();
    assert_eq!(decoded.into_inner(), quantity);
    println!("balance.{label}={}", hex::encode(bytes));
}

fn definitions() {
    // The public Ed25519 base point stands in for the owner. No signer exists
    // in this fixture and no account or credential is loaded.
    let mut point = [0x66; 32];
    point[0] = 0x58;
    let owner = AccountId::new(PublicKey::from_bytes(Algorithm::Ed25519, &point).unwrap());
    let mut uuid = [0x22; 16];
    uuid[6] = 0x42;
    uuid[8] = 0x82;
    let id = AssetDefinitionId::from_uuid_bytes(uuid).unwrap();
    println!("definition.id={}", hex::encode(bare(&id)));

    for (i, policy) in [Mintable::Infinitely, Mintable::Once, Mintable::Not]
        .into_iter()
        .enumerate()
    {
        assert_eq!(bare(&policy), (i as u32).to_le_bytes());
    }
    for (label, policy, supply) in [
        ("empty", AssetBalancePolicy::Global, "0"),
        ("global", AssetBalancePolicy::Global, "1.25"),
        (
            "restricted",
            AssetBalancePolicy::DataspaceRestricted,
            "1.25",
        ),
    ] {
        let mut definition =
            AssetDefinition::numeric(id.clone(), "vector", policy, None).build(&owner);
        assert_eq!(definition.total_quantity(), &Quantity::zero());
        let amount: Quantity = supply.parse().unwrap();
        definition.total_quantity = amount.clone();
        let bytes = bare(&definition);
        let decoded: AssetDefinition =
            decode_bare_with_layout(&bytes, WireLayout::Compact).unwrap();
        // AssetDefinition equality compares IDs. Check the fields independently.
        assert_eq!(decoded.balance_scope_policy(), policy);
        assert_eq!(decoded.total_quantity(), &amount);
        assert_eq!(bare(&decoded), bytes);
        // Each field of these small synthetic definitions fits a one-byte
        // compact length. Verify the physical positions used in the examples.
        let mut rest = bytes.as_slice();
        for field in 1..=13 {
            let (&len, body) = rest.split_first().expect("missing field length");
            assert!(len < 128);
            let (value, tail) = body.split_at(usize::from(len));
            match field {
                1 => assert_eq!(value, bare(&id)),
                6 => assert_eq!(value, bare(&Mintable::Infinitely)),
                9 => assert_eq!(value, bare(&policy)),
                12 => assert_eq!(value, bare(&amount)),
                _ => (),
            }
            rest = tail;
        }
        assert!(rest.is_empty());
        println!("policy.{label}={}", hex::encode(bare(&policy)));
        println!("definition.{label}={}", hex::encode(bytes));
    }
}

fn main() {
    for (label, source) in [
        ("zero", "0"),
        ("one", "1"),
        ("seven", "7"),
        ("five", "5"),
        ("low", "127"),
        ("high", "128"),
        ("fraction", "1.25"),
        ("padded", "1.2500"),
        ("cent", "0.01"),
        ("atom", "0.0000000000000000000000000001"),
        ("sign", "9223372036854775808"),
        ("wide", "18446744073709551616"),
    ] {
        balance(label, source.parse().expect("valid decimal quantity"));
    }
    let mut max = [0xff; 64];
    max[63] = 0x7f;
    let widest = Numeric::new(BigInt::from_twos_bytes(&max).unwrap(), 0);
    balance("max", Quantity::from_canonical_numeric(widest).unwrap());
    // A negative Numeric must not decode as a balance. An encoded zero can
    // be a present row, whereas an empty byte slice cannot represent one.
    assert!(
        decode_bare_with_layout::<AssetValue>(&bare(&Numeric::new(-1_i32, 0)), WireLayout::Compact)
            .is_err()
    );
    assert!(decode_bare_with_layout::<AssetValue>(&[], WireLayout::Compact).is_err());
    let one = bare(&AssetValue::new(Quantity::from(1_u32)));
    for invalid in [
        [one.as_slice(), &[0]].concat(),          // trailing byte
        vec![4, 0, 0, 0, 0, 4, 1, 0, 0, 0],       // zero with scale
        vec![5, 1, 0, 0, 0, 10, 4, 1, 0, 0, 0],   // untrimmed 1.0
        vec![5, 1, 0, 0, 0, 1, 4, 29, 0, 0, 0],   // excessive scale
        vec![6, 2, 0, 0, 0, 1, 0, 4, 0, 0, 0, 0], // redundant sign
    ] {
        assert!(decode_bare_with_layout::<AssetValue>(&invalid, WireLayout::Compact).is_err());
    }
    definitions();
}
