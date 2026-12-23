// SPDX-License-Identifier: Apache-2.0
//! Compare synthetic unsigned calls from compare_carrier_ids.py with
//! Iroha's codec and transaction builder. No key material is required.
//! Build instructions are in formal/CODE_C10.md.
use iroha_data_model::transaction::{TransactionBuilder, TransactionDomain, TransactionPayload};
use iroha_model_base::domain::DomainId;
use norito::codec::DecodeAll;
use std::{
    io::{self, BufRead},
    time::Duration,
};

fn bytes(s: &str) -> Vec<u8> {
    assert!(s.len().is_multiple_of(2));
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn main() {
    let boundary = format!("{}.{}", "a".repeat(63), "b".repeat(63));
    for literal in ["soraswap.universal", boundary.as_str()] {
        let parsed = DomainId::parse_fully_qualified(literal).unwrap();
        assert_eq!(parsed.to_string(), literal);
    }
    let mut count = 0;
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut fields = line.split_ascii_whitespace();
        let name = fields.next().unwrap();
        let raw = bytes(fields.next().unwrap());
        let prehash = bytes(fields.next().unwrap());
        let id = bytes(fields.next().unwrap());
        assert!(fields.next().is_none());
        let p = TransactionPayload::decode_all(&mut raw.as_slice()).expect(name);
        let TransactionDomain::Network(net) = p.domain else {
            panic!("{name}")
        };
        assert!(p.nonce.is_none() && p.attachments.is_none());
        let mut builder = TransactionBuilder::new(net, p.authority, p.fee_payment)
            .with_executable(p.instructions)
            .with_metadata(p.metadata);
        builder.set_creation_time(Duration::from_millis(p.creation_time_ms));
        builder.set_ttl(Duration::from_millis(p.time_to_live_ms.unwrap().get()));
        assert!(raw == builder.encode_payload(), "{name}: payload");
        assert!(prehash == builder.payload_hash_bytes(), "{name}: signing");
        assert!(
            id.as_slice() == builder.hash_as_entrypoint().as_ref(),
            "{name}: entrypoint"
        );
        println!("matched {name}");
        count += 1;
    }
    println!("Matched {count} unsigned transactions");
}
