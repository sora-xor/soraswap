// SPDX-License-Identifier: Apache-2.0
//! Canonical serialization only. These synthetic pointer bodies are not VM inputs.
use iroha::data_model::smart_contract::entrypoint::{
    EntrypointArgumentFieldV1 as Field, EntrypointArgumentSchemaV1 as Arguments,
    EntrypointReturnRecordV1 as Record, EntrypointValueAtomV1 as Atom, EntrypointValueKindV1 as K,
    EntrypointValueTypeNodeV1 as Node, EntrypointValueTypeV1 as Schema,
    MAX_ENTRYPOINT_RETURN_RECORD_BYTES as LIMIT, entrypoint_argument_schema_hash_v1,
    entrypoint_return_schema_hash_v1,
};
use std::io;

fn emit_arguments(label: &str, spec: &[(&str, K)]) {
    let schema = Arguments {
        fields: spec
            .iter()
            .map(|&(name, kind)| Field {
                name: name.to_owned(),
                ty: Schema {
                    nodes: vec![Node::Leaf(kind)],
                },
            })
            .collect(),
    };
    assert!(schema.validate());
    let width = schema.word_count().unwrap();
    let pointers = spec.iter().filter(|(_, kind)| kind.is_pointer()).count();
    let encoded = norito::encode_canonical(&schema).unwrap();
    let size = norito::canonical_frame_len(&schema).unwrap();
    assert_eq!(encoded.len(), size);
    let hash = entrypoint_argument_schema_hash_v1(&encoded);
    println!(
        "arguments {label} {width} {pointers} {size} {} {}",
        hex::encode(hash),
        hex::encode(encoded)
    );

    // Reconstruct quote_argument_record with the native length of each
    // field's value schema. Inline Booleans incur no pointer charge.
    let mut base = 32 + size;
    for field in &schema.fields {
        let len = norito::canonical_frame_len(&field.ty).unwrap();
        assert_eq!(norito::encode_canonical(&field.ty).unwrap().len(), len);
        base += 32 + len + 32 * field.ty.nodes.len();
    }
    for amount in [84usize, 85, 86, 127, 128, 148] {
        let mut bytes = 0;
        for &(key, kind) in spec {
            bytes += match (key, kind) {
                ("amount_in", K::Quantity) => amount,
                ("min_out", K::Quantity) => 85,
                ("input_is_base", K::Int) => 84,
                ("require_full_fill", K::Bool) => 0,
                _ => unreachable!(),
            };
        }
        println!("quote {label} {amount} {bytes} {}", base + bytes);
    }
}

fn main() {
    let shapes = [
        ("account", vec![K::AccountId]),
        ("quantity", vec![K::Quantity]),
        (
            "router",
            vec![
                K::AssetDefinitionId,
                K::AssetDefinitionId,
                K::Int,
                K::AccountId,
                K::Blob,
                K::Int,
            ],
        ),
        (
            "executor",
            vec![
                K::Blob,
                K::AssetDefinitionId,
                K::AssetDefinitionId,
                K::AccountId,
                K::AccountId,
                K::AccountId,
                K::AccountId,
                K::Int,
            ],
        ),
    ];
    println!("limit {LIMIT}");
    let mut cases = io::stdin().lines();
    for (label, kinds) in shapes {
        let n = kinds.len();
        let mut nodes = Vec::new();
        if n > 1 {
            nodes.push(Node::Tuple(n as u16));
        }
        nodes.extend(kinds.into_iter().map(Node::Leaf));
        let schema = Schema { nodes };
        assert!(schema.validate());
        assert_eq!(schema.word_count(), Some(n));
        let encoded = norito::encode_canonical(&schema).unwrap();
        let s = norito::canonical_frame_len(&schema).unwrap();
        assert_eq!(encoded.len(), s);
        let hash = entrypoint_return_schema_hash_v1(&encoded);
        println!(
            "schema {label} {n} {s} {} {}",
            hex::encode(hash),
            hex::encode(encoded)
        );

        let line = cases.next().unwrap().unwrap();
        for length in line.split_ascii_whitespace() {
            let len = length.parse::<usize>().unwrap();
            assert!((39..=LIMIT).contains(&len));
            let mut atoms = vec![Atom::Pointer(vec![7; len])];
            atoms.extend((1..n).map(|_| Atom::Pointer(vec![8; 89])));
            let record = Record {
                schema_hash: hash,
                atoms,
            };
            let frame = norito::encode_canonical(&record).unwrap();
            let size = norito::canonical_frame_len(&record).unwrap();
            assert_eq!(frame.len(), size);

            // Reconstruct the quote and publication charges from the native
            // sizes and visited nodes. This comparison does not run the VM.
            let mut read = 32 + 8 * n + 32 + s;
            let mut publish = 32;
            let mut lower = norito::core::Header::SIZE + hash.len();
            for _ in &schema.nodes {
                read += 32;
                publish += 32;
            }
            for atom in &record.atoms {
                let Atom::Pointer(bytes) = atom else {
                    unreachable!()
                };
                read += bytes.len();
                publish += bytes.len();
                lower += 1 + bytes.len();
            }
            let raw = if len < 128 {
                hex::encode(frame)
            } else {
                "-".to_string()
            };
            println!(
                "record {label} {len} {size} {lower} {read} {publish} {} {raw}",
                size <= LIMIT
            );
        }
    }
    assert!(cases.next().is_none());

    let trade = [("amount_in", K::Quantity), ("min_out", K::Quantity)];
    let query = [trade[0], ("input_is_base", K::Int), trade[1]];
    emit_arguments("trade", &trade);
    emit_arguments("quoteInput", &query);
    emit_arguments(
        "poolQuote",
        &[query[0], query[1], query[2], ("require_full_fill", K::Bool)],
    );
}
