// SPDX-License-Identifier: Apache-2.0
//! Compiled only by check_native_intent_frames.py with public synthetic fixtures.
//! Exercise the verifier's actual parser and comparison without constructing a Config.
include!("call_intent.rs");

#[test]
fn compare_native_frames() {
    use iroha::{
        crypto::{Algorithm, Hash, HashOf},
        data_model::{
            account::address::ChainDiscriminantGuard,
            prelude::Json,
            smart_contract::contract_code_hash,
            transaction::executable::{ContractArgumentRecord, ContractInvocation},
        },
    };
    use iroha_model_base::{metadata::Metadata, name::Name};
    use norito::codec::encode_adaptive;

    let _guard = ChainDiscriminantGuard::enter(369);
    // RFC 8032 test 1 public key. The synthetic network matches CallPayloadVectors.
    let public =
        hex::decode("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a").unwrap();
    let key = PublicKey::from_bytes(Algorithm::Ed25519, &public).unwrap();
    let authority = AccountId::new(key.clone());
    let genesis = Hash::from_marked_bytes(std::array::from_fn(|i| i as u8)).unwrap();
    let network = NetworkId::from_genesis_hash(HashOf::from_untyped_unchecked(genesis));
    assert_eq!(
        ContractAddress::derive(
            &network,
            &authority,
            0x090a0b0c0d0e0f10,
            iroha_model_base::topology::DataSpaceId::new(0x0102030405060708),
        )
        .unwrap()
        .to_string(),
        "irohac1qyqsyqcyq5rqwzqpjv35jlxnsf7nj8x27jks099mxrtck4qy6ww82"
    );

    let mut fixtures = Vec::new();
    let mut compiled = Vec::new();
    let mut mutations = 0;
    for line in include_str!("cases.txt").lines() {
        let fields: Vec<_> = line.split(' ').collect();
        let [mode, root, record, fee, metadata, raw, message, txid, frame] = fields[..] else {
            panic!("invalid native intent fixture")
        };
        let input = hex::decode(frame).unwrap();
        let (json, mut prepared) = read_intent(input.as_slice()).unwrap();
        let call: Call = norito::json::from_slice(&json).unwrap();
        verify_authority(&call.authority, &authority, &key).unwrap();
        call.fee_payment.validate().unwrap();
        let (contract, method) = root.rsplit_once('.').unwrap();
        assert_eq!(call.entrypoint, method, "{root}");
        let image = match mode {
            "fixture" => format!("synthetic:{contract}").into_bytes(),
            "compiled" => {
                let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("{contract}.image"));
                SelectedRegularFile::capture(&path)
                    .unwrap()
                    .read(MAX_DEPLOYMENT_ARTIFACT_BYTES)
                    .unwrap()
            }
            _ => panic!("unrecognized lane"),
        };
        let code = contract_code_hash(&image);
        assert_eq!(hex::encode(code.as_ref()), call.code_hash_hex, "{root}");

        // Compare the independently encoded record and metadata to the admitted image.
        let mut meta = Metadata::default();
        for (key, value) in [
            ("contract_address", call.contract_address.to_string()),
            ("contract_code_hash", code.to_string()),
            ("contract_entrypoint", call.entrypoint.clone()),
        ] {
            meta.insert(key.parse::<Name>().unwrap(), Json::new(value));
        }
        let arguments = match (&call.payload, record) {
            (None, "-") => None,
            (Some(value), text) if text != "-" => {
                meta.insert(
                    "contract_payload".parse::<Name>().unwrap(),
                    Json::from_norito_value_ref(value).unwrap(),
                );
                Some(ContractArgumentRecord::try_new(hex::decode(text).unwrap()).unwrap())
            }
            _ => panic!("payload presence mismatch for {root}"),
        };
        let canonical = call
            .payload
            .as_ref()
            .map(norito::json::to_json)
            .transpose()
            .unwrap()
            .unwrap_or_default();
        assert_eq!(
            blake3::hash(canonical.as_bytes()).to_hex().as_str(),
            call.payload_digest_hex,
            "{root}"
        );
        let invocation = ContractInvocation {
            contract_address: call.contract_address,
            expected_code_hash: code,
            entrypoint: call.entrypoint,
            arguments,
        };
        let (invocation, meta) = if mode == "compiled" {
            let (intent, payload) = trusted_contract_intent(
                &image,
                invocation.contract_address.clone(),
                method,
                call.payload
                    .clone()
                    .unwrap_or_else(|| Value::Object(Map::new())),
                false,
            )
            .unwrap_or_else(|e| panic!("artifact admission failed for {root}: {e:#}"));
            assert_eq!(payload, call.payload, "{root}");
            assert_eq!(intent.invocation, invocation, "{root}");
            assert_eq!(intent.metadata, meta, "{root}");
            compiled.push(root);
            (intent.invocation, intent.metadata)
        } else {
            fixtures.push(root);
            (invocation, meta)
        };
        let mut builder = TransactionBuilder::new(network, authority.clone(), call.fee_payment);
        builder.set_creation_time(Duration::from_millis(call.creation_time_ms));
        builder.set_ttl(Duration::from_millis(call.transaction_ttl_ms.unwrap()));
        let builder = builder
            .with_metadata(meta)
            .with_executable(Executable::ContractCall(invocation));

        let local = builder.encode_payload();
        verify_payload(&local, &prepared).unwrap();
        assert_eq!(hex::encode(&local), raw, "{root}");
        assert_eq!(
            hex::encode(encode_adaptive(&builder.payload().fee_payment)),
            fee,
            "{root}"
        );
        assert_eq!(
            hex::encode(encode_adaptive(&builder.payload().metadata)),
            metadata,
            "{root}"
        );
        assert_eq!(hex::encode(builder.payload_hash_bytes()), message, "{root}");
        assert_eq!(call.signing_message_hex, message, "{root}");
        assert_eq!(
            hex::encode(builder.hash_as_entrypoint().as_ref()),
            txid,
            "{root}"
        );
        let decoded = TransactionBuilder::decode_payload(&prepared).unwrap();
        assert_eq!(decoded.payload(), builder.payload(), "{root}");
        assert_eq!(decoded.encode_payload(), prepared, "{root}");

        for i in 0..prepared.len() {
            prepared[i] ^= 1;
            assert!(verify_payload(&local, &prepared).is_err(), "{root} at {i}");
            prepared[i] ^= 1;
            mutations += 1;
        }
        assert!(verify_payload(&local, &prepared[1..]).is_err(), "{root}");
        prepared.push(0);
        assert!(verify_payload(&local, &prepared).is_err(), "{root}");
    }
    assert_eq!(fixtures.len(), 90);
    assert_eq!(compiled, fixtures);
    println!("checked 90 synthetic and 90 compiled frames and rejected {mutations} mutations");
}
