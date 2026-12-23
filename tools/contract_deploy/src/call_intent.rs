// SPDX-License-Identifier: Apache-2.0
use std::{
    io::{self, Read},
    path::Path,
    time::Duration,
};

use eyre::{Result, ensure};
use iroha::{
    config::Config,
    crypto::PublicKey,
    data_model::{
        NetworkId,
        account::AccountId,
        smart_contract::ContractAddress,
        transaction::{Executable, FeePaymentIntent, TransactionBuilder},
    },
};
use iroha_contract_deploy::{MAX_DEPLOYMENT_ARTIFACT_BYTES, call::trusted_contract_intent};
use iroha_fs::SelectedRegularFile;
use norito::json::{Map, Value};

#[derive(norito::derive::JsonDeserialize)]
struct Call {
    authority: AccountId,
    contract_address: ContractAddress,
    entrypoint: String,
    payload: Option<Value>,
    fee_payment: FeePaymentIntent,
    creation_time_ms: u64,
    transaction_ttl_ms: Option<u64>,
    code_hash_hex: String,
    payload_digest_hex: String,
    signing_message_hex: String,
}

fn verify_authority(authority: &AccountId, account: &AccountId, signer: &PublicKey) -> Result<()> {
    ensure!(
        authority == account,
        "call authority differs from the selected account"
    );
    authority.bind_signer_key(signer)?;
    Ok(())
}

#[derive(norito::derive::JsonSerialize)]
struct VerifiedCall {
    network_id: String,
    tx_hash_hex: String,
}

fn verified_call_json(network: NetworkId, tx_hash: &[u8]) -> Result<String> {
    Ok(norito::json::to_json(&VerifiedCall {
        network_id: network.to_string(),
        tx_hash_hex: hex::encode(tx_hash),
    })?)
}

// A length-delimited JSON object followed by the exact prepared transaction.
// Keep the two limits independent and compare the entire remainder at EOF.
fn read_intent(mut source: impl Read) -> Result<(Vec<u8>, Vec<u8>)> {
    const MAX_BYTES: usize = 2 * 1024 * 1024;
    const MAX_PAYLOAD: usize = 16 * 1024 * 1024;
    let mut length = [0_u8; 4];
    source.read_exact(&mut length)?;
    let size = u32::from_le_bytes(length) as usize;
    ensure!(size <= MAX_BYTES, "call intent exceeds the input limit");
    let mut input = vec![0; size];
    source.read_exact(&mut input)?;
    let mut payload = Vec::new();
    source
        .take(MAX_PAYLOAD as u64 + 1)
        .read_to_end(&mut payload)?;
    ensure!(
        !payload.is_empty() && payload.len() <= MAX_PAYLOAD,
        "prepared transaction has invalid length"
    );
    Ok((input, payload))
}

fn verify_payload(local: &[u8], prepared: &[u8]) -> Result<()> {
    ensure!(
        local == prepared,
        "prepared transaction bytes differ from the local call"
    );
    Ok(())
}

pub fn verify(config: &Config, artifact: &Path) -> Result<()> {
    let (input, prepared) = read_intent(io::stdin().lock())?;
    let call: Call = norito::json::from_slice(&input)?;
    verify_authority(
        &call.authority,
        &config.account,
        config.key_pair.public_key(),
    )?;
    call.fee_payment.validate()?;
    let artifact = SelectedRegularFile::capture(artifact)?.read(MAX_DEPLOYMENT_ARTIFACT_BYTES)?;
    let (intent, arguments) = trusted_contract_intent(
        &artifact,
        call.contract_address,
        &call.entrypoint,
        call.payload.unwrap_or_else(|| Value::Object(Map::new())),
        false,
    )?;
    let code_hash = hex::encode(intent.invocation.expected_code_hash.as_ref());
    ensure!(
        call.code_hash_hex == code_hash,
        "draft code hash differs from the local artifact"
    );
    let canonical_arguments = arguments
        .as_ref()
        .map(norito::json::to_json)
        .transpose()?
        .unwrap_or_default();
    ensure!(
        blake3::hash(canonical_arguments.as_bytes())
            .to_hex()
            .as_str()
            == call.payload_digest_hex,
        "draft argument digest differs from the local call"
    );
    let mut builder =
        TransactionBuilder::new(config.network_id, config.account.clone(), call.fee_payment);
    builder.set_creation_time(Duration::from_millis(call.creation_time_ms));
    if let Some(ttl) = call.transaction_ttl_ms {
        builder.set_ttl(Duration::from_millis(ttl));
    }
    let builder = builder
        .with_metadata(intent.metadata)
        .with_executable(Executable::ContractCall(intent.invocation));
    verify_payload(&builder.encode_payload(), &prepared)?;
    let digest = hex::encode(builder.payload_hash_bytes());
    ensure!(
        digest == call.signing_message_hex,
        "draft payload differs from the locally constructed transaction"
    );
    println!(
        "{}",
        verified_call_json(config.network_id, builder.hash_as_entrypoint().as_ref())?
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use iroha::crypto::{Algorithm, KeyPair};

    #[test]
    fn framed_intent_treats_the_entire_suffix_as_binary() {
        let data = b"\x02\0\0\0{}\0\xff\n{}";
        let (json, payload) = read_intent(&data[..]).unwrap();
        assert_eq!(json, b"{}");
        assert_eq!(payload, b"\0\xff\n{}");
        for n in 0..=6 {
            assert!(read_intent(&data[..n]).is_err());
        }
        assert!(read_intent(&b"{\"authority\":\"test\"}"[..]).is_err());
        assert!(read_intent(&b"\x01\x00\x20\x00"[..]).is_err());
    }

    #[test]
    fn framed_intent_limits_are_independent() {
        let json_len = 2 * 1024 * 1024_u32;
        let payload_len = 16 * 1024 * 1024;
        let mut input = json_len.to_le_bytes().to_vec();
        input.resize(4 + json_len as usize + payload_len, 0);
        let (json, payload) = read_intent(&input[..]).unwrap();
        assert_eq!(json.len(), json_len as usize);
        assert_eq!(payload.len(), payload_len);
        input.push(0);
        assert!(read_intent(&input[..]).is_err());
    }

    #[test]
    fn compare_every_byte_before_accepting_the_digest() {
        let local = b"\0\x01\x02\xff";
        verify_payload(local, local).unwrap();
        for i in 0..local.len() {
            let mut altered = *local;
            altered[i] ^= 1;
            assert!(verify_payload(local, &altered).is_err());
        }
        assert!(verify_payload(local, &local[..3]).is_err());
        assert!(verify_payload(local, b"\0\x01\x02\xff\0").is_err());
    }

    #[test]
    fn draft_requires_both_the_selected_account_and_its_signing_key() {
        let key = KeyPair::from_seed(vec![1; 32], Algorithm::Ed25519);
        let other = KeyPair::from_seed(vec![2; 32], Algorithm::Ed25519);
        let account = AccountId::new(key.public_key().clone());
        let foreign = AccountId::new(other.public_key().clone());
        verify_authority(&account, &account, key.public_key()).unwrap();
        assert!(verify_authority(&account, &account, other.public_key()).is_err());
        assert!(verify_authority(&foreign, &account, other.public_key()).is_err());
    }

    #[test]
    fn verified_call_reports_only_the_resolved_network_and_transaction_hash() {
        let network = format!("hash:{}#B99E", "AB".repeat(32));
        let json = verified_call_json(network.parse().unwrap(), &[0xcd; 32]).unwrap();
        let Value::Object(fields) = norito::json::from_slice(json.as_bytes()).unwrap() else {
            panic!("expected a verified call object");
        };
        assert_eq!(fields.len(), 2);
        assert_eq!(fields.get("network_id"), Some(&Value::String(network)));
        assert_eq!(
            fields.get("tx_hash_hex"),
            Some(&Value::String("cd".repeat(32)))
        );
    }
}
