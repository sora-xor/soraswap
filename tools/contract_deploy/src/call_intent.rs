// SPDX-License-Identifier: Apache-2.0
use std::{
    io::{self, Read},
    path::Path,
    time::Duration,
};

use eyre::{Result, ensure};
use iroha::{
    config::Config,
    data_model::{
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

pub fn verify(config: &Config, artifact: &Path) -> Result<()> {
    const MAX_BYTES: usize = 2 * 1024 * 1024;
    let mut input = Vec::new();
    io::stdin()
        .take(MAX_BYTES as u64 + 1)
        .read_to_end(&mut input)?;
    ensure!(
        input.len() <= MAX_BYTES,
        "call intent exceeds the input limit"
    );
    let call: Call = norito::json::from_slice(&input)?;
    ensure!(
        call.authority == config.account,
        "call authority differs from the selected account"
    );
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
    let digest = hex::encode(builder.payload_hash_bytes());
    ensure!(
        digest == call.signing_message_hex,
        "draft payload differs from the locally constructed transaction"
    );
    println!("{}", hex::encode(builder.hash_as_entrypoint().as_ref()));
    Ok(())
}
