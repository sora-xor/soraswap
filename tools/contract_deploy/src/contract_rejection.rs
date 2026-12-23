// SPDX-License-Identifier: Apache-2.0
//! Decode the typed rejection carried by a validated transaction output.

use std::io::Read;

use eyre::{Result, bail, ensure};
use iroha::data_model::{
    ValidationFail,
    executor::ContractRejection,
    ivm_c10::{TransactionRejectionReasonC10V1, ValidationFailC10V1},
    transaction::error::TransactionRejectionReason,
};
use norito::json::{self, Value};

const MAX_BYTES: usize = 2 * 1024 * 1024;

#[derive(norito::derive::JsonDeserialize)]
#[norito(deny_unknown_fields)]
struct Input {
    kind: String,
    reason: String,
}

pub fn decode(reader: impl Read) -> Result<ContractRejection> {
    let mut input = Vec::new();
    reader.take(MAX_BYTES as u64 + 1).read_to_end(&mut input)?;
    ensure!(
        input.len() <= MAX_BYTES,
        "rejection exceeds the input limit"
    );
    let Input { kind, reason } = json::from_slice(&input)?;
    let reason = Value::String(reason);

    // The output kind selects the only allowed Norito schema for the Err field.
    match kind.as_str() {
        "network" | "network_with_lifecycle" => {
            if let TransactionRejectionReason::Validation(ValidationFail::ContractRejected(error)) =
                json::from_value(reason)?
            {
                return Ok(error);
            }
        }
        "c10" => {
            if let TransactionRejectionReasonC10V1::Validation(
                ValidationFailC10V1::ContractRejected(error),
            ) = json::from_value(reason)?
            {
                return Ok(error);
            }
        }
        _ => bail!("unsupported transaction output kind"),
    }
    bail!("transaction did not contain a contract rejection")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rejection() -> ContractRejection {
        ContractRejection {
            contract: "VaultManager".into(),
            error_type: "example/vault@1::VaultManager::VaultError".into(),
            schema_hash: [7; 32],
            name: "ShareAssetAlreadyBound".into(),
            code: 22,
            message: Some("Already bound".into()),
        }
    }

    fn input(kind: &str, reason: &impl json::JsonSerialize) -> Vec<u8> {
        let reason = json::to_json(reason).unwrap();
        format!(r#"{{"kind":"{kind}","reason":{reason}}}"#).into_bytes()
    }

    #[test]
    fn exact_family_preserves_the_native_contract_error() {
        let network =
            TransactionRejectionReason::Validation(ValidationFail::ContractRejected(rejection()));
        let c10 = TransactionRejectionReasonC10V1::Validation(
            ValidationFailC10V1::ContractRejected(rejection()),
        );
        for kind in ["network", "network_with_lifecycle"] {
            assert_eq!(decode(&input(kind, &network)[..]).unwrap(), rejection());
            assert!(decode(&input(kind, &c10)[..]).is_err());
        }
        assert_eq!(decode(&input("c10", &c10)[..]).unwrap(), rejection());
        assert!(decode(&input("c10", &network)[..]).is_err());
        assert!(decode(&input("other", &network)[..]).is_err());
    }

    #[test]
    fn unrelated_failures_do_not_prove_a_contract_rejection() {
        let network = TransactionRejectionReason::Validation(ValidationFail::NotPermitted(
            rejection().to_string(),
        ));
        let c10 = TransactionRejectionReasonC10V1::Validation(ValidationFailC10V1::TooComplex);
        assert!(decode(&input("network", &network)[..]).is_err());
        assert!(decode(&input("c10", &c10)[..]).is_err());
    }

    #[test]
    fn rejects_invalid_ambiguous_and_oversized_input() {
        let reason =
            TransactionRejectionReason::Validation(ValidationFail::ContractRejected(rejection()));
        for raw in [
            r#"{"kind":"network","reason":"malformed!"}"#,
            r#"{"kind":"network"}"#,
            r#"{"kind":"c10","reason":{"Validation":{}}}"#,
        ] {
            assert!(decode(raw.as_bytes()).is_err());
        }
        let mut row = input("network", &reason);
        for field in [r#""extra":1"#, r#""kind":"network""#] {
            let mut ambiguous = format!("{{{field},").into_bytes();
            ambiguous.extend_from_slice(&row[1..]);
            assert!(decode(&ambiguous[..]).is_err());
        }
        row.resize(MAX_BYTES + 1, b' ');
        let mut reader = &row[..];
        assert!(
            decode(&mut reader)
                .unwrap_err()
                .to_string()
                .contains("input limit")
        );
    }
}
