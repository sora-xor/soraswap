// SPDX-License-Identifier: Apache-2.0
//! Native domain acquisition intent and exact current-policy rent bounds.

use eyre::{Result, bail};
use iroha::data_model::{
    account::AccountId,
    alias_setup::{
        AliasDomainIntentV1, AliasIntentV1, AliasLeaseAcquisitionV1, AliasQuoteGuardV1,
        AliasSetupPlanRequestV1, ResolvedDomainV1,
    },
    isi::alias_setup::EnsureAlias,
    sns::{DOMAIN_NAME_SUFFIX_ID, NameSelectorV1, SuffixPolicyV1, pricing::quote_lease_price},
};
use iroha_model_base::{domain::DomainId, topology::DataSpaceId};

pub fn request(
    owner: &AccountId,
    domain: &str,
    policy: &SuffixPolicyV1,
    valid_until_ms: u64,
) -> Result<AliasSetupPlanRequestV1> {
    let canonical_name = DomainId::parse_fully_qualified(domain)?;
    if canonical_name.to_string() != domain || canonical_name.dataspace().as_ref() != "universal" {
        bail!("domain acquisition requires an exact canonical domain in universal");
    }
    let selector = NameSelectorV1::new(DOMAIN_NAME_SUFFIX_ID, domain)?;
    let rent = quote_lease_price(policy, &selector, 1, None)?;
    Ok(AliasSetupPlanRequestV1::new(vec![EnsureAlias::new(
        AliasIntentV1::Domain(AliasDomainIntentV1 {
            domain: ResolvedDomainV1::new(canonical_name, DataSpaceId::UNIVERSAL),
            owner: owner.clone(),
        }),
        AliasLeaseAcquisitionV1::new(1, Some(rent.pricing_class)),
        AliasQuoteGuardV1 {
            expected_policy_version: policy.policy_version,
            expected_payment_asset: rent.payment_asset,
            max_amount: rent.amount,
            valid_until_ms,
        },
    )]))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn policy() -> SuffixPolicyV1 {
        let mut policy = iroha::data_model::sns::fixtures::default_policy();
        policy.suffix_id = DOMAIN_NAME_SUFFIX_ID;
        policy.payment_asset_id = "6TEAJqbb8oEPmLncoNiMRbLEK6tw".to_owned();
        policy.min_term_years = 1;
        policy.max_term_years = 5;
        policy.pricing.truncate(1);
        policy.pricing[0].label_regex = r"^[a-z0-9-]{1,63}\.[a-z0-9-]{1,63}$".to_owned();
        policy.pricing[0].base_price.amount = "0.5".parse().unwrap();
        policy.pricing[0].min_duration_years = 1;
        policy.pricing[0].max_duration_years = 5;
        policy
    }

    #[test]
    fn native_quote_preserves_fractional_rent_and_exact_policy_bounds() {
        let policy = policy();
        let request = request(&policy.steward, "batch-amm.universal", &policy, 123456).unwrap();
        assert_eq!(request.schema_version, 1);
        assert_eq!(request.intents.len(), 1);
        let intent = &request.intents[0];
        assert_eq!(intent.quote_guard.max_amount.to_string(), "0.5");
        assert_eq!(
            intent.quote_guard.expected_policy_version,
            policy.policy_version
        );
        assert_eq!(intent.quote_guard.valid_until_ms, 123456);
        assert_eq!(intent.acquisition.term_years, 1);
    }

    #[test]
    fn unsupported_namespaces_or_policy_tiers_are_rejected() {
        let mut policy = policy();
        for domain in ["batch_amm.universal", "batch-amm.other", "universal"] {
            assert!(request(&policy.steward, domain, &policy, 123456).is_err());
        }
        policy.suffix_id = 1;
        assert!(request(&policy.steward, "batch-amm.universal", &policy, 123456).is_err());
    }
}
