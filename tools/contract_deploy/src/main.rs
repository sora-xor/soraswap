// SPDX-License-Identifier: Apache-2.0
//! SoraSwap's command boundary for the canonical native deployment service.

use std::{collections::BTreeMap, env, path::PathBuf};

use eyre::{Result, WrapErr, bail, eyre};
use iroha::{
    config::Config,
    data_model::{smart_contract::ContractAlias, transaction::FeePaymentIntent},
};
use iroha_contract_deploy::{
    DeploymentPreflight, DeploymentProgress, DeploymentReceipt, DeploymentRequest,
    DeploymentService, MAX_DEPLOYMENT_ARTIFACT_BYTES,
};
use iroha_fs::SelectedRegularFile;

mod call_intent;
mod contract_rejection;
mod domain_intent;

const HELP: &str = "soraswap-contract-deploy COMMAND --config FILE [COMMAND OPTIONS]\n\
Commands:\n\
  verify-call --artifact FILE\n\
      Verify prepared bytes and digests against local code. Stdin carries a u32 LE JSON length, JSON call intent and raw transaction through EOF.\n\
  contract-rejection\n\
      Decode a committed transaction's contract rejection from JSON on stdin, offline.\n\
  asset-id --domain DOMAIN --name NAME\n\
      Emit the canonical asset definition identifier as a JSON string.\n\
  domain-intent --domain DOMAIN --policy FILE\n\
      Emit a native one-year domain intent from the exact current SNS policy.\n\
  prepare --artifact FILE --alias ALIAS --fee-payment FILE\n\
      Read native preflight and persist the signed plan without submission.\n\
  deploy --artifact FILE --alias ALIAS --fee-payment FILE\n\
      Prepare and execute a new deployment in a new journal.\n\
  resume\n\
      Recover the exact retained plan; never re-sign or replay attempted hashes.\n\
  inspect\n\
      Authenticate the retained preflight locally, with no network requests.\n\
The selected client file supplies all identity and signing configuration.\n\
prepare, deploy, resume, and inspect require --journal DIRECTORY.\n\
Deployment commands emit one JSON object with preflight, receipt, and journal.\n\
domain-intent emits the native alias setup request JSON.\n";

#[derive(Debug, PartialEq, Eq)]
enum Command {
    VerifyCall,
    ContractRejection,
    DomainIntent,
    AssetId,
    Prepare,
    Deploy,
    Resume,
    Inspect,
}

#[derive(Debug)]
struct Arguments {
    command: Command,
    config: PathBuf,
    journal: Option<PathBuf>,
    artifact: Option<PathBuf>,
    alias: Option<String>,
    fee_payment: Option<PathBuf>,
    domain: Option<String>,
    policy: Option<PathBuf>,
    name: Option<String>,
}

impl Arguments {
    fn parse(args: impl IntoIterator<Item = String>) -> Result<Option<Self>> {
        let mut args = args.into_iter();
        let Some(command) = args.next() else {
            bail!("a command is required; use --help");
        };
        if command == "--help" || command == "-h" {
            if args.next().is_some() {
                bail!("--help accepts no other arguments");
            }
            return Ok(None);
        }
        let command = match command.as_str() {
            "verify-call" => Command::VerifyCall,
            "contract-rejection" => Command::ContractRejection,
            "domain-intent" => Command::DomainIntent,
            "asset-id" => Command::AssetId,
            "prepare" => Command::Prepare,
            "deploy" => Command::Deploy,
            "resume" => Command::Resume,
            "inspect" => Command::Inspect,
            _ => bail!("unknown command; use --help"),
        };
        let mut flags = BTreeMap::new();
        while let Some(flag) = args.next() {
            if !matches!(
                flag.as_str(),
                "--config"
                    | "--journal"
                    | "--artifact"
                    | "--alias"
                    | "--fee-payment"
                    | "--domain"
                    | "--policy"
                    | "--name"
            ) {
                bail!("unknown option {flag}");
            }
            let value = args
                .next()
                .ok_or_else(|| eyre!("missing value for {flag}"))?;
            if value.is_empty() || value.starts_with("--") {
                bail!("missing value for {flag}");
            }
            if flags.insert(flag.clone(), value).is_some() {
                bail!("duplicate option {flag}");
            }
        }
        let config = flags
            .remove("--config")
            .ok_or_else(|| eyre!("--config is required"))?;
        if command == Command::ContractRejection && !flags.is_empty() {
            bail!("contract-rejection accepts only --config");
        }
        let journal = flags.remove("--journal").map(PathBuf::from);
        let artifact = flags.remove("--artifact").map(PathBuf::from);
        let alias = flags.remove("--alias");
        let fee_payment = flags.remove("--fee-payment").map(PathBuf::from);
        let domain = flags.remove("--domain");
        let policy = flags.remove("--policy").map(PathBuf::from);
        let name = flags.remove("--name");
        let offline = matches!(
            command,
            Command::DomainIntent
                | Command::AssetId
                | Command::VerifyCall
                | Command::ContractRejection
        );
        if !offline && (domain.is_some() || policy.is_some() || name.is_some()) {
            bail!("--domain, --policy and --name apply only to offline identity commands");
        }
        if !offline && journal.is_none() {
            bail!("--journal is required");
        }
        match command {
            Command::ContractRejection => {}
            Command::VerifyCall => {
                if artifact.is_none()
                    || journal.is_some()
                    || alias.is_some()
                    || fee_payment.is_some()
                    || domain.is_some()
                    || policy.is_some()
                    || name.is_some()
                {
                    bail!("verify-call requires only --config and --artifact");
                }
            }
            Command::AssetId => {
                if domain.is_none() || name.is_none() {
                    bail!("asset-id requires --domain and --name");
                }
                if journal.is_some()
                    || artifact.is_some()
                    || alias.is_some()
                    || fee_payment.is_some()
                    || policy.is_some()
                {
                    bail!("asset-id accepts only --config, --domain and --name");
                }
            }
            Command::DomainIntent => {
                if domain.is_none() || policy.is_none() {
                    bail!("domain-intent requires --domain and --policy");
                }
                if journal.is_some()
                    || artifact.is_some()
                    || alias.is_some()
                    || fee_payment.is_some()
                    || name.is_some()
                {
                    bail!("domain-intent accepts only --config, --domain and --policy");
                }
            }
            Command::Prepare | Command::Deploy => {
                if artifact.is_none() || alias.is_none() || fee_payment.is_none() {
                    bail!("prepare and deploy require --artifact, --alias, and --fee-payment");
                }
            }
            Command::Resume | Command::Inspect => {
                if artifact.is_some() || alias.is_some() || fee_payment.is_some() {
                    bail!(
                        "resume and inspect use only the retained plan; replacement inputs are forbidden"
                    );
                }
            }
        }
        Ok(Some(Self {
            command,
            config: config.into(),
            journal,
            artifact,
            alias,
            fee_payment,
            domain,
            policy,
            name,
        }))
    }
}

#[derive(norito::derive::JsonSerialize)]
struct Output {
    preflight: norito::json::Value,
    receipt: Option<norito::json::Value>,
    journal: String,
}

fn emit(
    preflight: &DeploymentPreflight,
    receipt: Option<&DeploymentReceipt>,
    journal: &str,
) -> Result<()> {
    let output = Output {
        // These native methods bind account encodings to the reviewed chain discriminant.
        preflight: preflight.to_json()?,
        receipt: receipt.map(DeploymentReceipt::to_json).transpose()?,
        journal: journal.to_owned(),
    };
    println!("{}", norito::json::to_json_pretty(&output)?);
    Ok(())
}

fn run(args: Arguments) -> Result<()> {
    // Native bounded, private-file custody is retained through the read. No environment
    // overrides or separately extracted private key can replace the selected client.
    let config_bytes = iroha_fs::read_private(&args.config, 1024 * 1024)
        .wrap_err("cannot read the selected private client file")?;
    let (config, _) = Config::load_bytes_with_musubi_publication(&args.config, &config_bytes)
        .map_err(|error| eyre!("invalid client configuration: {error}"))?;
    let _profile = iroha::data_model::account::address::ChainDiscriminantGuard::enter(
        config.account_chain_discriminant,
    );
    if args.command == Command::VerifyCall {
        return call_intent::verify(&config, args.artifact.as_ref().unwrap());
    }
    if args.command == Command::ContractRejection {
        let rejection = contract_rejection::decode(std::io::stdin().lock())?;
        println!("{}", norito::json::to_json(&rejection)?);
        return Ok(());
    }
    if args.command == Command::AssetId {
        let domain = iroha_model_base::domain::DomainId::parse_fully_qualified(
            args.domain.as_ref().unwrap(),
        )?;
        let name = args.name.as_ref().unwrap().parse()?;
        let id = iroha::data_model::asset::AssetDefinitionId::derive_from_components(domain, name);
        println!("{}", norito::json::to_json(&id)?);
        return Ok(());
    }
    if args.command == Command::DomainIntent {
        let policy_file = SelectedRegularFile::capture(args.policy.as_ref().unwrap())?;
        let policy = norito::json::from_slice(&policy_file.read(1024 * 1024)?)?;
        let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)?;
        let valid_until_ms = u64::try_from(
            now.checked_add(config.transaction_ttl)
                .ok_or_else(|| eyre!("domain intent deadline overflow"))?
                .as_millis(),
        )?;
        let request = domain_intent::request(
            &config.account,
            args.domain.as_ref().unwrap(),
            &policy,
            valid_until_ms,
        )?;
        policy_file.revalidate()?;
        println!("{}", norito::json::to_json_pretty(&request)?);
        return Ok(());
    }
    let service = DeploymentService::new(config)?;
    let journal = std::path::absolute(args.journal.as_ref().unwrap())?;
    let journal_text = journal
        .to_str()
        .ok_or_else(|| eyre!("journal path must be UTF-8"))?;

    match args.command {
        Command::DomainIntent
        | Command::AssetId
        | Command::VerifyCall
        | Command::ContractRejection => {
            unreachable!("handled before deployment service creation")
        }
        Command::Prepare | Command::Deploy => {
            // An existing journal always requires explicit exact-plan recovery. This check
            // is advisory; native persist also refuses races, unsafe paths and substitution.
            match std::fs::symlink_metadata(&journal) {
                Ok(_) => bail!("journal already exists; use resume or inspect"),
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
                Err(error) => return Err(error.into()),
            }
            let artifact = SelectedRegularFile::capture(args.artifact.as_ref().unwrap())?;
            let artifact_bytes = artifact.read(MAX_DEPLOYMENT_ARTIFACT_BYTES)?;
            let alias: ContractAlias = args.alias.as_ref().unwrap().parse()?;
            let fee_file = SelectedRegularFile::capture(args.fee_payment.as_ref().unwrap())?;
            let fee_payment: FeePaymentIntent =
                norito::json::from_slice(&fee_file.read(64 * 1024)?)?;
            fee_payment.validate()?;
            if fee_payment.gas_limit().is_none() {
                bail!("deployment requires an explicit gas bound in the fee intent");
            }
            let request = DeploymentRequest {
                artifact: artifact_bytes,
                alias,
                fee_payment,
                governance_approvers: Vec::new(),
            };
            let prepared = service.prepare(&request)?;
            artifact.revalidate()?;
            fee_file.revalidate()?;
            let preflight = prepared.preflight();
            if args.command == Command::Prepare {
                service.persist(&prepared, &journal)?;
                emit(preflight, None, journal_text)
            } else {
                let receipt = service.execute(&prepared, &journal, &mut |event| {
                    if let DeploymentProgress::Prepared(actual) = event {
                        actual.require_same_plan(preflight)?;
                    }
                    Ok(())
                })?;
                emit(preflight, Some(&receipt), journal_text)
            }
        }
        Command::Resume | Command::Inspect => {
            let preflight = service.retained_preflight(&journal)?;
            if args.command == Command::Inspect {
                emit(&preflight, None, journal_text)
            } else {
                let receipt = service.resume(&journal, &mut |event| {
                    if let DeploymentProgress::Prepared(actual) = event {
                        actual.require_same_plan(&preflight)?;
                    }
                    Ok(())
                })?;
                emit(&preflight, Some(&receipt), journal_text)
            }
        }
    }
}

fn main() {
    let result = Arguments::parse(env::args().skip(1)).and_then(|args| match args {
        Some(args) => run(args),
        None => {
            print!("{HELP}");
            Ok(())
        }
    });
    if let Err(error) = result {
        eprintln!("soraswap-contract-deploy: {error:#}");
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(args: &[&str]) -> Result<Option<Arguments>> {
        Arguments::parse(args.iter().map(|arg| (*arg).to_owned()))
    }

    #[test]
    fn help_needs_no_client_or_network() {
        assert!(parse(&["--help"]).unwrap().is_none());
    }

    #[test]
    fn contract_rejection_requires_only_the_selected_config() {
        let args = parse(&["contract-rejection", "--config", "client.toml"])
            .unwrap()
            .unwrap();
        assert_eq!(args.command, Command::ContractRejection);
        assert!(parse(&["contract-rejection"]).is_err());
        for flag in [
            "--artifact",
            "--journal",
            "--domain",
            "--alias",
            "--name",
            "--policy",
            "--fee-payment",
        ] {
            assert!(
                parse(&[
                    "contract-rejection",
                    "--config",
                    "client.toml",
                    flag,
                    "other"
                ])
                .is_err()
            );
        }
    }

    #[test]
    fn asset_id_requires_only_explicit_native_components() {
        let args = parse(&[
            "asset-id",
            "--config",
            "client.toml",
            "--domain",
            "issuer.universal",
            "--name",
            "token",
        ])
        .unwrap()
        .unwrap();
        assert_eq!(args.command, Command::AssetId);
        for args in [
            vec![
                "asset-id",
                "--config",
                "client.toml",
                "--domain",
                "issuer.universal",
            ],
            vec![
                "asset-id",
                "--config",
                "client.toml",
                "--domain",
                "issuer.universal",
                "--name",
                "token",
                "--journal",
                "run",
            ],
            vec![
                "domain-intent",
                "--config",
                "client.toml",
                "--domain",
                "issuer.universal",
                "--policy",
                "policy.json",
                "--name",
                "token",
            ],
        ] {
            assert!(parse(&args).is_err());
        }
    }

    #[test]
    fn exact_plan_recovery_accepts_no_replacement_inputs() {
        let args = parse(&["resume", "--config", "client.toml", "--journal", "run"])
            .unwrap()
            .unwrap();
        assert_eq!(args.command, Command::Resume);
        for flag in ["--artifact", "--alias", "--fee-payment"] {
            assert!(
                parse(&[
                    "resume",
                    "--config",
                    "client.toml",
                    "--journal",
                    "run",
                    flag,
                    "replacement"
                ])
                .is_err()
            );
        }
    }

    #[test]
    fn new_deployment_requires_complete_intent() {
        assert!(parse(&["deploy", "--config", "client.toml", "--journal", "run"]).is_err());
        let args = parse(&[
            "prepare",
            "--config",
            "client.toml",
            "--journal",
            "run",
            "--artifact",
            "pool.to",
            "--alias",
            "dlmm_pool::dlmm.universal",
            "--fee-payment",
            "fee.json",
        ])
        .unwrap()
        .unwrap();
        assert_eq!(args.command, Command::Prepare);
    }

    #[test]
    fn domain_intent_is_offline_and_has_no_deployment_inputs() {
        let args = parse(&[
            "domain-intent",
            "--config",
            "client.toml",
            "--domain",
            "dlmm.universal",
            "--policy",
            "policy.json",
        ])
        .unwrap()
        .unwrap();
        assert_eq!(args.command, Command::DomainIntent);
        assert!(args.journal.is_none());
        assert!(
            parse(&[
                "domain-intent",
                "--config",
                "client.toml",
                "--domain",
                "dlmm.universal"
            ])
            .is_err()
        );
        assert!(
            parse(&[
                "domain-intent",
                "--config",
                "client.toml",
                "--domain",
                "dlmm.universal",
                "--policy",
                "policy.json",
                "--journal",
                "run"
            ])
            .is_err()
        );
    }

    #[test]
    fn ambiguous_or_retired_flags_are_rejected() {
        assert!(
            parse(&[
                "inspect",
                "--config",
                "first",
                "--config",
                "second",
                "--journal",
                "run"
            ])
            .is_err()
        );
        assert!(parse(&["deploy", "--private-key", "secret"]).is_err());
        assert!(parse(&["deploy", "--gov-manifest-approver", "authority"]).is_err());
        assert!(parse(&["resume", "--config", "--journal", "run"]).is_err());
    }
}
