// SPDX-License-Identifier: Apache-2.0
// Offline adapter for the guarded executor excerpts in check_sponsor_vectors.py.
// Resolve an authorized revision and global asset in memory. There is no node,
// signature verification, policy staging, queue or physical asset transfer.
use iroha_data_model::{
    ValidationFail,
    account::AccountId,
    asset::{AssetBalancePolicy, AssetDefinitionId},
    nexus::{
        FeeRejectionCode, FeeSponsorAssetBudget, FeeSponsorBeneficiaryEpochBudgetWindow,
        FeeSponsorBlockBudgetWindow, FeeSponsorBudgetCounter, FeeSponsorBudgetCounterKey,
        FeeSponsorBudgetWindow, FeeSponsorEligibility, FeeSponsorProgramEpochBudgetWindow,
        FeeSponsorProgramId, FeeSponsorProgramRevision, FeeSponsorVault, FeeSponsorVaultKey,
    },
    transaction::{FeeChargeKind, FeeChargeLimit, FeePaymentIntent},
};
use iroha_primitives::numeric::{Numeric, Quantity};
use std::{
    collections::BTreeMap,
    io::{self, BufRead},
};

type Counters = BTreeMap<FeeSponsorBudgetCounterKey, FeeSponsorBudgetCounter>;
type Vaults = BTreeMap<FeeSponsorVaultKey, FeeSponsorVault>;
struct World {
    asset: AssetDefinitionId,
    fee_sponsor_budget_counters: Counters,
    fee_sponsor_vaults: Vaults,
}
struct Definition;
impl Definition {
    fn balance_scope_policy(&self) -> AssetBalancePolicy {
        AssetBalancePolicy::Global
    }
}
trait WorldReadOnly {
    fn asset_definition(&self, id: &AssetDefinitionId) -> Result<Definition, ()>;
    fn fee_sponsor_budget_counters(&self) -> &Counters;
    fn fee_sponsor_vaults(&self) -> &Vaults;
}
impl WorldReadOnly for World {
    fn asset_definition(&self, id: &AssetDefinitionId) -> Result<Definition, ()> {
        (id == &self.asset).then_some(Definition).ok_or(())
    }
    fn fee_sponsor_budget_counters(&self) -> &Counters {
        &self.fee_sponsor_budget_counters
    }
    fn fee_sponsor_vaults(&self) -> &Vaults {
        &self.fee_sponsor_vaults
    }
}

struct State {
    world: World,
    height: u64,
}
type StateTransaction<'block, 'world> = State;
impl State {
    fn block_height(&self) -> u64 {
        self.height
    }
}
struct Transaction(FeePaymentIntent);
impl Transaction {
    fn fee_payment_intent(&self) -> &FeePaymentIntent {
        &self.0
    }
}

// Decisions are compared only at the success/error boundary.
struct NexusFeeAdmissionError;
impl NexusFeeAdmissionError {
    fn sponsor(_: FeeRejectionCode, _: String) -> Self {
        Self
    }
}
fn nexus_fee_admission_error_to_validation_fail(_: NexusFeeAdmissionError) -> ValidationFail {
    ValidationFail::InternalError("rejected".into())
}

// __CAPACITY__

fn epoch(block_height: u64, budget: &FeeSponsorAssetBudget) -> u64 {
    // __EPOCH__
    epoch
}

struct Executor;
impl Executor {
    // __INCREMENT__

    fn debit(
        state_transaction: &mut State,
        authority: &AccountId,
        transaction: &Transaction,
        resolved: ResolvedSponsorProgram,
        kind: FeeChargeKind,
        asset_definition_id: &AssetDefinitionId,
        amount: &Quantity,
    ) -> Result<(), ValidationFail> {
        let program_id = &resolved.id;
        // __DEBIT__
    }
}

fn units(amount: u64) -> Quantity {
    Quantity::from_canonical_numeric(Numeric::try_new(amount, 28).unwrap()).unwrap()
}

fn run(beneficiary: &AccountId, id: &FeeSponsorProgramId, row: [u64; 13]) {
    let [
        height,
        period,
        tx,
        block,
        program,
        person,
        floor,
        vault,
        bs,
        ps,
        us,
        gas,
        nexus,
    ] = row;
    let asset: AssetDefinitionId = "66owaQmAQMuHxPzxUN3bqZ6FJfDa".parse().unwrap();
    let budget = FeeSponsorAssetBudget {
        asset_definition_id: asset.clone(),
        per_transaction: units(tx),
        per_block: units(block),
        per_program_epoch: units(program),
        per_beneficiary_epoch: units(person),
        reserve_floor: units(floor),
        epoch_length_blocks: period.try_into().unwrap(),
    };
    let epoch = epoch(height, &budget);
    let revision = FeeSponsorProgramRevision {
        program_id: id.clone(),
        revision: 7,
        eligibility: FeeSponsorEligibility::EnrolledOrRouteDefault,
        rules: Vec::new(),
        asset_budgets: vec![budget],
    };
    let resolved = || ResolvedSponsorProgram {
        id: id.clone(),
        revision: revision.clone(),
    };

    let key = FeeSponsorVaultKey {
        program_id: id.clone(),
        asset_definition_id: asset.clone(),
    };
    let opening = FeeSponsorVault {
        key: key.clone(),
        balance: units(vault),
    };
    let windows = [
        (
            FeeSponsorBudgetWindow::Block(FeeSponsorBlockBudgetWindow { height }),
            bs,
        ),
        (
            FeeSponsorBudgetWindow::ProgramEpoch(FeeSponsorProgramEpochBudgetWindow { epoch }),
            ps,
        ),
        (
            FeeSponsorBudgetWindow::BeneficiaryEpoch(FeeSponsorBeneficiaryEpochBudgetWindow {
                epoch,
                beneficiary: beneficiary.clone(),
            }),
            us,
        ),
    ];
    let keys = windows.map(|(window, spent)| {
        (
            FeeSponsorBudgetCounterKey {
                program_id: id.clone(),
                asset_definition_id: asset.clone(),
                window,
            },
            spent,
        )
    });
    let counters = keys
        .iter()
        .filter(|(_, spent)| *spent != 0)
        .map(|(key, spent)| {
            (
                key.clone(),
                FeeSponsorBudgetCounter {
                    key: key.clone(),
                    spent: units(*spent),
                },
            )
        });
    let mut state = State {
        height,
        world: World {
            asset: asset.clone(),
            fee_sponsor_budget_counters: counters.collect(),
            fee_sponsor_vaults: BTreeMap::from([(key.clone(), opening)]),
        },
    };

    let charges: Vec<_> = [
        (FeeChargeKind::Nexus, nexus),
        (FeeChargeKind::PipelineGas, gas),
    ]
    .into_iter()
    .filter(|(_, n)| *n != 0)
    .map(|(kind, n)| FeeChargeBound {
        kind,
        asset_definition_id: asset.clone(),
        max_bound: units(n),
    })
    .collect();
    let limits = charges
        .iter()
        .map(|x| FeeChargeLimit::new(x.kind, x.asset_definition_id.clone(), x.max_bound.clone()));
    let transaction = Transaction(FeePaymentIntent::sponsor(
        id.clone(),
        7,
        limits.collect(),
        None,
    ));
    transaction.0.validate().unwrap();
    let admitted = validate_signed_charge_limits(&transaction.0, &charges).is_ok()
        && evaluate_fee_sponsor_capacity(&state.world, &resolved(), beneficiary, height, &charges)
            .is_ok();

    // Isolate raw settlement from admission. Execution debits gas before Nexus.
    let posted = charges.iter().rev().all(|x| {
        Executor::debit(
            &mut state,
            beneficiary,
            &transaction,
            resolved(),
            x.kind,
            &asset,
            &x.max_bound,
        )
        .is_ok()
    });
    if posted {
        let paid = gas.checked_add(nexus).unwrap();
        assert_eq!(
            state.world.fee_sponsor_vaults[&key].balance,
            units(vault - paid)
        );
        for (key, spent) in keys {
            assert_eq!(
                counter_spent(&state.world, &key),
                units(spent.checked_add(paid).unwrap())
            );
        }
    }
    println!("{epoch} {} {}", u8::from(admitted), u8::from(posted));
}

fn main() {
    // Two public fixture identities from RFC 8032 §7.1.
    let sponsor = AccountId::new(
        "ed0120D75A980182B10AB7D54BFED3C964073A0EE172F3DAA62325AF021A68F707511A"
            .parse()
            .unwrap(),
    );
    let beneficiary = AccountId::new(
        "ed01203D4017C3E843895A92B70AA74D1B7EBC9C982CCF2EC4968CC0CD55F12AF4660C"
            .parse()
            .unwrap(),
    );
    let id = FeeSponsorProgramId::new(sponsor, "fixture".parse().unwrap());
    for raw in io::stdin().lock().lines() {
        let input = raw.unwrap();
        let mut fields = input.split_ascii_whitespace();
        assert_eq!(fields.next(), Some("row"));
        let row = fields.map(|n| n.parse().unwrap()).collect::<Vec<_>>();
        run(&beneficiary, &id, row.try_into().unwrap());
    }
}
