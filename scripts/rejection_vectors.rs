// SPDX-License-Identifier: Apache-2.0
//! Exercise public output reservations with synthetic receipt shapes. No
//! transaction runs here. Receipt validity belongs to validate_structure.
use iroha_data_model::{
    account::AccountId,
    asset::{AssetDefinitionId, AssetId},
    block::{
        consensus::{NexusFeeReceipt, NexusFeeScheduleInputs, NexusFeeSettlementV1},
        execution_output::{
            ExecutionOutputV1 as Row, InvocationCompletionV1, NETWORK_REJECTION_DIAGNOSTIC_OMITTED,
            NetworkExecutionOutputV2, PipelineEventPositionV1, PipelineInvocationV1,
            TriggerLifecycleActionCodecV1, TriggerLifecycleActionFrameV1, TriggerLifecycleChangeV1,
            TriggerLifecycleEffectV1, TriggerLifecycleEffectsV1, TriggerLifecycleOriginV1,
            TriggerLifecycleStateKindV1, TriggerLifecycleStateV1, TriggerUseV1,
            lifecycle_unavailable_frame,
        },
        output_budget::{
            ExecutionOutputBudget, ExecutionOutputLimits, ExecutionOutputPhaseReservation,
            ReservedExecutionOutput,
        },
    },
    events::{
        data::prelude::{
            AssetBatchTransferLegStatus, AssetBatchTransferOutcome, AssetBatchTransferRejection,
            AssetBatchTransferRejectionCode,
        },
        trigger_completed::TriggerCompletedOutcome,
    },
    ivm_c10::TransactionRejectionReasonC10V1,
    nexus::FeeDebitSource,
    transaction::{
        TransactionResult,
        error::{TransactionLimitError, TransactionRejectionReason},
    },
};
use iroha_primitives::numeric::Quantity;

fn account() -> AccountId {
    // Public key from RFC 8032 section 7.1 test 1.
    AccountId::new(
        "ed0120D75A980182B10AB7D54BFED3C964073A0EE172F3DAA62325AF021A68F707511A"
            .parse()
            .unwrap(),
    )
}

fn asset() -> AssetDefinitionId {
    "66owaQmAQMuHxPzxUN3bqZ6FJfDa".parse().unwrap()
}

fn receipt(kind: &str) -> Option<NexusFeeReceipt> {
    let (instructions, gas, base, per_gas) = match kind {
        "none" => return None,
        "pin" => (1, 264, 2_u32, 0_u32),
        "call" => (0, 2048, 1_u32, 3_u32),
        _ => unreachable!(),
    };
    Some(NexusFeeReceipt {
        version: NexusFeeReceipt::VERSION,
        source_id: [0x31; 32],
        dataspace_id: 7_u64.into(),
        lane_id: 1_u32.into(),
        block_height: 42,
        debit_source: FeeDebitSource::Account(account()),
        fee_asset_id: asset(),
        program_revision: None,
        lease_id: None,
        fee_amount: Quantity::from(u64::from(base) + gas * u64::from(per_gas)),
        settlement: NexusFeeSettlementV1::Burn,
        schedule: NexusFeeScheduleInputs {
            tx_bytes_len: 512,
            instruction_count: instructions,
            gas_used: gas,
            base_fee: Quantity::from(base),
            per_byte_fee: Quantity::zero(),
            per_instruction_fee: Quantity::zero(),
            per_gas_unit_fee: Quantity::from(per_gas),
        },
    })
}

#[derive(Clone, Copy)]
struct Profile {
    c10: bool,
    lifecycle: bool,
}

impl Profile {
    fn terminal(self, index: u32) -> Row {
        let row = Row::network_output_limit_rejection(index);
        let row = if self.lifecycle {
            let Row::Network(execution) = row else {
                unreachable!()
            };
            Row::NetworkWithLifecycle(NetworkExecutionOutputV2 {
                execution,
                trigger_lifecycle: TriggerLifecycleEffectsV1::Complete { effects: vec![] },
            })
        } else {
            row
        };
        if self.c10 {
            row.into_c10_output_limit().unwrap()
        } else {
            row
        }
    }

    fn row(self, case: &str, message: &str, fee: Option<NexusFeeReceipt>) -> Row {
        if case == "pipeline" {
            return Row::pipeline_output_limit_rejection(PipelineInvocationV1 {
                event: PipelineEventPositionV1::BlockApproved,
                candidate_index: 0,
                trigger: TriggerUseV1 {
                    trigger_id: "synthetic".parse().unwrap(),
                    registered_at_height: 1,
                    action_hash: "31".repeat(32).parse().unwrap(),
                },
            });
        }
        let profile = Profile {
            c10: self.c10 ^ (case == "profile"),
            lifecycle: self.lifecycle ^ (case == "trace"),
        };
        let mut row = profile.terminal(if case == "foreign" { 7 } else { 1 });
        let error = TransactionLimitError {
            reason: message.into(),
        };
        let legs = if matches!(case, "applied" | "rejected") {
            vec![AssetBatchTransferOutcome {
                leg_index: 0,
                leg_id: "rolled-back".into(),
                asset: AssetId::new(asset(), account()),
                destination: account(),
                amount: Quantity::from(2_u32),
                status: if case == "applied" {
                    AssetBatchTransferLegStatus::Applied
                } else {
                    AssetBatchTransferLegStatus::Rejected(AssetBatchTransferRejection {
                        code: AssetBatchTransferRejectionCode::InsufficientFunds,
                        message: "synthetic failure".into(),
                    })
                },
            }]
        } else {
            vec![]
        };
        let completions = match &mut row {
            Row::C10(output) => {
                output.result.0 = if case == "success" {
                    Ok(vec![])
                } else {
                    Err(TransactionRejectionReasonC10V1::LimitCheck(error))
                };
                output.result.1 = legs;
                output.result.2 = fee;
                &mut output.completions
            }
            Row::Network(output)
            | Row::NetworkWithLifecycle(NetworkExecutionOutputV2 {
                execution: output, ..
            }) => {
                output.result = TransactionResult::new(if case == "success" {
                    Ok(vec![])
                } else {
                    Err(TransactionRejectionReason::LimitCheck(error))
                });
                output.result.set_batch_transfer_outcomes(legs);
                output.result.set_nexus_fee_receipt(fee);
                &mut output.completions
            }
            _ => unreachable!(),
        };
        if matches!(case, "callback" | "failed") {
            completions.push(InvocationCompletionV1 {
                trigger_id: "synthetic".parse().unwrap(),
                callback_index: 0,
                outcome: if case == "callback" {
                    TriggerCompletedOutcome::Success
                } else {
                    TriggerCompletedOutcome::Failure("synthetic failure".into())
                },
            });
        }
        if case == "effect" {
            let trace = match &mut row {
                Row::NetworkWithLifecycle(output) => &mut output.trigger_lifecycle,
                Row::C10(output) => output.trigger_lifecycle.as_mut().unwrap(),
                _ => unreachable!(),
            };
            let TriggerLifecycleEffectsV1::Complete { effects } = trace;
            effects.push(TriggerLifecycleEffectV1 {
                ordinal: 0,
                trigger_id: "synthetic".parse().unwrap(),
                origin: TriggerLifecycleOriginV1::DirectNetworkInstruction { item_index: 0 },
                change: TriggerLifecycleChangeV1::Insert {
                    after: TriggerLifecycleStateV1 {
                        kind: TriggerLifecycleStateKindV1::Data,
                        registered_at_height: None,
                        action_hash: None,
                        action: TriggerLifecycleActionFrameV1 {
                            codec: TriggerLifecycleActionCodecV1::NoritoCanonicalV1,
                            bytes: lifecycle_unavailable_frame(1).unwrap().to_vec(),
                        },
                        retry_state: None,
                    },
                },
            });
        }
        row
    }
}

fn width(row: &Row) -> u64 {
    norito::canonical_frame_len(row).unwrap() as u64
}

fn retain(budget: &mut ExecutionOutputBudget, row: Row) {
    let reservation = budget.begin(row.clone()).unwrap();
    let ReservedExecutionOutput::Accepted(actual) = reservation.finish(row.clone()).unwrap() else {
        panic!("lost a reserved neighbor")
    };
    assert_eq!(actual, row);
}

fn exercise(profile: Profile, kind: &str, label: &str) {
    let case = label.strip_prefix("tight_").unwrap_or(label);
    let Profile { c10, lifecycle } = profile;
    let original = Profile {
        c10: false,
        lifecycle,
    };
    let terminal = original.terminal(1);
    let first = original.terminal(0);
    let last = original.terminal(2);
    let fee = receipt(kind);
    let actual = profile.row(case, &"x".repeat(4096), fee.clone());
    let fallback = profile.row("bounded", NETWORK_REJECTION_DIAGNOSTIC_OMITTED, fee.clone());
    let prior = width(&first);
    let full = width(&actual);
    let short = width(&fallback);
    let portable = actual
        .result()
        .nexus_fee_receipt()
        .map_or(0, |r| norito::canonical_frame_len(r).unwrap() as u64);
    let unit = width(&terminal).max(width(&profile.terminal(1)));
    let ceiling = match case {
        "unfunded" | "ceiling" => unit.max(short - 1),
        _ => unit.max(short),
    };
    let later = ceiling;
    let max_row = match label {
        "row" | "ceiling" => full - 1,
        "short" | "unfunded" => ceiling,
        _ if label.starts_with("tight_") => ceiling,
        _ => full.max(ceiling),
    };
    let max_total = match case {
        "total" => prior + full + later - 1,
        "exact" => prior + full + later,
        _ => 3 * max_row,
    };
    let limits = ExecutionOutputLimits {
        max_outputs: 3,
        max_output_bytes: max_row,
        max_total_output_bytes: max_total,
        max_executed_wire_bytes: max_total + 4096,
    };
    let empty = ExecutionOutputPhaseReservation {
        count: 0,
        terminal_bytes_per_output: 0,
    };
    let slots = ExecutionOutputPhaseReservation {
        count: 3,
        terminal_bytes_per_output: ceiling,
    };
    let mut budget = ExecutionOutputBudget::new(limits, [slots, empty, empty]).unwrap();
    retain(&mut budget, first);
    let mut reservation = budget.begin(terminal).unwrap();
    if c10 {
        reservation.select_c10().unwrap();
    }
    let selected = reservation.finish_network_rejection(actual.clone());
    let status = match selected {
        Err(_) => {
            assert!(budget.begin(last).is_err());
            assert!(budget.finish().is_err());
            0
        }
        Ok(row) => {
            assert_eq!(row.result().nexus_fee_receipt(), fee.as_ref());
            assert!(!row.is_output_limit_rejection());
            let status = if row == actual {
                1
            } else {
                assert_eq!(row, fallback);
                2
            };
            let expected = prior + width(&row) + width(&last);
            retain(&mut budget, last);
            assert_eq!(budget.finish().unwrap(), (3, expected));
            status
        }
    };
    let network = u8::from(case != "pipeline");
    let rejected = u8::from(case != "success");
    let same = u8::from(!matches!(
        case,
        "foreign" | "trace" | "profile" | "pipeline"
    ));
    let clean = u8::from(!matches!(
        case,
        "applied" | "rejected" | "callback" | "failed" | "pipeline" | "effect"
    ));
    let life = u8::from(lifecycle);
    let family = if c10 { "c10" } else { "regular" };
    println!(
        "{family}-{life}-{kind}-{label} {network} {rejected} {same} {clean} {full} {short} {portable} {max_row} {max_total} {prior} {later} {life} {ceiling} {status}"
    );
}

fn main() {
    for c10 in [false, true] {
        for lifecycle in [false, true] {
            for kind in ["none", "pin", "call"] {
                for case in [
                    "exact", "row", "total", "short", "unfunded", "ceiling", "success", "pipeline",
                ] {
                    exercise(Profile { c10, lifecycle }, kind, case);
                }
                for case in [
                    "foreign", "trace", "profile", "applied", "rejected", "callback", "failed",
                    "effect",
                ] {
                    if case == "effect" && !lifecycle {
                        continue;
                    }
                    exercise(Profile { c10, lifecycle }, kind, case);
                    exercise(Profile { c10, lifecycle }, kind, &format!("tight_{case}"));
                }
            }
        }
    }
}
