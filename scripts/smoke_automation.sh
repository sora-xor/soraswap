#!/bin/zsh

# Each write commits before the next one. A read can still lag that commit.
# Check the full wire tuple so a response for a different run cannot advance us.
automation_job_payload="$(jq -cn --arg job "$job_name" '{job: $job}')"
automation_job_state() {
  local label="$1" state="$2" retries="$3" runs="$4" next="$5" last="$6"
  local tuple
  tuple="$(jq -cn --args '$ARGS.positional' 1 1 123456 "$state" "$retries" "$next" \
    "$automation_cron_interval_slots" "$automation_max_retries" "$automation_retry_delay_slots" "$last" "$runs")" || return 1
  # A blank slot is assigned by the chain. It must be positive and is
  # checked against its predecessor below before the next transaction.
  submit_contract_view_expect "$config" "$automation_job_queue_contract" mirror_job "$SORASWAP_SMOKE_GAS_LIMIT" \
    "$automation_job_payload" "
      .ok and (.wire_result as \$actual | $tuple as \$expected
        | (\$actual | length) == 11 and all(range(11); . as \$i |
            if \$expected[\$i] == \"\" then (\$actual[\$i] | test(\"^[1-9][0-9]*$\"))
            else \$actual[\$i] == \$expected[\$i] end))" \
    "automation $label for $job_name"
}

automation_observed_slots=()
automation_check_slot() {
  automation_observed_slots+=("$1")
  soraswap_validate_automation_smoke "${automation_observed_slots[@]}"
}

automation_job_before="$(submit_contract_view "$config" "$automation_job_queue_contract" mirror_job \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$automation_job_payload")"
if ! jq -e '.ok and .result == ["0","0","0","0","0","0","0","0","0","0","0"]' <<<"$automation_job_before" >/dev/null; then
  echo "automation smoke requires an unused job name, got $job_name" >&2
  exit 1
fi
job_enqueue_tx_hash="$(call_contract_and_wait "$config" "$automation_job_queue_contract" enqueue "$(
  jq -c '. + {payload_hash: "123456"}' <<<"$automation_job_payload"
)")"
job_config_tx_hash="$(call_contract_and_wait "$config" "$automation_job_queue_contract" configure_job "$(
  jq -c --arg next "$automation_next_slot" --arg max "$automation_max_retries" --arg delay "$automation_retry_delay_slots" \
    '. + {next_slot: $next, max_retries: $max, retry_delay_slots: $delay}' <<<"$automation_job_payload"
)")"
job_assign_executor_tx_hash="$(call_contract_and_wait "$config" "$automation_job_queue_contract" assign_executor "$(
  jq -c --arg executor "$automation_executor" '. + {executor: $executor}' <<<"$automation_job_payload"
)")"
job_cron_tx_hash="$(call_contract_and_wait "$config" "$automation_job_queue_contract" configure_cron "$(
  jq -c --arg interval "$automation_cron_interval_slots" '. + {interval_slots: $interval}' <<<"$automation_job_payload"
)")"
automation_job_state "configured" 1 0 0 "$automation_next_slot" 0 >/dev/null

soraswap_wait_for_block_height_at_least "$config" "$automation_next_slot" "automation initial dispatch" "${automation_wait_args[@]}"
job_dispatch_tx_hash="$(call_contract_and_wait "$config" "$automation_job_queue_contract" dispatch_job "$automation_job_payload")"
job_initial_running_view_json="$(automation_job_state "initial dispatch" 2 0 1 "$automation_next_slot" "")"
automation_initial_run_slot="$(jq -er '.result[9]' <<<"$job_initial_running_view_json")"
automation_check_slot "$automation_initial_run_slot"
job_pause_tx_hash="$(call_contract_and_wait "$config" "$automation_job_queue_contract" pause_job "$automation_job_payload")"
automation_job_state "paused" 4 0 1 "$automation_next_slot" "$automation_initial_run_slot" >/dev/null

soraswap_wait_for_block_height_at_least "$config" "$automation_resume_slot" "automation resume" "${automation_wait_args[@]}"
job_resume_tx_hash="$(call_contract_and_wait "$config" "$automation_job_queue_contract" resume_job "$automation_job_payload")"
job_resumed_view_json="$(automation_job_state "resumed" 1 0 1 "" "$automation_initial_run_slot")"
automation_resumed_slot="$(jq -er '.result[5]' <<<"$job_resumed_view_json")"
automation_check_slot "$automation_resumed_slot"
job_retry_tx_hash="$(call_contract_and_wait "$config" "$automation_job_queue_contract" retry "$automation_job_payload")"
job_retry_state_view_json="$(automation_job_state "retry queued" 1 1 1 "" "$automation_initial_run_slot")"
automation_retry_ready_slot="$(jq -er '.result[5]' <<<"$job_retry_state_view_json")"
automation_check_slot "$automation_retry_ready_slot"

soraswap_wait_for_block_height_at_least "$config" "$automation_retry_ready_slot" "automation retry dispatch" "${automation_wait_args[@]}"
job_retry_dispatch_tx_hash="$(call_contract_and_wait "$config" "$automation_job_queue_contract" dispatch_job "$automation_job_payload")"
job_retry_running_view_json="$(automation_job_state "retry dispatch" 2 1 2 "$automation_retry_ready_slot" "")"
automation_retry_run_slot="$(jq -er '.result[9]' <<<"$job_retry_running_view_json")"
automation_check_slot "$automation_retry_run_slot"
job_complete_tx_hash="$(call_contract_and_wait "$config" "$automation_job_queue_contract" complete_run "$automation_job_payload")"
job_mirror_view_json="$(automation_job_state "completion" 1 0 2 "" "$automation_retry_run_slot")"
automation_expected_next_slot="$(jq -er '.result[5]' <<<"$job_mirror_view_json")"
automation_check_slot "$automation_expected_next_slot"
automation_expected_run_count=2
job_mirror_result_json="$(contract_view_result_json "$job_mirror_view_json")"
automation_schedule_json="$(jq -cn --argjson next "$automation_next_slot" --argjson resume "$automation_resume_slot" \
  --argjson delay "$automation_retry_delay_slots" --argjson max "$automation_max_retries" \
  --argjson first "$automation_initial_run_slot" --argjson resumed "$automation_resumed_slot" --argjson ready "$automation_retry_ready_slot" \
  '{next_slot: $next, resume_slot: $resume, retry_delay: $delay, max_retries: $max,
    initial_run: $first, resumed: $resumed, retry_ready: $ready}')"
