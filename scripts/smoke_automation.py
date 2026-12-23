"""Check the job queue smoke schedule using exact integers."""

import argparse
import sys

from normalize_contract_view_response import canonical_numeric_text, parse_exact_json


MAX_HEIGHT = 2**64 - 1


def validate_schedule(values, observed=()):
    names = ("next_slot", "resume_slot", "retry_delay", "max_retries", "interval")
    initial, resume, delay, retries, interval = (
        int(canonical_numeric_text(value, "Int", name)) for name, value in zip(names, values, strict=True)
    )
    if min(initial, resume, delay, retries) < 0 or interval <= 0:
        raise ValueError("job settings must be nonnegative with a positive cron interval")
    # The runner waits for each commit, including the target height before
    # dispatch. For steps still to come, use their earliest possible block.
    slots = iter(observed)

    def slot(name, minimum):
        actual = int(canonical_numeric_text(next(slots, str(minimum)), "Int", name))
        if actual < minimum:
            raise ValueError(f"{name} slot must be at least {minimum}, got {actual}")
        return actual

    first = slot("initial dispatch", max(5, initial + 1))  # four setup writes
    resumed = slot("resume", max(first + 2, resume + 1))  # pause, then resume
    ready = slot("retry", resumed + 1 + delay)
    last = slot("retry dispatch", ready + 1)
    following = slot("next cron", last + 1 + interval)
    if following > MAX_HEIGHT:
        raise ValueError("retry and cron slots cannot fit in the block height range")


def validate_evidence(report):
    # All ten submissions are separate, including the two dispatches.
    hashes = report["tx_hashes"]
    submitted = [value.lower() for value in hashes.values() if isinstance(value, str)]
    for step in ("enqueue", "configure", "assign_executor", "configure_cron", "dispatch",
                 "pause", "resume", "retry", "retry_dispatch", "complete_run"):
        tx = hashes["automation_" + step]
        if (not isinstance(tx, str) or len(tx) != 64 or tx == "0" * 64
                or any(c not in "0123456789abcdefABCDEF" for c in tx) or submitted.count(tx.lower()) != 1):
            raise ValueError(f"missing or reused automation transaction for {step}")

    views = report["view_results"]
    timeline = views["automation_schedule"]
    job = views["automation_mirror_job"]
    expected = report["expectations"]
    config = [timeline[k] for k in ("next_slot", "resume_slot", "retry_delay", "max_retries")]
    config.append(expected["expected_automation_cron_interval_slots"])
    first, resumed, ready = (timeline[k] for k in ("initial_run", "resumed", "retry_ready"))
    last = expected["expected_automation_retry_run_slot"]
    following = expected["expected_automation_next_slot"]
    count = expected["expected_automation_run_count"]
    if not isinstance(job, list) or not all(type(n) is int for n in
                                            [*config, first, resumed, ready, last, following, count, *job]):
        raise ValueError("automation schedule and job fields must be integers")
    validate_schedule(map(str, config), map(str, (first, resumed, ready, last, following)))
    _, _, delay, retries, interval = config
    if count != 2 or job != [1, 1, 123456, 1, 0, following, interval, retries, delay, last, count]:
        raise ValueError("expected two dispatches and a requeued recurring job with its retry count reset")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--settings", nargs="+")
    mode.add_argument("--evidence", action="store_true")
    args = parser.parse_args()
    try:
        if args.evidence:
            validate_evidence(parse_exact_json(sys.stdin.read()))
        else:
            if not 5 <= len(args.settings) <= 10:
                parser.error("expected five settings and up to five observed slots")
            validate_schedule(args.settings[:5], args.settings[5:])
    except (KeyError, TypeError, ValueError, AttributeError) as error:
        sys.exit(f"invalid automation smoke: {error}")


if __name__ == "__main__":
    main()
