# SPDX-License-Identifier: Apache-2.0
"""Supplemental claims about the selected TWAMM order on each direct payment path."""

SCHEDULE = "schedule_twamm"
CANCEL = "cancel_twamm"
STALE = "remove_stale_twamm"
CLAIM = "claim_twamm"
PRESENT = "TwammOrderOwner.contains(order_id)"
CUSTODY = "HookManagerCustodyAccount"
OWNER = f"TwammOrderOwner.get(order_id).unwrap_or({CUSTODY})"
ACTOR = "context::authority()"


def read(name: str) -> str:
    return f"TwammOrder{name}.get(order_id).unwrap_or(0)"


def stable(term: str) -> str:
    return f"{term} == old({term})"


QUIET = ("set_nested_transfer_permission", "configure_hook_policy", "configure_trigger_twamm",
         "configure_twamm_limits", "enter_withdrawal_only", "exit_withdrawal_only",
         "place_limit_order", "record_execution")
CONFIG = " && ".join(map(stable, (CUSTODY, "HookManagerBaseAsset", "HookManagerQuoteAsset")))
FIELDS = ("InputIsBase", "TotalIn", "MinTotalOut", "RemainingIn", "ExecutedIn", "ExecutedOut",
          "ClaimedOut", "Status", "SkipStreak")
ROW = " && ".join(stable(term.replace("order_id", "other"))
                  for term in [*map(read, FIELDS), PRESENT, OWNER])
ALL_ROWS = f"forall(Name other: {ROW})"
OTHERS = f"forall(Name other: implies(other != order_id, {ROW}))"


def additions() -> dict[str, list[str]]:
    side = read("InputIsBase")
    status = read("Status")
    booked = " && ".join(stable(read(field)) for field in
                         ("InputIsBase", "TotalIn", "MinTotalOut", "ExecutedIn", "ExecutedOut"))
    common = [f"old({PRESENT}) && {PRESENT} && {stable(OWNER)}",
              CONFIG, booked, f"{side} == 0 || {side} == 1",
              f"implies(result > 0, {OWNER} != {CUSTODY})"]
    close = [*common, "result >= 0", stable(read("ClaimedOut")), OTHERS]
    return {
        SCHEDULE: [
            f"!(old({PRESENT})) && {PRESENT}",
            f"total_in > 0 && {ACTOR} != {CUSTODY}",
            f"({side} == 0 || {side} == 1) && {side} == input_is_base",
            f"{read('TotalIn')} == total_in && {read('MinTotalOut')} == min_total_out",
            f"{read('ExecutedIn')} == 0 && {read('ExecutedOut')} == 0 && {read('ClaimedOut')} == 0",
            CONFIG, OTHERS,
        ],
        CANCEL: close,
        STALE: close,
        CLAIM: [
            *common,
            f"{OWNER} == {ACTOR}",
            f"{status} >= 3 && {status} <= 5 && {stable(status)}",
            stable(read("RemainingIn")), OTHERS,
        ],
    }
