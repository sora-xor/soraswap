"""Bind option entry, guard transitions and premium calculations to Lean."""
import re
from string import Template

import check_options_exercise as exercise

CONTRACT = exercise.CONTRACT
MODEL = exercise.MODEL.with_name("OptionsPurchase.lean")
FIELDS = {
    "AccountId": "AutomationExecutor",
    "int": "WithdrawalOnly AutomationBacklogCap AutomationBacklog AutomationSafeMode",
    "StateMap<int, quantity>": "SeriesMaxNotional",
    "StateMap<int, int>": (
        "SeriesPremiumBps SeriesUtilisationBps SeriesBumpActivateBps SeriesBumpDeactivateBps "
        "SeriesBumpActive SeriesPauseThresholdBps SeriesBumpPercentBps"
    ),
}


def check(source, model):
    # The exercise and custody projections check bps_amount, settlement
    # scale, registration, the two callers and the entire buy_position body.
    exercise.check(source, exercise.MODEL.read_text())
    covered = {"hajimari", "sync_series", "buy_position", "close_position"}
    mutators = {"update_utilisation", "configure_utilisation_guard", "enter_withdrawal_only",
                "exit_withdrawal_only", "heartbeat", "sync_automation"}
    values = exercise.review(source, FIELDS, HELPERS, covered, mutators)
    lean = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    if any(x in lean for x in ('"', '/-', '-/')) or lean.count("namespace Projection") != 1:
        raise ValueError("review literals, comments or projection namespace")
    if "\n" + PROJECTION.substitute(values) + "\n" not in lean:
        raise ValueError("review the OptionsPurchase projection")


HELPERS = """fn assert_owner_or_guardian() {
    if F.Owner == caller() { return; }
    require(F.Guardian == caller(), E::GuardianMismatch);
}

fn assert_risk_on() {
    require(F.WithdrawalOnly == 0, E::WithdrawalOnly);
    require(F.AutomationSafeMode == 0, E::AutomationUnsafe);
    require(F.AutomationBacklog SLOT_allowed F.AutomationBacklogCap, E::AutomationUnsafe,);
}

fn assert_series_open(int series_id) {
    assert_series_exists(series_id: series_id);
    require(F.SeriesStatus.get(series_id).unwrap_or(0) SLOT_status 1, E::SeriesInactive,);
    require(height() SLOT_early F.SeriesExpirySlot.get(series_id).unwrap_or(0), E::SeriesExpired,);
}

fn utilisation_bps(int series_id, quantity next_open_notional) -> int {
    let maximum = F.SeriesMaxNotional.get(series_id).unwrap_or(zero_quantity());
    require(maximum > zero_quantity(), E::InvalidNotional);
    let ratio = next_open_notional.ratio_round(divisor: maximum, scale: 12, mode: Rounding::ceil,);
    return decimal::to_int_round(value: ratio * 10_000, mode: Rounding::ceil);
}

fn update_utilisation(int _ series_id, int _ utilisation) {
    F.SeriesUtilisationBps[series_id] = utilisation;
    let activate = F.SeriesBumpActivateBps.get(series_id).unwrap_or(0);
    let deactivate = F.SeriesBumpDeactivateBps.get(series_id).unwrap_or(0);
    if activate SLOT_enabled 0 && utilisation SLOT_start activate {
        F.SeriesBumpActive[series_id] = 1;
    } else if activate == 0 || utilisation SLOT_end deactivate {
        F.SeriesBumpActive[series_id] = 0;
    }
}

fn required_premium(int series_id, quantity notional) -> quantity {
    let base = bps_amount(amount: notional, bps: F.SeriesPremiumBps.get(series_id).unwrap_or(0),);
    if F.SeriesBumpActive.get(series_id).unwrap_or(0) == 1 {
        return base SLOT_add bps_amount(amount: base, bps: F.SeriesBumpPercentBps.get(series_id).unwrap_or(0),);
    }
    return base;
}

kotoage fn enter_withdrawal_only() authorize(Admin) {
    assert_owner_or_guardian();
    F.WithdrawalOnly = 1;
}

kotoage fn exit_withdrawal_only() authorize(Admin) {
    assert_owner();
    F.WithdrawalOnly = 0;
}

kotoage fn sync_automation(AccountId executor, int job_id, int cadence_slots,
    int backlog_cap, int safe_mode,) authorize(Admin) {
    assert_owner();
    require(job_id >= 0, E::InvalidJobId);
    require(cadence_slots >= 0, E::InvalidCadence);
    require(backlog_cap >= 0, E::InvalidBacklogCap);
    require(safe_mode == 0 || safe_mode == 1, E::InvalidSafeMode);
    require(F.AutomationBacklog <= backlog_cap, E::InvalidBacklog);
    F.AutomationExecutor = executor;
    F.AutomationJobId = job_id;
    F.AutomationCadence = cadence_slots;
    F.AutomationBacklogCap = backlog_cap;
    F.AutomationSafeMode = safe_mode;
}

kotoage fn heartbeat(int current_backlog, int safe_mode) authorize(Entry) {
    require(caller() == F.Owner || caller() == F.AutomationExecutor, E::OwnerMismatch,);
    require(current_backlog >= 0 && current_backlog <= F.AutomationBacklogCap, E::InvalidBacklog,);
    require(safe_mode == 0 || safe_mode == 1, E::InvalidSafeMode);
    F.AutomationBacklog = current_backlog;
    F.AutomationSafeMode = safe_mode;
}

kotoage fn configure_utilisation_guard(int series_id, int bump_activate_bps, int bump_deactivate_bps,
    int pause_threshold_bps, int bump_percent_bps,) authorize(Admin) {
    assert_owner();
    assert_series_exists(series_id: series_id);
    require(bump_activate_bps >= 0 && bump_activate_bps <= 10_000
        && bump_deactivate_bps >= 0 && bump_deactivate_bps <= bump_activate_bps
        && pause_threshold_bps >= bump_activate_bps && pause_threshold_bps <= 10_000
        && bump_percent_bps >= 0 && bump_percent_bps <= 10_000, E::InvalidGuard,);
    F.SeriesBumpActivateBps[series_id] = bump_activate_bps;
    F.SeriesBumpDeactivateBps[series_id] = bump_deactivate_bps;
    F.SeriesPauseThresholdBps[series_id] = pause_threshold_bps;
    F.SeriesBumpPercentBps[series_id] = bump_percent_bps;
    update_utilisation(series_id, F.SeriesUtilisationBps.get(series_id).unwrap_or(0));
}"""


PROJECTION = Template('''namespace Projection

structure Guard where
  activate : Nat
  deactivate : Nat
  pause : Nat
  bump : Nat

structure Series where
  kind : Nat
  status : Nat
  expiry : Nat
  maximum : Nat
  rate : Nat
  multiplier : Nat
  tick : Nat
  guard : Guard
  active : Bool

structure Context where
  assetOps : Bool
  registered : Bool
  withdrawalOnly : Bool
  safeMode : Bool
  backlog : Nat
  cap : Nat
  now : Nat
  position : Nat

def amount (q bps tick : Nat) := down (q * bps) 10000 tick

def utilisation (total maximum : Nat) :=
  up (up (total * 1000000000000) maximum * 10000) 1000000000000

def update (g : Guard) (active : Bool) (u : Nat) : Bool :=
  if g.activate $enabled 0 ∧ u $start g.activate then true
  else if g.activate = 0 ∨ u $end g.deactivate then false
  else active

def premium (s : Series) (q : Nat) :=
  let base := amount q s.rate s.tick
  if s.active then base $add amount base s.guard.bump s.tick else base

def collateral (s : Series) (q : Nat) := amount q s.multiplier s.tick

def allowed (ctx : Context) (s : Series) (expected current q : Nat) : Bool :=
  let total := current + q
  decide (ctx.assetOps ∧ ctx.registered ∧ (expected = 1 ∨ expected = 2) ∧
    ¬ctx.withdrawalOnly ∧ ¬ctx.safeMode ∧ ctx.backlog $allowed ctx.cap ∧
    s.status $status 1 ∧ ctx.now $early s.expiry ∧ s.kind = expected ∧ 0 < q ∧
    total ≤ s.maximum ∧ 0 < s.maximum ∧ utilisation total s.maximum ≤ s.guard.pause ∧
    0 < ctx.position ∧ ctx.position < 1000000000 ∧
    0 < premium s q ∧ q ≤ collateral s q)

def purchase (c : Config n) (auth : Ledger.Admit n) (f : Factory n m p) (who : Fin n)
    (i : Fin m) (key : Fin p) (ctx : Context) (s : Series) (expected q : Nat) :
    Option (Factory n m p × Bool) := do
  let current := (f.book.seats i).notional
  guard (allowed ctx s expected current q)
  let result ← execute c auth f who (.buy i key q (premium s q) (collateral s q))
  return (result, update s.guard s.active (utilisation (current + q) s.maximum))

end Projection''')


if __name__ == "__main__":
    check(CONTRACT.read_text(), MODEL.read_text())
    print("Options entry, risk controls, premiums and utilisation match the Lean projection")
