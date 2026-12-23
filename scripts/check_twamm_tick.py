# SPDX-License-Identifier: Apache-2.0
"""Check native TWAMM scan and result selection against their Lean projection.

Only the reviewed control flow is supported. The two other TWAMM checks
cover allocation, closure, swap arguments, quote comparison and fill effects.
This projection treats venue status and each observed quote as inputs.
"""
import re
from string import Template

import check_asset_refunds as refunds
from contract_projection import reviewed_tokens
from check_asset_access import declarations
from verify_contract_proofs import ROOT, permission_tokens as tokens

CONTRACT = refunds.HOOK
MODEL = ROOT / "formal/SoraSwap/TwammTick.lean"


def project(source: str) -> str:
    words = reviewed_tokens(source)
    functions = declarations(words)
    if functions["native_twamm_tick"][:2] != ("kotoage", "assetOps"):
        raise ValueError("review TWAMM tick authority")
    # The helper checks include settle_twamm_slice and record_twamm_fill.
    refunds.extract(source, refunds.OPTIONS.read_text())
    for name, count in {
        "TwammOrderNextSlot": 5, "TwammOrderIntervalSlots": 4, "TwammOrderSuspect": 7,
        "TwammNextSlotCursor": 5, "TwammCadenceSlots": 5, "TwammMaxOrdersPerTick": 5,
        "TwammTriggerEnabled": 5, "TwammLastTickProcessed": 5, "TwammLastTickSlot": 8,
        "TwammMinSliceBase": 5, "TwammMinSliceQuote": 5, "settle_twamm_slice": 2,
        "record_twamm_fill": 2, "record_twamm_skip": 4, "twamm_venue_open": 2,
    }.items():
        if words.count(name) != count:
            raise ValueError(f"review TWAMM reference count for {name}")

    def body(name, expected):
        if functions[name][2] != tokens(expected):
            raise ValueError(f"review TWAMM control flow in {name}")

    body("configure_trigger_twamm", """
        assert_owner();
        require(cadence_slots > 0, DlmmHookManagerError::InvalidCadence);
        require(max_orders_per_tick > 0 && max_orders_per_tick <= 16,
                DlmmHookManagerError::InvalidMaxOrders,);
        require(enabled == 0 || enabled == 1, DlmmHookManagerError::InvalidEnabled);
        TwammCadenceSlots = cadence_slots;
        TwammMaxOrdersPerTick = max_orders_per_tick;
        TwammTriggerEnabled = enabled;
        TwammLastTickSlot = context::block_height();
        ledger::trigger::set_enabled(trigger: Name::parse("soraswap_twamm_tick"),
                                     enabled: enabled == 1,);""")
    body("exit_withdrawal_only", """
        assert_owner(); HookManagerWithdrawalOnly = 0;
        TwammLastTickSlot = context::block_height();""")
    body("twamm_venue_open", """
        let config = DlmmRouter::at(address: HookManagerRouterContract).router_config();
        return config.5 == 0 && config.0 == HookManagerBaseAsset && config.1 == HookManagerQuoteAsset;""")
    body("twamm_min_slice", """
        if input_is_base == 1 { return TwammMinSliceBase; }
        return TwammMinSliceQuote;""")
    body("record_twamm_skip", """
        TwammOrderSkipStreak[order_id] = TwammOrderSkipStreak.get(order_id).unwrap_or(0) + 1;""")
    tick = functions["native_twamm_tick"][2]
    if tick.count("range") != 1:
        raise ValueError("review TWAMM loop count")
    capacity = tick[tick.index("range") + 2]
    if capacity != "64":
        raise ValueError("review TWAMM capacity against slot and order limits")
    body("native_twamm_tick", """
        if HookManagerInitialized == 0 || HookManagerWithdrawalOnly == 1 || TwammTriggerEnabled == 0 {
            return;
        }
        let current_slot = context::block_height();
        let due_slot = TwammLastTickSlot + TwammCadenceSlots;
        if current_slot < due_slot { return; }
        let marking = current_slot > due_slot;
        let live = TwammActiveOrderCount;
        if live == 0 {
            TwammLastTickSlot = current_slot;
            TwammLastTickProcessed = 0;
            return;
        }
        let first = TwammNextSlotCursor;
        let most = TwammMaxOrdersPerTick;
        var seen = 0; var handled = 0; var executed = 0; var venue = 0; var cursor = first;
        for offset in range(CAP) {
            if handled >= most { break; }
            let slot = (first - 1 + offset) % CAP + 1;
            if TwammSlotOccupied.get(slot).unwrap_or(0) == 1 {
                let order_id = TwammOrderBySlot.get(slot).expect(DlmmHookManagerError::SlotIndexCorrupt);
                if due_slot >= TwammOrderNextSlot.get(order_id).unwrap_or(0) {
                    let amount_in = twamm_slice_amount(order_id: order_id);
                    let input_is_base = TwammOrderInputIsBase.get(order_id).unwrap_or(0);
                    let routable = amount_in >= twamm_min_slice(input_is_base: input_is_base);
                    let alone = routable && TwammOrderSuspect.get(order_id).unwrap_or(0) == 1;
                    if alone && handled > 0 { break; }
                    if !routable {
                        record_twamm_skip(order_id: order_id);
                    } else if marking {
                        TwammOrderSuspect[order_id] = 1;
                        record_twamm_skip(order_id: order_id);
                    } else {
                        if venue == 0 { venue = twamm_venue_open() ? 1 : 2; }
                        if venue == 2 { break; }
                        executed = executed + settle_twamm_slice(order_id: order_id,
                            amount_in: amount_in, input_is_base: input_is_base,
                            current_slot: current_slot,);
                    }
                    handled = handled + 1;
                    cursor = slot % CAP + 1;
                    if alone { break; }
                }
                seen = seen + 1;
                if seen >= live { break; }
            }
        }
        TwammNextSlotCursor = cursor;
        TwammLastTickSlot = current_slot;
        TwammLastTickProcessed = executed;""".replace("CAP", capacity))
    return PROJECTION.substitute(capacity=capacity)


def check(source: str, model: str):
    lean = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    if (lean.count("namespace Projection") != 1 or '"' in lean or "/-" in lean or "-/" in lean
            or "\n" + project(source) + "\n" not in lean):
        raise ValueError("review native TWAMM selection against TwammTick.lean")


PROJECTION = Template("""namespace Projection

structure Book where
  initialized : Bool
  withdrawal : Bool
  enabled : Bool
  last : Nat
  cadence : Nat
  first : Nat
  most : Nat
  live : Nat
  slot : Nat → Option Nat
  order : Nat → Order
  state : Nat → State
  minimum : Nat → Nat
  venue : Bool
  quoted : Nat → Nat

structure Pick where
  slot : Nat
  id : Nat
  deriving DecidableEq

def due (b : Book) := b.last + b.cadence

def ready (b : Book) (now : Nat) :=
  b.initialized && !b.withdrawal && b.enabled && decide (due b ≤ now)

def rotation (first : Nat) :=
  (List.range $capacity).map fun offset => (first - 1 + offset) % $capacity + 1

def sized (b : Book) (id : Nat) :=
  decide (b.minimum id ≤ amount (b.order id) (b.state id))

def alone (b : Book) (id : Nat) := sized b id && (b.state id).suspect

def scan (b : Book) (canVisit : Bool) :
    List Nat → Nat → Nat → Bool → List Pick
  | [], _, _, _ => []
  | _ :: _, 0, _, _ => []
  | _ :: _, _+1, 0, _ => []
  | slot :: rest, cap+1, live+1, fresh =>
    match b.slot slot with
    | none => scan b canVisit rest (cap+1) (live+1) fresh
    | some id =>
      if due b < (b.state id).nextSlot then scan b canVisit rest (cap+1) live fresh
      else if (alone b id && !fresh) || (sized b id && !canVisit) then []
      else if alone b id then [⟨slot, id⟩]
      else ⟨slot, id⟩ :: scan b canVisit rest cap live false

def batch (b : Book) (now : Nat) :=
  if ready b now then
    scan b (decide (due b < now) || b.venue) (rotation b.first) b.most b.live true
  else []

inductive Action where
  | small | mark | miss | swap
  deriving DecidableEq

def action (b : Book) (now id : Nat) :=
  if !sized b id then Action.small
  else if due b < now then Action.mark
  else if b.quoted id < required (b.order id) (b.state id) then Action.miss
  else Action.swap

def skipped (b : Book) (now id : Nat) :=
  let s := b.state id
  { s with
    skips := s.skips + 1
    suspect := match action b now id with
      | .small => s.suspect
      | .mark => true
      | _ => false }

def cursor (b : Book) (now : Nat) :=
  match (batch b now).getLast? with
  | none => b.first
  | some p => p.slot % $capacity + 1

def processed (b : Book) (now : Nat) :=
  ((batch b now).filter fun p => decide (action b now p.id = .swap)).length

def report (b : Book) (now previous : Nat) :=
  if ready b now then (now, cursor b now, processed b now)
  else (b.last, b.first, previous)

end Projection""")


if __name__ == "__main__":
    check(CONTRACT.read_text(), MODEL.read_text())
    print("TWAMM tick guards, circular scan, suspect isolation, recovery and routing match the Lean projection")
