# SPDX-License-Identifier: Apache-2.0
"""Bind TWAMM slot allocation, release and stale-ID guards to the hook manager.

The tick checker pins the occupied-slot lookup and quote/fill paths, and
checks the refund helpers. Assume authenticated authority and ordinary
atomic calls, including any escrow or router writes outside this model.
"""
import re
from string import Template

import check_twamm_tick as tick
from contract_projection import reviewed_tokens
from check_asset_access import declarations
from verify_contract_proofs import ROOT, permission_tokens as tokens

CONTRACT = tick.CONTRACT
MODEL = ROOT / "formal/SoraSwap/TwammSlots.lean"


def project(source: str) -> str:
    words = reviewed_tokens(source)
    table = declarations(words)
    values = {}
    operators = {"==": "=", "!=": "≠", ">": ">", ">=": "≥", "<": "<", "<=": "≤",
                 "-": "-", "+": "+"}

    def require(scope, fragment, label):
        part = tokens(fragment)
        hits = [i for i, w in enumerate(scope) if w == part[0] and scope[i:i+len(part)] == part]
        if len(hits) != 1:
            raise ValueError(f"review slot control in {label}")

    def match(name, expected, actual):
        if len(expected) != len(actual):
            raise ValueError(f"unexpected slot helper shape in {name}")
        for wanted, word in zip(expected, actual, strict=True):
            if wanted.startswith("SLOT_"):
                key = wanted[5:]
                if key in ("capacity", "active", "finished", "expired", "cancelled"):
                    value = word if re.fullmatch(r"[0-9]+", word) else None
                else:
                    value = operators.get(word)
                if value is None or values.setdefault(key, value) != value:
                    raise ValueError(f"unexpected {key} in {name}")
            elif word != wanted:
                raise ValueError(f"unexpected {word} in {name}, expected {wanted}")

    # Every map writer and every call of a slot-mutating helper must
    # occur on one of the reviewed paths, including terminal fills.
    for name, ty, count in (
        ("TwammSlotOccupied", "StateMap<int, int>", 6),
        ("TwammOrderBySlot", "StateMap<int, Name>", 3),
        ("TwammOrderSlot", "StateMap<Name, int>", 3),
        ("TwammOrderOwner", "StateMap<Name, AccountId>", 7),
        ("TwammOrderStatus", "StateMap<Name, int>", 7),
        ("TwammActiveOrderCount", "int", 10),
    ):
        require(words, f"state {ty} {name};", name)
        if words.count(name) != count:
            raise ValueError(f"unreviewed access to {name}")
    require(words, "trigger soraswap_twamm_tick -> native_twamm_tick", "trigger binding")
    for name, count in (
        ("allocate_slot", 2), ("release_slot", 3), ("close_twamm_order", 3),
        ("schedule_twamm", 1), ("cancel_twamm", 1), ("remove_stale_twamm", 1), ("native_twamm_tick", 2),
    ):
        if words.count(name) != count:
            raise ValueError(f"unreviewed call to {name}")

    init = table["hajimari"][2]
    require(init, "TwammActiveOrderCount = 0;", "hajimari")
    if "{" in init or "return" in init:
        raise ValueError("conditional slot initialization")
    for name, fragment in (
        ("twamm_order_state", "let exists = TwammOrderOwner.contains(order_id) ? 1 : 0;"),
        ("twamm_order_state", "TwammOrderStatus.get(order_id).unwrap_or(0)"),
        ("twamm_trigger_state", "TwammNextSlotCursor, TwammActiveOrderCount, TwammLastTickSlot,"),
    ):
        if table[name][:2] != ("view", "anyone"):
            raise ValueError(f"unreviewed slot view {name}")
        require(table[name][2], fragment, name)

    for snippet in FUNCTIONS.split("\n\n"):
        expected = tokens(snippet.replace("E::", "DlmmHookManagerError::"))
        offset = expected.index("fn")
        name = expected[offset+1]
        role = ("kotoage", "assetOps") if offset else ("private", "initializer")
        if table.get(name, ())[:2] != role:
            raise ValueError(f"unexpected role for {name}")
        start = next(i for i, w in enumerate(words) if w == "fn" and words[i+1] == name) - offset
        match(name, expected, words[start:words.index("{", start)] + ["{"] + table[name][2] + ["}"])

    # Reuse the full candidate, fill and refund body checks. Also require
    # the reviewed visibility and bind the terminal status codes to Lean.
    for name in ("assert_order_exists", "assert_order_owner", "record_twamm_fill",
                 "settle_twamm_slice", "close_twamm_order"):
        if table.get(name, ())[:2] != ("private", "initializer"):
            raise ValueError(f"unreviewed slot mutator {name}")
    if table.get("cancel_twamm", ())[:2] != ("kotoage", "assetOps"):
        raise ValueError("changed TWAMM cancellation role")
    tick.project(source)
    for name, marker, pattern in (
        ("cancel_twamm", "status", "status: SLOT_cancelled)"),
        ("remove_stale_twamm", "status", "status: SLOT_expired)"),
        ("remove_stale_twamm", "TwammOrderSkipStreak",
         "TwammOrderSkipStreak.get(order_id).unwrap_or(0) SLOT_stale TwammMaxConsecutiveSkips"),
        ("close_twamm_order", "TwammOrderStatus", "TwammOrderStatus.get(order_id).unwrap_or(0) == SLOT_active"),
        ("record_twamm_fill", "TwammOrderStatus", "TwammOrderStatus[order_id] = SLOT_finished;"),
    ):
        actual = table[name][2]
        pos = actual.index(marker)
        part = tokens(pattern)
        match(name, part, actual[pos:pos+len(part)])
    return PROJECTION.substitute(values)


FUNCTIONS = """fn allocate_slot(Name order_id) -> int {
    require(TwammActiveOrderCount SLOT_space SLOT_capacity, E::ActiveOrderLimit); var chosen = 0;
    for offset in range(SLOT_capacity) {
        if TwammSlotOccupied.get(offset + 1).unwrap_or(0) == 0 {
            chosen = offset + 1; break;
        }
    }
    require(chosen SLOT_chosen 0, E::SlotIndexCorrupt); TwammSlotOccupied[chosen] = 1;
    TwammOrderBySlot[chosen] = order_id; TwammOrderSlot[order_id] = chosen;
    TwammActiveOrderCount = TwammActiveOrderCount SLOT_increment 1; return chosen;
}

fn release_slot(Name order_id) {
    let slot = TwammOrderSlot.get(order_id).unwrap_or(0);
    require(slot >= 1 && slot SLOT_max SLOT_capacity, E::SlotIndexCorrupt);
    require(TwammSlotOccupied.get(slot).unwrap_or(0) == 1, E::SlotIndexCorrupt,);
    require(TwammActiveOrderCount SLOT_nonzero 0, E::SlotIndexCorrupt); TwammSlotOccupied[slot] = 0;
    TwammActiveOrderCount = TwammActiveOrderCount SLOT_decrement 1;
}

kotoage fn schedule_twamm(Name order_id, quantity total_in, quantity slice_in, int input_is_base, quantity
    min_total_out, int start_slot, int interval_slots,) authorize(AssetOps) {
    require(HookManagerWithdrawalOnly == 0, E::WithdrawalOnly);
    require(!TwammOrderOwner.contains(order_id), E::OrderExists);
    require(total_in > zero_quantity(), E::InvalidAmount);
    require(slice_in > zero_quantity() && slice_in <= total_in, E::InvalidAmount,);
    require(min_total_out >= zero_quantity(), E::InvalidMinimum);
    require(input_is_base == 0 || input_is_base == 1, E::InvalidDirection);
    let current_slot = context::block_height();
    require(start_slot >= current_slot && start_slot - current_slot <= TwammMaxWaitSlots, E::InvalidStartSlot,);
    require(interval_slots > 0 && interval_slots <= TwammMaxWaitSlots, E::InvalidInterval,);
    allocate_slot(order_id: order_id);
    assert_valid_slices(total_in: total_in, slice_in: slice_in, input_is_base: input_is_base);
    move_asset_if_needed(source: context::authority(), destination: HookManagerCustodyAccount, asset:
        input_asset(input_is_base: input_is_base), amount: total_in,);
    TwammOrderOwner[order_id] = context::authority(); TwammOrderInputIsBase[order_id] = input_is_base;
    TwammOrderTotalIn[order_id] = total_in; TwammOrderSliceIn[order_id] = slice_in;
    TwammOrderMinTotalOut[order_id] = min_total_out; TwammOrderRemainingIn[order_id] = total_in;
    TwammOrderExecutedIn[order_id] = zero_quantity(); TwammOrderExecutedOut[order_id] = zero_quantity();
    TwammOrderClaimedOut[order_id] = zero_quantity(); TwammOrderNextSlot[order_id] = start_slot;
    TwammOrderIntervalSlots[order_id] = interval_slots; TwammOrderStatus[order_id] = SLOT_active;
    TwammOrderSkipStreak[order_id] = 0; TwammOrderSuspect[order_id] = 0;
}"""


PROJECTION = Template("""namespace Projection

def capacity : Nat := $capacity
def slots := List.range' 1 capacity

structure Book where
  count : Nat
  occupied : Nat → Bool
  bySlot : Nat → Option Nat
  slot : Nat → Nat
  owner : Nat → Option Nat
  status : Nat → Nat

def empty : Book := ⟨0, fun _ => false, fun _ => none, fun _ => 0, fun _ => none, fun _ => 0⟩

def lookup (b : Book) (i : Nat) := if b.occupied i then b.bySlot i else none

def vacancy (b : Book) := (slots.find? fun i => !b.occupied i).getD 0

def occupy (b : Book) (i id : Nat) : Book :=
  { b with
    occupied := fun j => if j = i then true else b.occupied j
    bySlot := fun j => if j = i then some id else b.bySlot j
    slot := fun x => if x = id then i else b.slot x
    count := b.count $increment 1 }

def allocate (b : Book) (id : Nat) : Option (Book × Nat) :=
  if b.count $space capacity then
    let i := vacancy b
    if i $chosen 0 then some (occupy b i id, i) else none
  else none

def release (b : Book) (id : Nat) : Option Book :=
  let i := b.slot id
  if 1 ≤ i ∧ i $max capacity ∧ b.occupied i ∧ b.count $nonzero 0 then
    some { b with
      occupied := fun j => if j = i then false else b.occupied j
      count := b.count $decrement 1 }
  else none

def schedule (b : Book) (id owner : Nat) : Option Book :=
  if b.owner id = none then
    (allocate b id).map fun (next, _) =>
      { next with
        owner := fun x => if x = id then some owner else next.owner x
        status := fun x => if x = id then $active else next.status x }
  else none

def retire (b : Book) (id code : Nat) :=
  release { b with status := fun x => if x = id then code else b.status x } id

def close (b : Book) (id code : Nat) :=
  if b.status id = $active then retire b id code else none

inductive Action where
  | place (id owner : Nat)
  | cancel (id caller : Nat)
  | stale (id skips maximum : Nat)
  | fill (i : Nat) (exhausted : Bool)

def step (b : Book) : Action → Option Book
  | .place id owner => schedule b id owner
  | .cancel id caller => if b.owner id = some caller then close b id $cancelled else none
  | .stale id skips maximum =>
    if b.owner id ≠ none ∧ skips $stale maximum then close b id $expired else none
  | .fill i exhausted => (lookup b i).bind fun id =>
    if exhausted then retire b id $finished else some b

def commit (b : Book) (a : Action) (success : Bool) :=
  if success then (step b a).getD b else b

def run (b : Book) : List (Action × Bool) → Book
  | [] => b
  | (a, ok) :: rest => run (commit b a ok) rest

end Projection""")


def check(source: str, model: str):
    lean = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    if (lean.count("namespace Projection") != 1 or '"' in lean or "/-" in lean or "-/" in lean
            or "\n" + project(source) + "\n" not in lean):
        raise ValueError("review TWAMM slot projection against TwammSlots.lean")


if __name__ == "__main__":
    check(CONTRACT.read_text(), MODEL.read_text())
    print("TWAMM allocation, release and slot reuse guards match the Lean projection")
