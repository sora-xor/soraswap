"""Check active-epoch histories with independent absolute index and ledger accounting."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_auction_book as proof
from lean_test_support import build_lean_modules


def lean(program):
    build_lean_modules("SoraSwap.AuctionBook")
    preamble = """
import SoraSwap.AuctionBook
open SoraSwap SoraSwap.AuctionSettlement SoraSwap.AuctionSettlement.Projection
open SoraSwap.AuctionClose SoraSwap.AuctionClose.Projection
open SoraSwap.AuctionBook SoraSwap.AuctionBook.Projection
def pool : Pool 3 := ⟨0, 1, 2, by decide⟩
def funds (x : Nat) := if x = 1 then 11 else 13
def init : Ledger.State 3 :=
  ⟨fun _ => .closed, fun x => 2000000 + funds x,
    fun x i => if i = 0 then funds x else 1000000⟩
def auth : Ledger.Admit 3 := fun _ _ => true
def fresh : Book 3 := ⟨[], fun _ => none, [], 0⟩
"""
    run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                         cwd=ROOT / "formal", input=preamble + program, text=True, capture_output=True)
    if run.returncode:
        raise AssertionError(run.stdout + run.stderr)
    return run.stdout


class AuctionBook(unittest.TestCase):
    def test_kernel_history_from_opening_to_last_payment(self):
        lean("""
def cfg : Config := ⟨5, 47, 100, 140, 2, ⟨1000000, 1000000, 1, none, none⟩, fun i => i == 3⟩
def go (c : Config) (caller : Fin 3 := 2) (paused : Bool := false) (status := 2) :=
  configure c 2 caller paused 4 status 100
example : go cfg 1 = none := rfl
example : go cfg 2 true = none := rfl
example : go cfg 2 false 1 = none := rfl
example : go {cfg with epoch := 4} = none := rfl
example : go {cfg with start := 99} = none := rfl
example : go {cfg with deadline := 100} = none := rfl
example : go {cfg with cap := 65} = none := rfl
example : go {cfg with cap := 0} = none := rfl
example : go {cfg with grid := ⟨1,65,1,none,none⟩} = none := rfl
example : go {cfg with grid := ⟨1,8,2,none,none⟩} = none := rfl
theorem start : Reachable pool cfg init fresh init :=
  .openEpoch (owner := 2) (caller := 2) (paused := false) (previous := 4) (status := 2) (now := 100) rfl
def x := (submit pool cfg auth init fresh 1 false 100 1 1 9 1000000).getD (fresh,init)
theorem one : Reachable pool cfg init x.1 x.2 :=
  .place (auth := auth) (caller := 1) (paused := false) (now := 100)
    (id := 1) (side := 1) (amount := 9) (limit := 1000000) start rfl
def y := (submit pool cfg auth x.2 x.1 2 false 101 2 2 6 1000000).getD (fresh,init)
theorem two : Reachable pool cfg init y.1 y.2 :=
  .place (auth := auth) (caller := 2) (paused := false) (now := 101)
    (id := 2) (side := 2) (amount := 6) (limit := 1000000) one rfl
def z := (cancel pool cfg auth y.2 y.1 1 102 1).getD (fresh,init)
theorem three : Reachable pool cfg init z.1 z.2 :=
  .revoke (auth := auth) (caller := 1) (now := 102) (id := 1) two rfl
def w := (submit pool cfg auth z.2 z.1 1 false 139 4 1 10 1000000).getD (fresh,init)
theorem four : Reachable pool cfg init w.1 w.2 :=
  .place (auth := auth) (caller := 1) (paused := false) (now := 139)
    (id := 4) (side := 1) (amount := 10) (limit := 1000000) three rfl
example : nextIndex cfg w.1 = 49 := rfl
example : w.1.rows.map Row.id = [4,2] := rfl
example : cancel pool cfg auth w.2 w.1 1 139 1 = none := rfl
def a : Slot := ⟨true, 10, 1000000, 1⟩
def b : Slot := ⟨false, 6, 1000000, 1⟩
def e : Epoch := ⟨2, 1000000, 6, 10, 6, none, none⟩
def ask := (settle auth w.2 e b [a] 2 2 0 1 2).getD (⟨0,0,0,0,0⟩, init)
def bid := (settle auth ask.2 e a [] 1 1 0 1 2).getD (⟨0,0,0,0,0⟩, init)
def paid (o : Slot) := {o with status := 3}
theorem first : History pool e w.2 (slots w.1) ask.2 [a, paid b] 1 :=
  .pay (l := [a]) (o := b) (after := []) (auth := auth) (r := ask.1)
    (caller := 2) (owner := 2) .init rfl
theorem both : History pool e w.2 (slots w.1) bid.2 [paid a, paid b] w.1.active :=
  .pay (l := []) (o := a) (after := [paid b]) (auth := auth) (r := bid.1)
    (caller := 1) (owner := 1) first rfl
example : bid.2.balance 1 0 = 11 ∧ bid.2.balance 2 0 = 13 ∧
    ∀ o ∈ [paid a, paid b], o.status ≠ 1 :=
  finished (e := e) (native := true) (now := 140) (time := 140) (disable := true) four rfl both
""")

    def test_absolute_indices_stack_tombstones_and_refunds(self):
        attempts = list(calls())
        lean_calls = ",\n".join("⟨" + ",".join(map(json.dumps, x)) + "⟩" for x in attempts)
        observed = json.loads(lean("""
def cfg : Config := ⟨5, 47, 100, 140, 64, ⟨900000,1100000,100000,some 26,some 27⟩, fun i => i == 3⟩
structure Call where
  place : Bool
  caller : Fin 3
  now : Nat
  id : Nat
  side : Nat
  amount : Nat
  limit : Nat
  paused : Bool
  allowed : Bool

def runBook (b : Book 3) (s : Ledger.State 3) : List Call → List (List (List Nat))
  | [] => []
  | x :: xs =>
    let grant : Ledger.Admit 3 := fun _ _ => x.allowed
    let out := if x.place then
        submit pool cfg grant s b x.caller x.paused x.now x.id x.side x.amount x.limit
      else cancel pool cfg grant s b x.caller x.now x.id
    let (next,t) := out.getD (b,s)
    let entry := match next.lookup x.id with
      | none => []
      | some (o,i) => [o.owner.val, o.slot.status, cfg.first + i]
    let bal := fun a => [t.balance a 0, t.balance a 1, t.balance a 2]
    let row := [[out.isSome.toNat, next.active, nextIndex cfg next],
      next.rows.map Row.id, (slots next).map Slot.status, next.free.map (cfg.first + ·),
      entry, bal 1, bal 2]
    row :: runBook next t xs
#eval runBook ((configure cfg 2 2 false 4 2 100).getD fresh) init [""" + lean_calls + "]"))
        expected = list(reference(attempts))
        self.assertEqual(max(row[0][1] for row in expected), 64)
        self.assertEqual(expected[-1][0], [1, 0, 111])
        self.assertEqual(expected[-1][-2:], [[11, 1000000, 1000000], [13, 1000000, 1000000]])
        for event, want, got in zip(attempts, expected, observed, strict=True):
            with self.subTest(call=event):
                self.assertEqual(got, want)

    def test_drift(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        for term, change in (
            ("state StateMap<Name, int> OrderSlot;", "state StateMap<Name, quantity> OrderSlot;"),
            ("EpochFirstOrderIndexById[epoch_id] = NextOrderIndex", "EpochFirstOrderIndexById[epoch_id] = 1"),
            ("max_orders <= 64", "max_orders <= 65"),
            ("EpochFreeSlotCount = 0;", "EpochFreeSlotCount = 1;"),
            ("assert_not_paused();", ""),
            ("side == 1 || side == 2", "side > 0"),
            ("amount > zero_quantity()", "amount >= zero_quantity()"),
            ("limit_tick - EpochLowerTick", "limit_tick + EpochLowerTick"),
            ("!OrderOwner.contains(order_id)", "!OrderStatus.contains(order_id)"),
            ("EpochOrderCount < EpochMaxOrders", "EpochOrderCount <= EpochMaxOrders"),
            ("current_slot >= EpochStartSlot", "current_slot > EpochStartSlot"),
            ("current_slot < EpochEndSlot", "current_slot <= EpochEndSlot"),
            ("? AuctionQuoteAsset : AuctionBaseAsset", "? AuctionBaseAsset : AuctionQuoteAsset"),
            ("if EpochFreeSlotCount > 0", "if EpochFreeSlotCount > 1"),
            ("EpochFreeSlotCount - 1", "EpochFreeSlotCount + 1"),
            ("NextOrderIndex = index + 1", "NextOrderIndex = index"),
            ("OrderByIndex[index] = order_id;", ""),
            ("OrderSlot[order_id] = index", "OrderSlot[order_id] = NextOrderIndex"),
            ("EpochOrderCount = EpochOrderCount + 1", "EpochOrderCount = 1"),
            ("cancel_order(Name order_id) authorize(AssetOps)", "cancel_order(Name order_id) authorize(Admin)"),
            ("epoch_status_for(order_epoch_value(order_id)) == 1", "true"),
            ("OrderStatus[order_id] = 2", "OrderStatus[order_id] = 1"),
            ("EpochFreeSlot[EpochFreeSlotCount]", "EpochFreeSlot[EpochOrderCount]"),
            ("EpochFreeSlotCount = EpochFreeSlotCount + 1", "EpochFreeSlotCount = 0"),
            ("EpochOrderCount = EpochOrderCount - 1", "EpochOrderCount = 0"),
            ("OrderQuoteRefund[order_id] = amount", "OrderQuoteRefund[order_id] = zero_quantity()"),
            ("destination: context::authority(),", "destination: AuctionOwner,"),
        ):
            with self.subTest(term=term):
                self.assertIn(term, source)
                with self.assertRaises(ValueError):
                    proof.check(source.replace(term, change), model)
        for term in ("previous < c.epoch", "c.cap ≤ 64", "b.rows ++ [o]", "b.rows.set i o",
                     "b.active - 1", "i :: b.free", "src ≠ dst", "o.amount * unit scale",
                     "c.reserved id = false", "b.active < c.cap", "o.owner = caller",
                     "release b i o", "Vacant b.rows i", "liveCount (slots b)", "p.quote p.vault) s (locked (slots b)"):
            with self.subTest(term=term):
                self.assertIn(term, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(term, "changed", 1))


def place(order_id, actor=1, now=100, side=1, amount=21, limit=1000000, paused=False, allowed=True):
    return True, actor, now, order_id, side, amount, limit, paused, allowed


def revoke(order_id, actor=1, now=138, allowed=True):
    # Pause gates submissions only.
    return False, actor, now, order_id, 0, 0, 0, True, allowed


def calls():
    yield place(3)
    yield place(9, paused=True)
    yield place(9, allowed=False)
    yield place(9, actor=0)
    yield place(9, now=99)
    yield place(9, now=140)
    yield place(9, amount=0)
    yield place(9, amount=100001)
    yield place(9, side=3)
    for invalid in (0, 800000, 950000, 1200000):
        yield place(9, limit=invalid)
    yield revoke(9)
    for i in range(64):
        yield place(10 + i, 1 + i % 2, 110, 1 + i % 2, 10 + i, (9 + i % 3) * 100000)
    yield place(99)  # at capacity
    yield revoke(10, actor=2)
    yield revoke(10, allowed=False)
    yield revoke(10, now=140)
    removed = [10, 39, 57]
    for i in removed:
        yield revoke(i, 1 + i % 2)
    yield revoke(10)
    yield place(10, now=139)
    yield place(20, now=139)
    for i in (81, 82, 83):
        yield place(i, actor=2, now=139, side=2)
    yield revoke(10, now=139)  # reused location, stale name
    for i in range(10, 74):
        if i not in removed:
            yield revoke(i, 1 + i % 2, 139)
    for i in (81, 82, 83):
        yield revoke(i, 2, 139)


def reference(attempts):
    balances = {1: [11, 1000000, 1000000], 2: [13, 1000000, 1000000]}
    records, by_index, released = {}, {}, []
    for new, actor, now, key, side, qty, limit, paused, allowed in attempts:
        count = sum(item[1] == 1 for item in records.values())
        if new:
            value = qty * (10 if side == 1 else 100)
            asset = 2 if side == 1 else 1
            accepted = (key != 3 and key not in records and not paused and count < 64 and
                        100 <= now < 140 and side in (1, 2) and qty > 0 and
                        limit in (900000, 1000000, 1100000) and actor != 0 and allowed and
                        balances[asset][actor] >= value)
            if accepted:
                addr = released.pop() if released else 47 + len(by_index)
                records[key] = [actor, 1, addr, asset, value]
                by_index[addr] = key
                balances[asset][actor] -= value
                balances[asset][0] += value
        else:
            accepted = (key in records and records[key][:2] == [actor, 1] and now < 140 and allowed)
            if accepted:
                _, _, addr, asset, value = records[key]
                records[key][1] = 2
                released.append(addr)
                balances[asset][0] -= value
                balances[asset][actor] += value
        active = sum(item[1] == 1 for item in records.values())
        order = [by_index[i] for i in sorted(by_index)]
        yield [[int(accepted), active, 47 + len(order)], order, [records[i][1] for i in order],
               released[::-1], records.get(key, [])[:3], balances[1][:], balances[2][:]]


if __name__ == "__main__":
    unittest.main()
