"""Kernel checks for settlement, atomic refunds and repeated attempts."""
from pathlib import Path
import subprocess
import unittest

from lean_test_support import build_lean_modules

FORMAL = Path(__file__).resolve().parents[1] / "formal"


PROGRAM = """
import SoraSwap.AuctionJournal
open SoraSwap SoraSwap.AuctionJournal

namespace AuctionFixture

def settle : AssetAccess.Entry :=
  ⟨"batch_amm.epoch_auction.settle_order", true, .assetOps, .write .transfer⟩
def market : Market 3 :=
  ⟨⟨2, 2_000_000, 4, 7, 4, none, none⟩, [⟨true, 4, 2_000_000, 1⟩], 0, 1, 7, 8⟩
def bid : AuctionSettlement.Slot := ⟨true, 10, 2_000_000, 1⟩

def supply (a : Ledger.Asset) := if a == 7 then 12 else if a == 8 then 20 else 0
def before : Ledger.State 3 :=
  ⟨fun a => if supply a == 0 then .absent else .closed, supply,
   fun a i => if i == 1 then supply a else 0⟩
def allow : Ledger.Admit 3 := fun _ _ => true
def denyRefund : Ledger.Admit 3 := fun _ op => op.asset != 8
def wrong : Attempt 3 := ⟨2, allow, none⟩
def denied : Attempt 3 := ⟨0, denyRefund, none⟩
def owner (r : CanonicalRequest.Accepted) : Attempt 3 := ⟨0, allow, some r⟩

-- The earlier bidder receives one of four base ticks. This bidder gets
-- three for six quote ticks and must recover the remaining four.
example : AuctionSettlement.Projection.fill market.epoch bid market.prefixSlots = (3, 6) := rfl
def pay : Ledger.Op 3 := ⟨7, .transfer 1 0 3⟩
def refund : Ledger.Op 3 := ⟨8, .transfer 1 0 4⟩
example : (call settle market bid wrong).inv.ops = [] := rfl
example : (call settle market bid denied).inv.ops = [pay, refund] := rfl
def mid := Ledger.commit denyRefund before [pay]
example : Ledger.step denyRefund before pay = some mid := rfl
example : Ledger.step denyRefund mid refund = none := rfl

def run (xs : List (Attempt 3)) := process settle market before bid xs
example : (run [wrong]).slot = bid ∧ (run [wrong]).ledger = before ∧
    SignedHistory.log before (run [wrong]).calls = [] := ⟨rfl, rfl, rfl⟩
example : (run [denied]).slot = bid ∧ (run [denied]).ledger = before ∧
    SignedHistory.log before (run [denied]).calls = [] := ⟨rfl, rfl, rfl⟩

def once (r : CanonicalRequest.Accepted) := run [wrong, denied, owner r]
def twice (r : CanonicalRequest.Accepted) := run [wrong, denied, owner r, owner r]
def paid := Ledger.commit allow before [pay, refund]
example (r : CanonicalRequest.Accepted) :
    settleAt market before bid (owner r) = some (⟨3, 3, 0, 0, 4⟩, paid) := rfl
example (r : CanonicalRequest.Accepted) :
    (once r).slot = { bid with status := 3 } ∧ (once r).ledger = paid := ⟨rfl, rfl⟩
example : paid.balance 7 0 = 3 ∧ paid.balance 7 1 = 9 ∧
    paid.balance 8 0 = 4 ∧ paid.balance 8 1 = 16 := ⟨rfl, rfl, rfl, rfl⟩

-- The vault could fund another payment. The spent slot stops it.
example : (Ledger.run allow paid [pay, refund]).isSome = true := rfl
example (r : CanonicalRequest.Accepted) :
    (call settle market (once r).slot (owner r)).inv.ops = [] := rfl
example (r : CanonicalRequest.Accepted) :
    (twice r).slot = (once r).slot ∧ (twice r).ledger = paid ∧
    SignedHistory.log before (twice r).calls =
      [⟨some r, settle, pay⟩, ⟨some r, settle, refund⟩] := ⟨rfl, rfl, rfl⟩

-- An ask above the clearing price gets only its original base deposit.
def ask : AuctionSettlement.Slot := ⟨false, 7, 3_000_000, 1⟩
example (r : CanonicalRequest.Accepted) :
    let out := process settle market before ask [owner r, owner r]
    out.slot = { ask with status := 3 } ∧ out.ledger.balance 7 0 = 7 ∧
    out.ledger.balance 8 0 = 0 ∧ SignedHistory.log before out.calls =
      [⟨some r, settle, ⟨7, .transfer 1 0 7⟩⟩] := ⟨rfl, rfl, rfl, rfl⟩

end AuctionFixture
"""


EPOCH_PROGRAM = """
import SoraSwap.AuctionProgress
import SoraSwap.AuctionScan
open SoraSwap
open SoraSwap.AuctionBook (Reachable)
open SoraSwap.AuctionBook.Projection (Book Config Row cancelled submit cancel slots)

namespace EpochFixture

def settle : AssetAccess.Entry :=
  ⟨"batch_amm.epoch_auction.settle_order", true, .assetOps, .write .transfer⟩
def pool : AuctionClose.Pool 4 := ⟨3, 7, 8, by decide⟩
def old : Row 4 := ⟨11, 1, ⟨false, 2, 2_000_000, 1⟩⟩
def small : Row 4 := ⟨12, 0, ⟨true, 4, 2_000_000, 1⟩⟩
def large : Row 4 := ⟨14, 2, ⟨true, 10, 2_000_000, 1⟩⟩
def seller : Row 4 := ⟨13, 1, ⟨false, 4, 2_000_000, 1⟩⟩

def cfg : Config := ⟨5, 47, 100, 140, 3, ⟨2_000_000, 2_000_000, 1, none, none⟩, fun _ => false⟩
def supply (a : Ledger.Asset) := if a == 7 then 4 else if a == 8 then 14 else 0
def origin : Ledger.State 4 :=
  ⟨fun a => if supply a == 0 then .absent else .closed, supply,
   fun a i => if a == 7 && i == 1 then 4 else if a == 8 && i == 0 then 4
     else if a == 8 && i == 2 then 10 else 0⟩
def allow : Ledger.Admit 4 := fun _ _ => true
def fresh : Book 4 := ⟨[], fun _ => none, [], 0⟩
theorem start : Reachable pool cfg origin fresh origin :=
  .openEpoch (owner := 3) (caller := 3) (paused := false) (previous := 4)
    (status := 2) (now := 100) rfl
def first := (submit pool cfg allow origin fresh 1 false 100 11 2 2 2_000_000).getD (fresh, origin)
theorem placed : Reachable pool cfg origin first.1 first.2 :=
  .place (auth := allow) (caller := 1) (paused := false) (now := 100)
    (id := 11) (side := 2) (amount := 2) (limit := 2_000_000) start rfl
def vacant := (cancel pool cfg allow first.2 first.1 1 101 11).getD first
theorem revoked : Reachable pool cfg origin vacant.1 vacant.2 :=
  .revoke (auth := allow) (caller := 1) (now := 101) (id := 11) placed rfl
example : first.2.balance 7 3 = 2 ∧ vacant.2.balance 7 3 = 0 ∧ vacant.2.balance 7 1 = 4 :=
  ⟨rfl, rfl, rfl⟩
def reused := (submit pool cfg allow vacant.2 vacant.1 0 false 102 12 1 4 2_000_000).getD vacant
theorem one : Reachable pool cfg origin reused.1 reused.2 :=
  .place (auth := allow) (caller := 0) (paused := false) (now := 102)
    (id := 12) (side := 1) (amount := 4) (limit := 2_000_000) revoked rfl
def bids := (submit pool cfg allow reused.2 reused.1 2 false 103 14 1 10 2_000_000).getD reused
theorem two : Reachable pool cfg origin bids.1 bids.2 :=
  .place (auth := allow) (caller := 2) (paused := false) (now := 103)
    (id := 14) (side := 1) (amount := 10) (limit := 2_000_000) one rfl
def funded := (submit pool cfg allow bids.2 bids.1 1 false 104 13 2 4 2_000_000).getD bids
def book := funded.1
def before := funded.2
theorem reachable : Reachable pool cfg origin book before :=
  .place (auth := allow) (caller := 1) (paused := false) (now := 104)
    (id := 13) (side := 2) (amount := 4) (limit := 2_000_000) two rfl
example : before.balance 7 3 = 4 ∧ before.balance 8 3 = 14 := ⟨rfl, rfl⟩
example : book.lookup 11 = some (cancelled old, 0) ∧ book.lookup 12 = some (small, 0) ∧
    book.rows = [small, large, seller] := ⟨rfl, rfl, rfl⟩
def epoch : AuctionSettlement.Epoch := ⟨2, 2_000_000, 4, 7, 4, none, none⟩
theorem closed : AuctionClose.Projection.close cfg.grid (slots book) true 1 cfg.deadline 140 =
    some ⟨some (epoch, 140), true⟩ := rfl

def wrong : AuctionEpoch.Request 4 := ⟨14, ⟨0, allow, none⟩⟩
def stale : AuctionEpoch.Request 4 := ⟨11, ⟨1, allow, none⟩⟩
def denied : AuctionEpoch.Request 4 := ⟨14, ⟨2, fun _ op => op.asset != 8, none⟩⟩
def ask : AuctionEpoch.Request 4 := ⟨13, ⟨1, allow, none⟩⟩
def bid : AuctionEpoch.Request 4 := ⟨12, ⟨0, allow, none⟩⟩
def retry : AuctionEpoch.Request 4 := ⟨14, ⟨2, allow, none⟩⟩
def run (xs : List (AuctionEpoch.Request 4)) := AuctionEpoch.run settle pool epoch book before [] xs
example : let out := run [wrong, stale, denied]
    out.paid = [] ∧ out.ledger = before ∧ SignedHistory.log before out.calls = [] :=
  ⟨rfl, rfl, rfl⟩

-- The first bid is retried while the vault can still fund both legs.
def attempts := [wrong, stale, bid, denied, ask, bid]
example :
    let out := run attempts
    out.paid = [13, 12] ∧ out.ledger.balance 7 3 = 3 ∧ out.ledger.balance 8 3 = 4 :=
  ⟨rfl, rfl, rfl⟩
def requests := attempts ++ [retry, stale, retry, ask]
def settled := run requests
-- The physical scan starts at index 47 and sees the new occupant of a
-- reused index. Even after it settles, that bid contributes two ticks.
def archive := AuctionScan.table cfg book [12]
example : archive.name 47 = some 12 ∧ archive.name 48 = some 14 ∧
    AuctionScan.lookup archive 5 14 epoch true = some 2 ∧
    AuctionScan.price archive 5 14 epoch large.slot = some (3,6) := ⟨rfl,rfl,rfl,rfl⟩
example : AuctionScan.run settle pool epoch book 5 (AuctionScan.table cfg book)
    before [] requests = settled :=
  AuctionScan.from_book reachable settle epoch before [] requests

def broken := {archive with storedEpoch := fun _ => some 6}
example : AuctionScan.lookup {archive with hasOwner := fun _ => false} 5 14 epoch true = none ∧
    AuctionScan.lookup {archive with storedEpoch := fun _ => none} 5 14 epoch true = none ∧
    AuctionScan.lookup {archive with hasOwner := fun _ => false} 5 12 epoch true = some 0 :=
  ⟨rfl,rfl,rfl⟩
example : AuctionScan.price broken 5 14 epoch large.slot = none ∧
    (AuctionScan.attempt settle pool epoch broken 5 14 before large retry.attempt).1.inv.ops = [] ∧
    (AuctionScan.attempt settle pool epoch broken 5 14 before large retry.attempt).2 = none ∧
    AuctionScan.price broken 5 14 {epoch with matched := 0} large.slot = some (0,0) :=
  ⟨rfl,rfl,rfl,rfl⟩
example : AuctionScan.lookup {archive with first := none} 5 14 epoch true = none ∧
    AuctionScan.lookup {archive with name := fun _ => none} 5 14 epoch true = none ∧
    AuctionScan.lookup {archive with name := fun _ => some 14} 5 14 epoch true = some 0 :=
  ⟨rfl,rfl,rfl⟩

-- The last index is included. The following one is out of bounds.
def longBook (targetIndex : Nat) : AuctionScan.Table :=
  ⟨some 47, fun i => some (if i < targetIndex then 12 else 14),
    fun _ => true, fun _ => some 5, fun _ => small.slot⟩
set_option maxRecDepth 4096 in
example : AuctionScan.lookup (longBook 110) 5 14 epoch true = some 126 ∧
    AuctionScan.lookup (longBook 111) 5 14 epoch true = none := ⟨rfl,rfl⟩
theorem paid_ids : settled.paid = [14, 13, 12] := rfl
example : settled.paid.Nodup := by
  rw [paid_ids]
  decide
example : settled.calls.map (fun x => x.inv.ops.length) = [0, 0, 2, 2, 1, 0, 2, 0, 0, 0] := rfl
example :
    SignedHistory.log before settled.calls =
      [⟨none, settle, ⟨7, .transfer 3 0 1⟩⟩, ⟨none, settle, ⟨8, .transfer 3 0 2⟩⟩,
       ⟨none, settle, ⟨8, .transfer 3 1 8⟩⟩,
       ⟨none, settle, ⟨7, .transfer 3 2 3⟩⟩, ⟨none, settle, ⟨8, .transfer 3 2 4⟩⟩] := rfl
example :
    let s := settled.ledger
    (List.finRange 4).map (s.balance 7) = [1, 0, 3, 0] ∧
    (List.finRange 4).map (s.balance 8) = [2, 8, 4, 0] := ⟨rfl, rfl⟩

example : AuctionClose.History pool epoch before (slots book) settled.ledger
      (book.rows.map (AuctionEpoch.current settled.paid)) 3 ∧
    AuctionEpoch.Protected pool before settled.ledger ∧
    SignedHistory.Balanced before settled.ledger (SignedHistory.log before settled.calls) ∧
    settled.ledger.balance 7 3 = origin.balance 7 3 ∧
    settled.ledger.balance 8 3 = origin.balance 8 3 ∧
    ∀ o ∈ book.rows.map (AuctionEpoch.current settled.paid), o.status ≠ 1 := by
  obtain ⟨e, mem, _, sound⟩ := AuctionEpoch.checked (entries := [settle]) rfl (by decide)
  have eq := List.mem_singleton.mp mem
  subst e
  obtain ⟨_, _, evidence, safe, _, _, _, finish, _, _, balanced, _⟩ := sound reachable closed requests
  have full : settled.paid.length = book.active := by rw [paid_ids]; rfl
  exact ⟨evidence.trace, safe, balanced, finish full⟩

-- A valid retry guarantees payment even with arbitrary intervening attempts.
example (left right : List (AuctionEpoch.Request 4)) :
    14 ∈ (run (left ++ retry :: right)).paid := by
  have hit : retry ∈ left ++ retry :: right := List.mem_append_right _ (List.mem_cons_self ..)
  exact AuctionProgress.paid (o := large) (i := 1) settle reachable closed
    hit rfl rfl rfl (fun _ _ _ _ _ => rfl)

-- Completion follows from the three owner requests in any order.
example (xs : List (AuctionEpoch.Request 4)) (a : ask ∈ xs) (b : bid ∈ xs) (r : retry ∈ xs) :
    (run xs).paid.Nodup ∧ (run xs).paid.length = 3 ∧
    (run xs).ledger.balance 7 3 = 0 ∧ (run xs).ledger.balance 8 3 = 0 := by
  have served : AuctionProgress.Serviced pool book xs := by
    intro o mem _
    change o ∈ [small, large, seller] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact ⟨bid,b,rfl,rfl,fun _ _ _ _ _ => rfl⟩
    · exact ⟨retry,r,rfl,rfl,fun _ _ _ _ _ => rfl⟩
    · exact ⟨ask,a,rfl,rfl,fun _ _ _ _ _ => rfl⟩
  obtain ⟨unique,count,base,quote,_⟩ :=
    AuctionProgress.complete settle reachable closed served
  exact ⟨unique,count,base,quote⟩

end EpochFixture
"""


class AuctionJournal(unittest.TestCase):
    def _check(self, module, program):
        build_lean_modules(module)
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=FORMAL, input=program, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_settlement_and_retries(self):
        self._check("SoraSwap.AuctionJournal", PROGRAM)

    def test_interleaved_epoch(self):
        build_lean_modules("SoraSwap.AuctionScan")
        self._check("SoraSwap.AuctionProgress", EPOCH_PROGRAM)


if __name__ == "__main__":
    unittest.main()
