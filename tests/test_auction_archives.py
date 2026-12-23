"""Kernel checks for shared custody across two separately funded books."""
from pathlib import Path
import subprocess
import unittest

from lean_test_support import build_lean_modules

FORMAL = Path(__file__).resolve().parents[1] / "formal"

PROGRAM = """
import SoraSwap.AuctionArchives
open SoraSwap SoraSwap.AuctionArchives
open SoraSwap.AuctionBook (Reachable)
open SoraSwap.AuctionBook.Projection (Book Config Row submit slots)
open SoraSwap.AuctionEpoch (Request)

namespace SharedVault

def entry : AssetAccess.Entry :=
  ⟨"batch_amm.epoch_auction.settle_order", true, .assetOps, .write .transfer⟩
def p : AuctionClose.Pool 3 := ⟨2, 7, 8, by decide⟩
def allow : Ledger.Admit 3 := fun _ _ => true
def opening : Ledger.State 3 :=
  ⟨fun _ => .closed, fun a => if a == 7 then 11 else if a == 8 then 21 else 0,
   fun a u => if a == 7 then (if u == 1 then 8 else if u == 2 then 3 else 0)
     else if a == 8 then (if u == 0 then 16 else if u == 2 then 5 else 0) else 0⟩

def empty : Book 3 := ⟨[],fun _ => none,[],0⟩
def c1 : Config := ⟨1,47,1,10,2,⟨1_000_000,1_000_000,1,none,none⟩,fun _ => false⟩
def r1 := (submit p c1 allow opening empty 0 false 1 10 1 5 1_000_000).getD (empty,opening)
def r2 := (submit p c1 allow r1.2 r1.1 1 false 2 11 2 3 1_000_000).getD r1
def old : Archive 3 := ⟨c1,r2.1,⟨2,1_000_000,3,5,3,none,none⟩⟩
theorem funded1 : Reachable p c1 opening old.book r2.2 := by
  have fresh : Reachable p c1 opening empty opening :=
    .openEpoch (owner := 0) (caller := 0) (paused := false) (previous := 0)
      (status := 0) (now := 1) rfl
  have bid : Reachable p c1 opening r1.1 r1.2 := .place (auth := allow)
    (caller := 0) (paused := false) (now := 1) (id := 10) (side := 1) (amount := 5)
    (limit := 1_000_000) fresh rfl
  exact .place (auth := allow) (caller := 1) (paused := false) (now := 2) (id := 11)
    (side := 2) (amount := 3) (limit := 1_000_000) bid rfl
theorem safe1 : Safe p opening [old] r2.2 [] :=
  archive (native := false) (now := 10) (time := 10) (disable := false)
    (start p opening) funded1 rfl (by simp [Follows])

def c2 : Config :=
  ⟨2,49,11,20,2,⟨2_000_000,2_000_000,1,none,none⟩,fun id => (old.book.lookup id).isSome⟩
def r3 := (submit p c2 allow r2.2 empty 0 false 11 20 1 7 2_000_000).getD (empty,r2.2)
def r4 := (submit p c2 allow r3.2 r3.1 1 false 12 21 2 2 2_000_000).getD r3
def newer : Archive 3 := ⟨c2,r4.1,⟨2,2_000_000,2,3,2,none,none⟩⟩
theorem funded2 : Reachable p c2 r2.2 newer.book r4.2 := by
  have fresh : Reachable p c2 r2.2 empty r2.2 :=
    .openEpoch (owner := 0) (caller := 0) (paused := false) (previous := 1)
      (status := 2) (now := 11) rfl
  have bid : Reachable p c2 r2.2 r3.1 r3.2 := .place (auth := allow)
    (caller := 0) (paused := false) (now := 11) (id := 20) (side := 1) (amount := 7)
    (limit := 2_000_000) fresh rfl
  exact .place (auth := allow) (caller := 1) (paused := false) (now := 12) (id := 21)
    (side := 2) (amount := 2) (limit := 2_000_000) bid rfl
def books := [newer,old]
theorem safe : Safe p opening books r4.2 [] := by
  refine archive (native := true) (now := 20) (time := 20) (disable := true)
    safe1 funded2 rfl ?_
  intro b mem
  have eq := List.mem_singleton.mp mem
  subst b
  refine ⟨by decide,by decide,rfl,rfl,?_⟩
  intro id nonempty
  exact Option.isSome_iff_ne_none.mpr nonempty

-- Neither a reserved ID nor a reused epoch number is admissible.
example : submit p c2 allow r2.2 empty 0 false 11 10 1 7 2_000_000 = none := rfl
example : ¬ Follows {newer with config := {c2 with epoch := 1}} [old] :=
  fun h => Nat.lt_irrefl 1 (h old List.mem_cons_self).1
example : ¬ Follows {newer with config := {c2 with first := 48}} [old] :=
  fun h => (by decide : ¬ 49 ≤ 48) (h old List.mem_cons_self).2.1
example : route 21 books = some newer ∧ route 10 books = some old ∧ route 30 books = none :=
  ⟨rfl,rfl,rfl⟩
def stored (k : Nat) := if (newer.book.lookup k).isSome then some 2
  else if (old.book.lookup k).isSome then some 1 else none
theorem epochs : Keys books stored := by
  constructor
  · intro a mem k hit
    rcases List.mem_cons.mp mem with rfl | last
    · simp only [stored, Option.isSome_iff_ne_none.mpr hit, ite_true]
      rfl
    have eq := List.mem_singleton.mp last
    subst a
    have gone : newer.book.lookup k = none := reserved funded2 (Option.isSome_iff_ne_none.mpr hit)
    simp only [stored,gone,Option.isSome_none,Bool.false_eq_true,ite_false,
      Option.isSome_iff_ne_none.mpr hit,ite_true]
    rfl
  · intro k key hit
    unfold stored at hit
    split at hit
    · exact ⟨newer,List.mem_cons_self,Option.isSome_iff_ne_none.mp (by assumption)⟩
    split at hit
    · exact ⟨old,List.mem_cons_of_mem _ List.mem_cons_self,Option.isSome_iff_ne_none.mp (by assumption)⟩
    contradiction
example (k : Nat) :
    (stored k).bind (fun key => books.find? (fun b => b.config.epoch == key)) = route k books :=
  viaEpoch safe.family epochs
example : ¬ Keys books (fun _ => some 2) := by
  intro allNew
  have bad := allNew.1 old (List.mem_cons_of_mem _ List.mem_cons_self) 10
    (by change some _ ≠ none; simp)
  exact (by decide : (some 2 : Option Nat) ≠ some 1) bad
example : total [] books = (5,12) ∧ r4.2.balance 7 2 = 8 ∧ r4.2.balance 8 2 = 17 :=
  ⟨rfl,rfl,rfl⟩

def ask1 : Request 3 := ⟨11,⟨1,allow,none⟩⟩
def bid1 : Request 3 := ⟨10,⟨0,allow,none⟩⟩
def ask2 : Request 3 := ⟨21,⟨1,allow,none⟩⟩
def bid2 : Request 3 := ⟨20,⟨0,allow,none⟩⟩
def wrong : Request 3 := ⟨10,⟨1,allow,none⟩⟩
def missing : Request 3 := ⟨30,⟨0,allow,none⟩⟩
def refusal : Request 3 := ⟨10,⟨0,fun _ op => op.asset != 8,none⟩⟩
def settle := run entry p books tables r4.2 []
def refused := settle [wrong,missing,refusal]
example : refused.ledger = r4.2 ∧ refused.paid = [] ∧
    refused.calls.map (fun z => z.inv.ops.length) = [0,0,2] ∧
    SignedHistory.log r4.2 refused.calls = [] := ⟨rfl,rfl,rfl,rfl⟩

-- An invalid archived index blocks a crossed order even with sufficient funds.
def broken : Read 3 := fun a ps => { tables a ps with first := none }
example : (dispatch entry p books broken r4.2 [] ask2).2 = none := rfl
example : ¬ Faithful books broken := fun h =>
  (by simp : (none : Option Nat) ≠ some newer.config.first)
    (h newer List.mem_cons_self []).first

def mixed := [wrong,missing,refusal,ask2,bid1,ask2]
def partialResult := settle mixed
example : partialResult.paid = [10,21] ∧ total partialResult.paid books = (2,6) ∧
    partialResult.ledger.balance 7 2 = 5 ∧ partialResult.ledger.balance 8 2 = 11 :=
  ⟨rfl,rfl,rfl,rfl⟩
def requests := mixed ++ [ask1,bid2,bid1]
def result := settle requests
example : result.paid = [20,11,10,21] ∧
    (List.finRange 3).map (result.ledger.balance 7) = [5,3,3] ∧
    (List.finRange 3).map (result.ledger.balance 8) = [9,7,5] := ⟨rfl,rfl,rfl⟩
example : SignedHistory.log r4.2 result.calls =
    [⟨none,entry,⟨8,.transfer 2 1 4⟩⟩,
     ⟨none,entry,⟨7,.transfer 2 0 3⟩⟩,⟨none,entry,⟨8,.transfer 2 0 2⟩⟩,
     ⟨none,entry,⟨8,.transfer 2 1 3⟩⟩,
     ⟨none,entry,⟨7,.transfer 2 0 2⟩⟩,⟨none,entry,⟨8,.transfer 2 0 3⟩⟩] := rfl

def buyer : Row 3 := ⟨10,0,⟨true,5,1_000_000,1⟩⟩
example (before after : List (Request 3)) :
    let y := settle (before ++ bid1 :: after)
    10 ∈ y.paid ∧ y.paid.Nodup :=
  paidOnce (q := bid1) (a := old) (o := buyer) (i := 0) safe (indexed safe.family) entry
    (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_append_right _ List.mem_cons_self) rfl rfl rfl (fun _ _ _ _ _ => rfl)

example (qs : List (Request 3)) (h1 : ask1 ∈ qs) (h2 : bid1 ∈ qs)
    (h3 : ask2 ∈ qs) (h4 : bid2 ∈ qs) :
    (settle qs).paid.Nodup ∧ Finished books (settle qs).paid ∧
    (settle qs).ledger.balance 7 2 = 3 ∧ (settle qs).ledger.balance 8 2 = 5 := by
  apply complete (qs := qs) safe (indexed safe.family) entry
  intro a mem o h _ _
  rcases List.mem_cons.mp mem with rfl | last
  · change o ∈ [⟨20,0,⟨true,7,2_000_000,1⟩⟩,⟨21,1,⟨false,2,2_000_000,1⟩⟩] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact ⟨bid2,h4,rfl,rfl,fun _ _ _ _ _ => rfl⟩
    · exact ⟨ask2,h3,rfl,rfl,fun _ _ _ _ _ => rfl⟩
  · have eq := List.mem_singleton.mp last
    subst a
    change o ∈ [buyer,⟨11,1,⟨false,3,1_000_000,1⟩⟩] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact ⟨bid1,h2,rfl,rfl,fun _ _ _ _ _ => rfl⟩
    · exact ⟨ask1,h1,rfl,rfl,fun _ _ _ _ _ => rfl⟩
end SharedVault
"""


class AuctionArchives(unittest.TestCase):
    def test_shared_vault(self):
        build_lean_modules("SoraSwap.AuctionArchives")
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
            cwd=FORMAL, input=PROGRAM, text=True, capture_output=True,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
