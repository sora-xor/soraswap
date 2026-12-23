"""Kernel-checked synthetic call origins and atomic principal batches."""
from pathlib import Path
import subprocess
import unittest

from lean_test_support import build_lean_modules

FORMAL = Path(__file__).resolve().parents[1] / "formal"


PROGRAM = """
import SoraSwap.AssetReplay
open SoraSwap SoraSwap.AssetAccess SoraSwap.AssetTrace

namespace TraceFixture

def deposit : Entry :=
  ⟨"vaults.manager.deposit", true, .assetOps, .both (.write .transfer) (.write .mint)⟩

def router : Entry :=
  ⟨"fixture.router.swap", true, .assetOps, .via "fixture.pool.pay" (.write .transfer)⟩

def bundle := [deposit, router]

def before : Ledger.State 2 :=
  ⟨fun x => if x == 7 then .closed else if x == 8 then .unlimited else .absent,
   fun x => if x == 7 then 10 else 0,
   fun x i => if x == 7 && i == 0 then 10 else 0⟩

def pay : Ledger.Op 2 := ⟨7, .transfer 0 1 4⟩
def mint : Ledger.Op 2 := ⟨8, .mint 0 4⟩
def registration : Ledger.Op 2 := ⟨9, .registerOnce⟩
def allow : Ledger.Admit 2 := fun _ _ => true
def denyMint : Ledger.Admit 2 := fun _ op => op.asset != 8

theorem reviewed : approved bundle = true := by decide
example : origins bundle .transfer = [deposit.name, router.name] := by decide
example : origins bundle .mint = [deposit.name] := by decide
example : origins bundle .register = [] := by decide

-- Both controls use the same operations and funded starting ledger.
def mid := Ledger.commit denyMint before [pay]
example : Ledger.run denyMint before [pay] = some mid := rfl
example : mid.balance 7 0 = 6 ∧ mid.balance 7 1 = 4 := by decide
example : Ledger.step denyMint mid mint = none := rfl
def purchase (auth : Ledger.Admit 2) : Invocation 2 := ⟨deposit, auth, [pay, mint]⟩
def swap : Invocation 2 := ⟨router, allow, [pay]⟩
def history := [purchase denyMint, swap, purchase allow]

theorem mapped : Mapped bundle history := by
  have vault (auth : Ledger.Admit 2) : Mapped bundle [purchase auth] := by
    simp only [Mapped, List.mem_singleton, forall_eq]
    refine ⟨.head _, ?_⟩
    intro o h
    simp only [purchase, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact .left (.here .transfer)
    · exact .right (.here .mint)
  intro x member
  simp only [history, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact vault denyMint _ (.head _)
  · refine ⟨.tail _ (.head _), ?_⟩
    intro o h
    have : o = pay := List.mem_singleton.mp h
    subst o
    exact .via (.here .transfer)
  · exact vault allow _ (.head _)

example : execute before [purchase denyMint] = before := rfl
example : (execute before history).balance 7 0 = 2 ∧
    (execute before history).balance 7 1 = 8 ∧
    (execute before history).balance 8 0 = 4 ∧
    (execute before history).supply 8 = 4 := by decide

-- The first transfer rolls back. Only the last tagged payment and
-- untagged router payment survive. The mint belongs to that same tag.
def packets (r : CanonicalRequest.Accepted) : List (SignedHistory.Call 2) :=
  [⟨purchase denyMint, some r⟩, ⟨swap, none⟩, ⟨purchase allow, some r⟩]

example (r : CanonicalRequest.Accepted) :
    SignedHistory.log before (packets r) =
      [⟨none, router, pay⟩, ⟨some r, deposit, pay⟩, ⟨some r, deposit, mint⟩] := rfl

example (r : CanonicalRequest.Accepted) :
    let rows := SignedHistory.log before (packets r)
    SignedHistory.amount true true 7 0 rows = 4 ∧ SignedHistory.amount false true 7 0 rows = 4 ∧
      SignedHistory.amount true false 8 0 rows = 4 := ⟨rfl,rfl,rfl⟩

example (r : CanonicalRequest.Accepted) :
    SignedHistory.amount true true 7 (0 : Fin 2) [⟨some r,router,⟨7,.transfer 0 0 3⟩⟩] = 0 := rfl

-- The concrete event identifies the public router, including when an
-- imported contract is responsible for the transfer.
example : Event before [swap] (fun e o =>
    e = router ∧ o = pay ∧ Attributed bundle e o) := by
  refine ⟨[], swap, [], [], pay, [], before, mid, mid,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .tail _ (.head _), rfl, ?_, rfl, ?_⟩
  · decide
  · exact fun ne => False.elim (ne rfl)

-- A known root cannot be replaced by a different entry with the same name.
example : ¬ Mapped [deposit] [⟨{ deposit with mutable := false }, allow, [pay]⟩] := by
  intro h
  have same := List.mem_singleton.mp (h _ (.head _)).1
  have : false = true := congrArg Entry.mutable same
  contradiction

-- The router's imported target only reaches transfers.
example : ¬ Mapped bundle [⟨router, allow, [mint]⟩] := by
  intro h
  have reach := (h _ (.head _)).2 _ (.head _)
  change Reach (.via "fixture.pool.pay" (.write .transfer)) .mint at reach
  cases reach with
  | via inner => cases inner

-- Registration succeeds on a fresh asset at the ledger layer, but an
-- AssetOps vault deposit cannot be its approved origin.
def bad := { deposit with plan := .write .register }
example : (Ledger.step allow before registration).isSome = true := rfl
example : Mapped [bad] [⟨bad, allow, [registration]⟩] := by
  simp only [Mapped, List.mem_singleton, forall_eq]
  exact ⟨trivial, .here .register⟩
example : approved [bad] = false := by decide
example : ¬ Attributed [bad] bad registration := by
  intro h
  have : false = true := h.2.2.2.1
  contradiction

-- Even the admitted payment cannot be witnessed when the later mint fails.
example (p : Entry → Ledger.Op 2 → Prop) : ¬ Event before [purchase denyMint] p := by
  intro h
  obtain ⟨out, ok⟩ := h.committed
  change none = some out at ok
  contradiction

example : Event before history (fun e o =>
    Attributed bundle e o ∧ o.asset = 8 ∧ kind o.action = .mint) :=
  increase reviewed mapped 8 (by decide)

example : Event before history (fun e o =>
    Attributed bundle e o ∧ o.asset = 7 ∧ 0 < Ledger.debit 0 o.action) :=
  debit reviewed mapped 7 0 (by decide)

-- The plan still allows registration and mint. Once issuance has closed,
-- neither repeating the invocation nor replaying the mint alone succeeds.
def sale : Entry := ⟨"launchpad.sale_factory.create_token_sale", true, .assetOps,
  .both (.write .register) (.write .mint)⟩
def token : Ledger.Op 2 := ⟨9, .mint 1 6⟩
def launch : Invocation 2 := ⟨sale, allow, [registration, token]⟩
def issued := execute before [launch]
example : approved [sale] = true := by decide
example : issued.policy 9 = .closed ∧ issued.supply 9 = 6 ∧ issued.balance 9 1 = 6 := by decide
example : execute issued [launch] = issued := rfl
example : Ledger.step allow issued token = none := rfl
example (p : Entry → Ledger.Op 2 → Prop) : ¬ Event issued [launch] p := by
  intro h
  obtain ⟨out, ok⟩ := h.committed
  change none = some out at ok
  contradiction

open AssetHistory

-- The denied prefix contributes no payment. Both committed payments
-- count in order, including the one routed through a public import.
example : journal before history = [(router, pay), (deposit, pay), (deposit, mint)] := rfl
example : total 7 (Ledger.debit 0) (journal before history) = 8 ∧
    total 8 Ledger.issued (journal before history) = 4 := by decide
example : Reconciled 7 before (execute before history) (journal before history) :=
  (exact_history reviewed before history mapped).1 7
example : Attributed bundle router pay ∧ Event before history (fun e o => e = router ∧ o = pay) :=
  (exact_history reviewed before history mapped).2 _ _ (.head _)

-- Repeated identical self-payments leave balances unchanged but still
-- contribute to both gross totals. A failing last debit rolls back both.
def selfPay : Ledger.Op 2 := ⟨7, .transfer 0 0 9⟩
def tooLarge : Ledger.Op 2 := ⟨7, .transfer 0 1 11⟩
def duplicate : Invocation 2 := ⟨router, allow, [selfPay, selfPay]⟩
def refused : Invocation 2 := ⟨router, allow, [selfPay, selfPay, tooLarge]⟩
example : journal before [refused, duplicate] = [(router, selfPay), (router, selfPay)] := rfl
example : total 7 (Ledger.debit 0) (journal before [refused, duplicate]) = 18 ∧
    total 7 (Ledger.credit 0) (journal before [refused, duplicate]) = 18 ∧
    (execute before [refused, duplicate]).balance 7 0 = 10 := by decide

-- Entirely burning a one-time supply cannot restore the issuance right.
def burn : Ledger.Op 2 := ⟨9, .burn 1 6⟩
def redeem : Entry := ⟨"vaults.manager.request_redeem", true, .assetOps, .write .burn⟩
def burnAll : Invocation 2 := ⟨redeem, allow, [burn]⟩
def retry : Invocation 2 := ⟨sale, allow, [token]⟩
def sequence := [launch, burnAll, retry, launch]
example : approved [sale, redeem] = true := by decide
example : journal before sequence = [(sale, registration), (sale, token), (redeem, burn)] := rfl
example : (execute before sequence).supply 9 = 0 ∧
    (execute before sequence).policy 9 = .closed ∧
    total 9 registrations (journal before sequence) = 1 ∧
    total 9 mints (journal before sequence) = 1 ∧
    total 9 Ledger.destroyed (journal before sequence) = 6 := by decide
example (tail : List (Invocation 2)) :
    total 9 mints (journal (execute before sequence) tail) = 0 :=
  (AssetHistory.once (AssetHistory.history (execute before sequence) tail 9) (by decide)).2.2 rfl

open AssetReplay (replay reconstruct)

-- A rejected batch leaves no rows. Replaying proposed operations alone
-- cannot establish that the original host authorized them.
example : replay before (journal before [purchase denyMint]) = some before := rfl
example : replay before [(deposit, pay), (deposit, mint)] =
    some (execute before [purchase allow]) := rfl
example : replay before [(router, pay), (deposit, pay), (deposit, mint)] =
    some (execute before history) := reconstruct before history

-- Burning before minting fails. A complete burn still leaves issuance closed.
example : replay before [(sale, registration), (redeem, burn), (sale, token)] = none := rfl
example : replay before [(sale, registration), (sale, token)] = some issued := rfl
example : replay before [(sale, registration), (sale, token), (redeem, burn)] =
    some (execute before sequence) := reconstruct before sequence
example : replay before (journal before sequence ++ [(sale, token)]) = none := rfl
example (xs : List (Invocation 2)) (same : journal before xs = journal before sequence) :
    execute before xs = execute before sequence :=
  AssetReplay.deterministic (congrArg (List.map Prod.snd) same)

end TraceFixture
"""


class AssetTrace(unittest.TestCase):
    def test_attribution_and_rollback(self):
        build_lean_modules("SoraSwap.AssetReplay")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=FORMAL, input=PROGRAM, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
