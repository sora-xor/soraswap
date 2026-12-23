/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentFunds
import SoraSwap.LedgerScale

/-!
Equality of *all* modeled responses, including admission decisions.
Balance agreement is only needed for custody, makers who deposit and
solvers who may deliver output.
A public authorization function may depend on the caller, slot,
ID, method arguments and actual transfer.
-/
namespace SoraSwap.CodeIntentIsolation
open CodeIntentAdaptive (Plan Policy collect)
open CodeIntentFunds (Balances allowed Agreement)
open CodeIntentSelect (Registry)
open CodeIntentSession (Scope Same context within masked preserve)
open CodeIntentPrivacy (observe)
open CodeIntentRead (query)
open CodeIntentCommit (commit)
open CodePolicy (Loaded)
open Escrow (State Config)
open EscrowExecution (Context Call)
open Ledger (Asset Op)

variable {n : Nat} {b : Scope}

def uses (payer : Fin n → Prop) : Plan n b → Prop
  | .done => True
  | .read _ _ _ next => ∀ data, uses payer (next data)
  | .ask ctx _ op _ next => allowed payer ctx op ∧ ∀ row, uses payer (next row)

def Compatible (payer : Fin n → Prop) (b : Scope) (limit : (Asset → Nat) → Prop)
    (grant other : Policy n) :=
  ∀ s t ctx i op, Same b s t → Balances payer s.ledger t.ledger →
    limit s.ledger.supply → limit t.ledger.supply → within b ctx i op → allowed payer ctx op →
    Agreement payer s.ledger t.ledger (grant s ctx i op) (other t ctx i op)

variable {m : Registry} {x : Loaded} {cfg : Config n} {payer : Fin n → Prop} {s t : State n}
  {grant other : Policy n} {limit : (Asset → Nat) → Prop}

theorem equal (ok : CodeIntentImage.Checked x) (same : Same b s t)
    (custody : payer cfg.custody) (funds : Balances payer s.ledger t.ledger)
    (policies : Compatible payer b limit grant other)
    (left : limit s.ledger.supply) (right : limit t.ledger.supply)
    (plan : Plan n b) (access : uses payer plan) :
    collect x.file m cfg grant s plan = collect x.file m cfg other t plan := by
  induction plan generalizing s t with
  | done => rfl
  | read ctx i view next ih =>
    simp only [collect,CodeIntentRead.read ok,same.visible i view]
    rw [ih _ same funds left right (access _)]
  | ask ctx i op allowed next ih =>
    obtain ⟨canPay,tail⟩ := access
    have agree := policies s t ctx i op same funds left right allowed canPay
    obtain ⟨decision,later⟩ := CodeIntentFunds.consistent (m := m) ok same allowed custody canPay funds agree
    have row : observe x.file m cfg (context ctx (grant s ctx i op)) s i op =
        observe x.file m cfg (context ctx (other t ctx i op)) t i op :=
      (CodeIntentPrivacy.admission ok (masked same allowed)).mpr decision
    have books := preserve ok same allowed decision
    simp only [collect,row]
    rw [ih _ books later (by rw [CodeIntentFunds.supply ok]; exact left)
      (by rw [CodeIntentFunds.supply ok]; exact right) (tail _)]

abbrev Rule (n : Nat) := Context n → Nat → Call n → Op n → Bool

def publicRule (rule : Rule n) : Policy n := fun _ ctx i op _ a => rule ctx i op a

theorem independent (ok : CodeIntentImage.Checked x) (same : Same b s t)
    (custody : payer cfg.custody) (funds : Balances payer s.ledger t.ledger)
    (rule : Rule n) (plan : Plan n b) (access : uses payer plan) :
    collect x.file m cfg (publicRule rule) s plan = collect x.file m cfg (publicRule rule) t plan := by
  exact equal (limit := fun _ => True) ok same custody funds
    (by unfold Compatible Agreement publicRule; intros; rfl) trivial trivial plan access

def precise (sc : Asset → Nat) (rule : Rule n) : Policy n := fun s ctx i op =>
  LedgerScale.checked sc (publicRule rule s ctx i op)

def capacity (sc : Asset → Nat) (supply : Asset → Nat) :=
  ∀ a, supply a < LedgerScale.limit sc a

theorem checked (ok : CodeIntentImage.Checked x) (same : Same b s t)
    (custody : payer cfg.custody) (funds : Balances payer s.ledger t.ledger)
    {sc : Asset → Nat} (left : capacity sc s.ledger.supply) (right : capacity sc t.ledger.supply)
    (rule : Rule n) (plan : Plan n b) (access : uses payer plan) :
    collect x.file m cfg (precise sc rule) s plan = collect x.file m cfg (precise sc rule) t plan := by
  refine equal ok same custody funds ?_ left right plan access
  intro u v ctx i op _ _ capU capV _ _ a b _ sa sb coin src dst q _
  simp [precise,publicRule,LedgerScale.checked,Ledger.issued,sa,sb,capU coin,capV coin]

end SoraSwap.CodeIntentIsolation
