/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Guarded
import SoraSwap.CodeC10SpecialEffects

/-! Dispatch arbitrary sequences through all fifteen checked C10 helper
programs. For the nine common helpers supply the two comparisons from
the call, leaving every unused reply absent. The other bodies read the
fixed storage and conversion environment as needed. -/
namespace SoraSwap.CodeC10Moves
open CodeMoveSpec
open CodeC10Policy (Loaded)
open CodeMoveDecode (proposal)
open Ledger (Op State Admit Asset)
open CodeMoveLedger (Reads Agree)

variable {n : Nat} {files : List Loaded} {k : Kind} {h g : Host} {c : Call n}
  {xs first last : List (Call n)} {auth other : Admit n} {s t u : State n}

structure Bundle (files : List Loaded) : Prop where
  guarded : CodeC10Guarded.Bundle files
  special : CodeC10Special.Bundle files

def common (k : Kind) :=
  CodeC10Guarded.kinds.find? fun j => j.source == k

theorem classified (k : Kind) : (common k).isSome = !CodeC10Special.kinds.contains k := by
  cases k <;> decide +kernel

def request (j : CodeC10Guarded.Kind) (c : Call n) : CodeC10Guarded.Call n :=
  ⟨j,c.source,c.destination,c.asset,c.quantity⟩

def answers (j : CodeC10Guarded.Kind) (c : Call n) :=
  CodeC10Guarded.replies j (decide (0 < c.quantity)) (decide (c.source = c.destination))

theorem honest (j : CodeC10Guarded.Kind) (c : Call n) :
    CodeC10Guarded.Answers (request j c) (answers j c) := by
  simp [CodeC10Guarded.Answers,request,answers,CodeC10Guarded.replies,
    CodeC10Guarded.positive,CodeC10Guarded.equal]
  exact ⟨rfl,fun _ => rfl⟩

def dispatch (files : List Loaded) (h : Host) (c : Call n) :=
  match common c.kind with
  | some j => CodeC10Guarded.dispatch files (request j c) (answers j c)
  | none => CodeC10SpecialEffects.dispatch files h c

theorem dispatched (ok : Bundle files) (h : Host) (c : Call n) :
    dispatch files h c = proposal h c := by
  unfold dispatch
  cases hj : common c.kind with
  | none =>
    have hit := classified c.kind
    simp [hj] at hit
    exact CodeC10SpecialEffects.dispatched ok.special hit h
  | some j =>
    have name := List.find?_some hj
    have same : c.kind = j.source := (beq_iff_eq.mp name).symm
    simp only [CodeC10Guarded.dispatched ok.guarded (honest j c)]
    cases j <;>
      simp [request,CodeC10Guarded.Call.payment,proposal,outcome,flags,expected,op,
        selected,amount,same,CodeC10Guarded.Kind.source]
    all_goals by_cases pos : 0 < c.quantity <;> by_cases eq : c.source = c.destination <;> simp [pos,eq]

def collect (files : List Loaded) (h : Host) : List (Call n) → Option (List (Op n))
  | [] => some []
  | c :: cs => do
    let head ← dispatch files h c
    let tail ← collect files h cs
    return head ++ tail

def run (files : List Loaded) (auth : Admit n) (h : Host) (s : State n) (xs : List (Call n)) :=
  (collect files h xs).bind (Ledger.run auth s)

def commit (files : List Loaded) (auth : Admit n) (h : Host) (s : State n) (xs : List (Call n)) :=
  (run files auth h s xs).getD s

theorem collected (ok : Bundle files) (ops : List (Op n)) :
    collect files h xs = some ops ↔
      CodeMoveLedger.Passed h xs ∧ ops = CodeMoveLedger.transfers h xs := by
  induction xs generalizing ops with
  | nil => simp [collect,CodeMoveLedger.Passed,CodeMoveLedger.transfers,eq_comm]
  | cons c cs ih =>
    have guards : CodeMoveLedger.Passed h (c :: cs) ↔
        (∀ id, outcome h c ≠ .reject id) ∧ CodeMoveLedger.Passed h cs := by
      simp [CodeMoveLedger.Passed]
    rw [collect,dispatched ok,guards]
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,ih]
    cases e : outcome h c <;>
      simp [proposal,e,CodeMoveLedger.transfers,eq_comm,and_assoc]

theorem realized (ok : Bundle files) :
    run files auth h s xs = CodeMoveLedger.run auth h s xs := by
  apply Option.ext
  intro u
  change run files auth h s xs = some u ↔ CodeMoveLedger.run auth h s xs = some u
  simp [run,Option.bind_eq_some_iff,collected ok,CodeMoveLedger.run_iff,and_assoc]

theorem exact_commit (ok : Bundle files) :
    commit files auth h s xs = CodeMoveLedger.commit auth h s xs := by
  rw [commit,realized ok,CodeMoveLedger.commit]

theorem admitted (ok : Bundle files) :
    run files auth h s xs = some t ↔
    CodeMoveLedger.Passed h xs ∧ FundingLedger.Funded s (CodeMoveLedger.transfers h xs) ∧
    FundingAdmission.permits auth s (CodeMoveLedger.transfers h xs) = true ∧
    t = FundingLedger.book s (CodeMoveLedger.transfers h xs) := by
  rw [realized ok,CodeMoveLedger.admitted]

theorem conserved (ok : Bundle files) (auth : Admit n) (h : Host) (s : State n) (xs : List (Call n)) :
    (commit files auth h s xs).policy = s.policy ∧ (commit files auth h s xs).supply = s.supply ∧
    (Ledger.Backed s → Ledger.Backed (commit files auth h s xs)) := by
  rw [exact_commit ok]
  exact CodeMoveLedger.conserved auth h s xs


theorem atSend (ok : Bundle files) (done : run files auth h s (first ++ c :: last) = some t)
    (yes : outcome h c = .send) :
    ∃ l r, run files auth h s first = some l ∧ OperationDelta.Change auth l (op h c) r ∧
      run files auth h r last = some t := by
  simp only [realized ok] at done ⊢
  exact CodeMoveLedger.occurrence done yes

theorem perps (ok : Bundle files) (kind : c.kind = .perps)
    (correct : h.Sound) (done : run files auth h s (first ++ c :: last) = some t)
    (yes : outcome h c = .send) :
    ∃ l r, run files auth h s first = some l ∧
      OperationDelta.Change auth l ⟨c.asset,.transfer c.source c.destination (c.whole.toNat * 10^28)⟩ r ∧
      run files auth h r last = some t := by
  rw [← CodeMoveSpec.scaled correct kind yes]
  exact atSend ok done yes

theorem rollback (ok : Bundle files) (pre : run files auth h s first = some u)
    (bad : run files auth h u [c] = none) :
    run files auth h s (first ++ c :: last) = none ∧
    commit files auth h s (first ++ c :: last) = s := by
  rw [realized ok] at pre bad
  rw [realized ok,exact_commit ok]
  apply CodeMoveLedger.rollback pre
  cases eq : CodeMoveLedger.step auth h u c with
  | none => rfl
  | some y => simp [CodeMoveLedger.run,eq] at bad

theorem balances (ok : Bundle files) (paid : run files auth h s xs = some t)
    (a : Asset) (i : Fin n) :
    t.balance a i + CodeMoveLedger.volume Call.source h xs a i =
    s.balance a i + CodeMoveLedger.volume Call.destination h xs a i := by
  rw [realized ok] at paid
  exact CodeMoveLedger.wallets paid a i

theorem untouched (ok : Bundle files) {a : Asset} {i : Fin n}
    (miss : ∀ c ∈ xs, outcome h c = .send → a = selected h c →
      i ≠ c.source ∧ i ≠ c.destination) :
    (commit files auth h s xs).balance a i = s.balance a i := by
  rw [exact_commit ok]
  exact CodeMoveLedger.untouched miss

theorem privateWallets (ok : Bundle files) {view : Asset → Fin n → Prop}
    (initial : Agree view s t) (same : ∀ c ∈ xs, Reads h g c)
    (sources : ∀ c ∈ xs, outcome h c = .send → view (selected h c) c.source)
    (grant : ∀ c ∈ xs, outcome h c = .send → ∀ u v, Agree view u v →
      auth u (op h c) = other v (op h c)) :
    (run files auth h s xs).isSome = (run files other g t xs).isSome ∧
    Agree view (commit files auth h s xs) (commit files other g t xs) := by
  simp only [realized ok,exact_commit ok]
  exact CodeMoveLedger.private_wallets initial same sources grant

end SoraSwap.CodeC10Moves
