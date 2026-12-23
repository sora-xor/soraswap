/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMoveReceipt

/-!
Stop the receipt stream at the first explicit abort or ledger refusal.
The failing call has a receipt. Later calls do not. A missing image or
invalid packet is distinct from either modeled outcome.
-/
namespace SoraSwap.CodeMoveHistory
open CodeMoveSpec
open CodeMoveImage (Bundle)
open CodeMoveBatch (observe dispatch)
open CodeMoveReceipt (Receipt capture projected)
open CodeMoveLedger (Reads Agree)
open Ledger (State Asset Admit)
open CodePolicy (Loaded)

variable {n : Nat} {files more : List Loaded} {h g : Host} {c : Call n}
  {xs : List (Call n)} {auth other : Admit n} {s t : State n} {view : Asset → Fin n → Prop}

def advance (files : List Loaded) (auth : Admit n) (h : Host) (s : State n) (c : Call n) :=
  (dispatch files h c).bind (Ledger.run auth s)

def walk (files : List Loaded) (auth : Admit n) (h : Host) (s : State n) :
    List (Call n) → Option (List (Receipt n) × Option (State n))
  | [] => some ([],some s)
  | c :: cs => do
    let row ← capture files h c
    match advance files auth h s c with
    | none => return ([row],none)
    | some u =>
      let (rows,final) ← walk files auth h u cs
      return (row :: rows,final)

def reports (auth : Admit n) (h : Host) (s : State n) : List (Call n) → List (Receipt n)
  | [] => []
  | c :: cs => projected h c :: match CodeMoveLedger.step auth h s c with
    | none => []
    | some u => reports auth h u cs

theorem advanced (ok : Bundle files) :
    advance files auth h s c = CodeMoveLedger.step auth h s c := by
  rw [advance,CodeMoveBatch.dispatched ok,CodeMoveDecode.proposal,CodeMoveLedger.step]
  cases outcome h c with
  | reject | skip => rfl
  | send =>
    simp only [Option.bind_some,Ledger.run]
    cases Ledger.step auth s (op h c) <;> rfl

theorem walked (ok : Bundle files) :
    walk files auth h s xs = some (reports auth h s xs,CodeMoveBatch.run files auth h s xs) := by
  rw [CodeMoveBatch.realized ok]
  induction xs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [walk,reports,CodeMoveLedger.run,CodeMoveReceipt.captured ok,advanced ok]
    cases CodeMoveLedger.step auth h s c with
    | none => rfl
    | some u => simp [ih]

theorem same_receipt (same : Reads h g c) : projected h c = projected g c := by
  have pre : CodeMoveReceipt.before h c = CodeMoveReceipt.before g c := by
    cases k : c.kind <;> simp [CodeMoveReceipt.before,k]
    simp only [Reads,k] at same
    cases e : h.asset c.market
    · simp [← same.1,e]
    · simp [← same.1,← same.2.1 e,e]
  obtain ⟨branch,pay⟩ := CodeMoveLedger.reads same
  rw [projected,projected,← branch,pre]
  cases e : outcome h c with
  | skip | reject => rfl
  | send =>
    have eq := pay e
    simp [op] at eq
    rw [pay e,eq.1,eq.2]

def Visible (view : Asset → Fin n → Prop) (auth other : Admit n) (h g : Host) (xs : List (Call n)) :=
  ∀ c ∈ xs, Reads h g c ∧ (outcome h c = .send → view (selected h c) c.source ∧
    ∀ u v, Agree view u v → auth u (op h c) = other v (op h c))

theorem same_reports (initial : Agree view s t) (seen : Visible view auth other h g xs) :
    reports auth h s xs = reports other g t xs := by
  induction xs generalizing s t with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨same,grant⟩ := seen c (.head _)
    have next := CodeMoveLedger.private_wallets (h := h) (g := g) (xs := [c])
      (auth := auth) (other := other) initial
      (by simpa using same) (by simpa using fun yes => (grant yes).1)
      (by simpa using fun yes => (grant yes).2)
    rw [reports,reports,same_receipt same]
    simp only [CodeMoveLedger.commit,CodeMoveLedger.run] at next
    cases a : CodeMoveLedger.step auth h s c <;>
      cases b : CodeMoveLedger.step other g t c <;> simp [a,b] at next ⊢
    apply ih next
    exact fun z hit => seen z (.tail _ hit)

theorem private_history (first : Bundle files) (second : Bundle more)
    (initial : Agree view s t) (seen : Visible view auth other h g xs) :
    (walk files auth h s xs).map (fun r => (r.1,r.2.isSome)) =
      (walk more other g t xs).map (fun r => (r.1,r.2.isSome)) ∧
    Agree view (CodeMoveBatch.commit files auth h s xs) (CodeMoveBatch.commit more other g t xs) := by
  obtain ⟨status,final⟩ := CodeMoveLedger.private_wallets (auth := auth) (other := other)
    (xs := xs) (h := h) (g := g) initial (fun z hit => (seen z hit).1)
    (fun z hit yes => ((seen z hit).2 yes).1) (fun z hit yes => ((seen z hit).2 yes).2)
  rw [walked first,walked second,CodeMoveBatch.realized first,CodeMoveBatch.realized second,
    CodeMoveBatch.exact_commit first,CodeMoveBatch.exact_commit second]
  exact ⟨by simp [same_reports initial seen,status],final⟩

end SoraSwap.CodeMoveHistory
