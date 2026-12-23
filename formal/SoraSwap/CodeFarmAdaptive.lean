/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmSession

/-! A plan can inspect earlier receipts and views before choosing the
next operation. Agreement is required only on possible calls in scope. -/
namespace SoraSwap.CodeFarmAdaptive
open CodeFarmScope (Scope visible)
open CodeFarmFunds (Same Agreement)
open CodeFarmSession (allowed Call Receipt step preserve)
open CodeFarmClaim (Host Accurate)
open CodeFarmViews (Query Answer)
open FarmCalls (Snapshot)
open FarmCustody (Venue)
open CodePolicy (Loaded)

variable {n : Nat}

inductive Response (n : Nat) where
  | view (q : Query) (data : Option (Answer n))
  | writer (a : Call n) (receipt : Receipt n)

inductive Plan (n : Nat) (b : Scope n) where
  | done
  | read (q : Query) (within : visible b q) (next : Option (Answer n) → Plan n b)
  | write (a : Call n) (within : allowed b a.actor a.action) (next : Receipt n → Plan n b)

abbrev Policy (n : Nat) := Snapshot n → Call n → Ledger.Admit n

variable {b : Scope n} {v : Venue n} {s t : Snapshot n} {u w : Policy n}

def Compatible (b : Scope n) (v : Venue n) (u w : Policy n) :=
  ∀ s t, Same b v s t → ∀ a : Call n, allowed b a.actor a.action →
    Agreement b v s.ledger t.ledger (u s a) (w t a)

def collect (file : CodeImage.File) (g : Host) (v : Venue n) (grant : Policy n) (s : Snapshot n) :
    Plan n b → List (Response n)
  | .done => []
  | .read q _ next =>
    let data := CodeFarmViews.read file v s g.stored q
    .view q data :: collect file g v grant s (next data)
  | .write a _ next =>
    let (receipt,z) := step file g v s a (grant s a)
    .writer a receipt :: collect file g v grant z (next receipt)

theorem independent {x y : Loaded} (left : CodeFarmImage.Checked x) (right : CodeFarmImage.Checked y)
    {g j : Host} (first : Accurate g v) (second : Accurate j v)
    (same : Same b v s t) (compatible : Compatible b v u w)
    (vault : b.payer v.treasury) (plan : Plan n b) :
    collect x.file g v u s plan = collect y.file j v w t plan := by
  induction plan generalizing s t with
  | done => rfl
  | read q access _ ih =>
    simp only [collect,CodeFarmScope.read left right same.book v g.stored j.stored q access]
    exact congrArg (List.cons _) (ih _ same)
  | write a access _ ih =>
    obtain ⟨eq,later⟩ := preserve left right first second same (compatible s t same a access) vault a access
    simp only [collect,eq]
    exact congrArg (List.cons _) (ih _ later)

theorem constant (authorize : Call n → Ledger.Op n → Bool) (b : Scope n) (v : Venue n) :
    Compatible b v (fun _ a _ => authorize a) (fun _ a _ => authorize a) := by
  intro _ _ _ _ _ _ _ _ _ _ _
  rfl

end SoraSwap.CodeFarmAdaptive
