/- SPDX-License-Identifier: Apache-2.0 -/
import NativePath

/-!
Separate entry membership for empty notices from the nonempty batches.
Only the latter enter the journal. The permit replay still uses tags,
release notices and exposure notices before this information is omitted.
-/
namespace SoraSwap.NativePath

open NativeInput (Notice)
open AssetAccess (Entry)
open AssetPath (Rule kinds matchesRule)
open MultiSigner (Tag)

variable {n : Nat}

def posted (ns : List (Notice n)) : List (Entry × List (Ledger.Op n)) :=
  ns.filterMap fun
    | .invoke e _ (o :: ops) => some (e,o :: ops)
    | _ => none

def emptyCheck (table : List Rule) (ns : List (Notice n)) : Bool :=
  ns.all fun
    | .invoke e _ [] => table.any (fun r => decide (r.entry = e))
    | _ => true

theorem posted_nonempty (ns : List (Notice n)) : ∀ x ∈ posted ns, x.2 ≠ [] := by
  intro x mem
  obtain ⟨notice,_,h⟩ := List.mem_filterMap.mp mem
  cases notice with
  | invoke _ _ ops => cases ops <;> cases h <;> simp
  | _ => cases h

theorem posted_append (front rest : List (Notice n)) :
    posted (front ++ rest) = posted front ++ posted rest :=
  List.filterMap_append

theorem posted_empty (e : Entry) (tag : Option Tag) (ns : List (Notice n)) :
    posted (.invoke e tag [] :: ns) = posted ns := rfl

theorem posted_exposure (k : Nat) (ns : List (Notice n)) :
    posted (.exposure k :: ns) = posted ns := rfl

theorem posted_release (k : Nat) (req : CanonicalRequest.Request) (browser : Bool)
    (ns : List (Notice n)) : posted (.release k req browser :: ns) = posted ns := rfl

theorem posted_failed {s : Ledger.State n} {x : MultiSigner.Call n}
    (failed : Ledger.run x.inv.auth s x.inv.ops = none) (ys : List (SignerAudit.Input n)) :
    posted (NativeInput.capture s (.invoke x :: ys)) = posted (NativeInput.capture s ys) := by
  rw [NativeInput.capture,failed,posted_empty]

theorem posted_empty_success {s : Ledger.State n} {x : MultiSigner.Call n}
    (empty : x.inv.ops = []) (ys : List (SignerAudit.Input n)) :
    posted (NativeInput.capture s (.invoke x :: ys)) = posted (NativeInput.capture s ys) := by
  rw [NativeInput.capture,empty,Ledger.run,posted_empty]

theorem posted_tag (e : Entry) (left right : Option Tag) (ops : List (Ledger.Op n))
    (ns : List (Notice n)) :
    posted (.invoke e left ops :: ns) = posted (.invoke e right ops :: ns) := by
  cases ops <;> rfl

theorem emptyCheck_tag (table : List Rule) (e : Entry) (left right : Option Tag)
    (ops : List (Ledger.Op n)) (ns : List (Notice n)) :
    emptyCheck table (.invoke e left ops :: ns) = emptyCheck table (.invoke e right ops :: ns) := by
  cases ops <;> rfl

theorem split (table : List Rule) (ns : List (Notice n)) :
    AssetPath.review table (ns.filterMap observe) =
      (emptyCheck table ns && (posted ns).all (fun x => matchesRule table x.1 (kinds x.2))) := by
  induction ns with
  | nil => rfl
  | cons notice ns ih =>
    cases notice with
    | invoke e tag ops =>
      cases ops with
      | nil =>
        change (table.any (fun r => decide (r.entry = e)) &&
          AssetPath.review table (ns.filterMap observe)) = _
        rw [ih]
        exact (Bool.and_assoc ..).symm
      | cons o ops =>
        change (matchesRule table e (kinds (o :: ops)) &&
          AssetPath.review table (ns.filterMap observe)) = _
        rw [ih]
        exact Bool.and_left_comm ..
    | _ => exact ih

theorem posted_payments (ns : List (Notice n)) :
    posted ns = (ns.filterMap Notice.payment).map (fun x => (x.inv.entry,x.inv.ops)) := by
  induction ns with
  | nil => rfl
  | cons notice ns ih =>
    cases notice with
    | invoke e tag ops =>
      cases ops with
      | nil => exact ih
      | cons o ops => exact congrArg ((e,o :: ops) :: ·) ih
    | _ => exact ih

theorem journal {cfg : NativeDisclosure.Verification} {users : MultiSigner.Directory}
    {ns : List (Notice n)} {allowed : EffectAudit.Permits n}
    (ok : NativeInput.replay cfg.sha cfg.fields users ns allowed = true) :
    NativeInput.journal allowed ns = (posted ns).flatMap (fun x => x.2.map (x.1, ·)) := by
  rw [NativeInput.journal,EffectAudit.expected,posted_payments,List.flatMap_map,
    List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro y seen
  have pass := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 y seen
  cases tag : y.tag with
  | none => simp [EffectAudit.permitted,tag] at pass
  | some pair =>
    obtain ⟨k,req⟩ := pair
    simp only [EffectAudit.permitted,tag,Bool.and_eq_true,decide_eq_true_eq] at pass
    simp [pass.2]

end SoraSwap.NativePath
