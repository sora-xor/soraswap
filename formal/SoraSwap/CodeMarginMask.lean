/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginPublic

/-! An operation-specific upper bound on observable account data.
Views have their own concrete value interpretation. Writes stay private
to this model of the audience for host publications and payments. -/
namespace SoraSwap.CodeMarginMask
open CodeMarginBlocks (Action)
open CodeMarginSelect (Frame select)
open CodeMarginExecution (dry)
open CodeMarginPublic (resolve values effects Receipt collateral exposure)
open CodeMarginMachine (Cell Event)
open CodeMarginSpec (spec value key owed)
open MarginExecution (Account)

variable {n : Nat} {f : Frame n}

def keep (a : Fin n) (m : Action) (x : Account n) : Account n :=
  match m with
  | .health => {x with owner := a,approval := 0}
  | .approval => ⟨a,0,0,x.approval,0,0⟩
  | .deposit | .withdraw => ⟨x.owner,x.collateral,x.exposure,0,0,0⟩
  | .approve => ⟨x.owner,0,x.exposure,0,0,0⟩
  | .lock => ⟨a,x.collateral,x.exposure,x.approval,0,0⟩
  | .release => ⟨a,x.collateral,x.exposure,0,0,0⟩
  | .liquidate => ⟨a,x.collateral,x.exposure,0,x.healthBps,0⟩
  | _ => ⟨a,0,0,0,0,0⟩

def mask (f : Frame n) : Frame n := {f with row := f.row.map (keep f.actor f.method)}

theorem selected (f : Frame n) : select (mask f) = select f := by
  cases act : f.method <;> cases row : f.row <;>
    simp [mask,keep,select,act,row,CodeMarginSelect.register,CodeMarginSelect.configure,
      CodeMarginSelect.deposit,CodeMarginSelect.withdraw,CodeMarginSelect.approve,
      CodeMarginSelect.lock,CodeMarginSelect.release,CodeMarginSelect.liquidate,Frame.approved]

theorem planned (f : Frame n) : effects (dry (mask f)) = effects (dry f) := by
  rw [dry,dry,selected]
  have method := CodeMarginSelect.entry f
  generalize select f = p at method ⊢
  obtain ⟨m,a,c,l,row,z,q,r,t,g,u,b,s,h,k⟩ := f
  change p.action = m at method
  subst m
  cases p <;> try rfl
  all_goals rename_i reason; cases reason <;> try rfl
  all_goals cases row <;> try rfl
  all_goals rename_i last _; cases last <;> try rfl
  all_goals rename_i capped _; cases capped <;> rfl


theorem same_item {v : Cell} (pub : Event.publish v ∈ (spec (select f)).log) :
    resolve (mask f) v = resolve f v := by
  have mem := CodeMarginPublic.listed pub
  cases h : f.method <;> simp [h,CodeMarginFootprint.published] at mem <;>
    repeat' first | (obtain rfl|mem := mem) | (subst v) | rfl |
      (solve | cases row : f.row <;> simp [resolve,mask,keep,h,value,key,owed,row,collateral,exposure])

def projected (f : Frame n) : Option (Receipt n) := do
  let r := CodeMarginSpec.spec (select f)
  let items ← (values r).mapM (resolve f)
  return ⟨r,items,effects (dry f)⟩

private theorem agree {α β : Type} {g h : α → Option β} {l : List α}
    (eq : ∀ x ∈ l, g x = h x) : l.mapM g = l.mapM h := by
  induction l with
  | nil => rfl
  | cons a b ih =>
    simp only [List.mapM_cons,eq a (by simp),ih (fun x m => eq x (by simp [m]))]

theorem limited (f : Frame n) : projected (mask f) = projected f := by
  have items : (values (spec (select f))).mapM (resolve (mask f)) =
      (values (spec (select f))).mapM (resolve f) := by
    apply agree
    intro v mem
    obtain ⟨e,hit,eq⟩ := List.mem_filterMap.mp mem
    cases e <;> simp at eq
    subst v
    exact same_item hit
  simp [projected,selected,planned,items]

end SoraSwap.CodeMarginMask
