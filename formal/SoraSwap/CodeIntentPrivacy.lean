/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentReceipt
import SoraSwap.Privacy

/-!
Determine the ordered publications, symbolic outcome and payment proposal
using a redacted row. The public view's concrete return values are handled
separately by CodeIntentRead.
-/
namespace SoraSwap.CodeIntentPrivacy
open CodeIntentSelect (Frame select stored cost)
open CodeIntentBlocks (Action)
open CodeIntentMachine (Cell Event)
open CodeIntentReceipt (report resolve values effects Receipt)
open CodeIntentPlan (plan)
open CodePolicy (Loaded)
open Escrow (Row Offer)

variable {n : Nat}

def keep (f : Frame n) (r : Row n) : Row n :=
  let closed := r.result.map fun _ => Escrow.Receipt.mk f.custody 0 .cancelled
  match f.method with
  | .fill => ⟨⟨r.terms.owner,r.terms.asset,r.terms.amount,r.terms.expiry,
      .intent (stored r).output (stored r).minimum (stored r).bps 0⟩,0,closed⟩
  | .cancel => ⟨⟨r.terms.owner,r.terms.asset,r.terms.amount,0,.intent 0 0 0 0⟩,0,closed⟩
  | .state => r
  | _ => ⟨⟨f.custody,0,0,0,.intent 0 0 0 0⟩,0,none⟩

def mask (f : Frame n) : Frame n := {f with row := f.row.map (keep f)}

variable {x : Loaded} {f : Frame n}

theorem selected (f : Frame n) : select (mask f) = select f := by
  cases act : f.method <;> cases row : f.row <;>
    simp only [mask,keep,select,CodeIntentSelect.fill,CodeIntentSelect.create,CodeIntentSelect.cancel,
      act,row,cost,stored,Option.map_some,Option.map_none,Option.isSome_map]
  all_goals repeat' first | rfl | split | contradiction

theorem planned (f : Frame n) : effects (plan (mask f)) = effects (plan f) := by
  cases act : f.method <;> cases row : f.row <;>
    simp [mask,keep,plan,CodeIntentPlan.fill,CodeIntentPlan.create,CodeIntentPlan.cancel,
      act,row,cost,stored,effects,CodeIntentPlan.payments,CodeIntentExecution.closing]
  all_goals repeat' first | rfl | split | contradiction

theorem same_item {v : Cell} (pub : Event.publish v ∈ (CodeIntentSpec.spec (select f)).log) :
    resolve (mask f) v = resolve f v := by
  have bounded := Bool.and_eq_true_iff.mp (List.all_eq_true.mp CodeIntentFootprint.inspected
    _ (CodeIntentSpec.exhaustive (select f)))
  have mem := List.all_eq_true.mp (Bool.and_eq_true_iff.mp bounded.1).1 _ pub
  simp only [CodeIntentFootprint.allowed,CodeIntentSelect.entry,List.contains_iff_mem] at mem
  cases h : f.method <;> simp [h,CodeIntentFootprint.published] at mem <;>
    repeat' first | (obtain rfl|mem := mem) | (subst v) | rfl |
      (solve | simp [resolve,CodeIntentGuards.account,CodeIntentGuards.asset,
        CodeIntentGuards.quantity,mask,keep,h,stored,cost,CodeIntentSpec.net,CodeIntentSpec.fee,Function.comp_def])

def projected (f : Frame n) : Option (Receipt n) := do
  let r := CodeIntentSpec.spec (select f)
  let items ← (values r).mapM (resolve f)
  return ⟨r,items,effects (plan f)⟩

private theorem agree {α β : Type} {g h : α → Option β} {l : List α}
    (eq : ∀ x ∈ l, g x = h x) : l.mapM g = l.mapM h := by
  induction l with
  | nil => rfl
  | cons a b ih =>
    simp only [List.mapM_cons,eq a (by simp),ih (fun x m => eq x (by simp [m]))]

theorem disclosure (ok : CodeIntentImage.Checked x) :
    report x.file f = projected (mask f) := by
  have items : (values (CodeIntentSpec.spec (select f))).mapM (resolve (mask f)) =
      (values (CodeIntentSpec.spec (select f))).mapM (resolve f) := by
    apply agree
    intro v mem
    obtain ⟨e,hit,eq⟩ := List.mem_filterMap.mp mem
    cases e <;> simp at eq
    subst v
    exact same_item hit
  simp [report,projected,CodeIntentExecution.inspect,CodeIntentExecution.actual ok,
    CodeIntentPlan.proposed ok,selected,planned,items]

theorem independent (ok : CodeIntentImage.Checked x)
    (frames : Privacy.Secrets → Frame n)
    (same : ∀ i j, mask (frames i) = mask (frames j)) :
    ∀ i j, report x.file (frames i) = report x.file (frames j) := by
  intro i j
  rw [disclosure ok,disclosure ok,same i j]

open EscrowExecution (Call Context)
open Escrow (Config State)

def observe (file : CodeImage.File) (m : CodeIntentSelect.Registry) (c : Config n) (ctx : Context n)
    (s : State n) (i : Nat) (op : Call n) :=
  ((CodeIntentSelect.input m c ctx s i op).bind (fun u => report file u),
   (CodeIntentCommit.execute file m c ctx s i op).isSome)

theorem admission {m market : CodeIntentSelect.Registry} {c d : Config n} {ctx other : Context n} {s t : State n}
    {i : Nat} {op : Call n} (ok : CodeIntentImage.Checked x)
    (same : (CodeIntentSelect.input m c ctx s i op).map mask =
      (CodeIntentSelect.input market d other t i op).map mask) :
    observe x.file m c ctx s i op = observe x.file market d other t i op ↔
      (CodeIntentCommit.execute x.file m c ctx s i op).isSome =
      (CodeIntentCommit.execute x.file market d other t i op).isSome := by
  have eq := congrArg (fun u : Option (Frame n) => u.bind fun w => projected w) same
  simp only [Option.bind_map,Function.comp_def] at eq
  simp only [observe,disclosure ok,Prod.mk.injEq,eq,true_and]

end SoraSwap.CodeIntentPrivacy
