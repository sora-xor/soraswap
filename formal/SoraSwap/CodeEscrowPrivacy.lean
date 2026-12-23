/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEscrowReceipt
import SoraSwap.Privacy

/-!
Determine the ordered publications, symbolic outcome and payment proposal
using a redacted row. The public view's concrete return values are handled
separately by CodeEscrowRead. Raw trigger JSON is an observable input.
-/
namespace SoraSwap.CodeEscrowPrivacy
open CodeEscrowSelect (Frame select stored)
open CodeEscrowBlocks (Action)
open CodeEscrowMachine (Cell Event)
open CodeEscrowReceipt (report resolve values effects Receipt)
open CodeEscrowPlan (plan)
open CodePolicy (Loaded)
open SigningFiles (Bytes)
open Escrow (Row Offer)

variable {n : Nat}

def mask (f : Frame n) : Frame n :=
  {f with row := f.row.map fun r =>
    let offer : Offer n := match f.method with
      | .accept | .trigger =>
        ⟨f.custody,r.terms.asset,r.terms.amount,r.terms.expiry,.escrow (stored r).1 (stored r).2⟩
      | .refund => ⟨r.terms.owner,r.terms.asset,r.terms.amount,r.terms.expiry,.escrow f.custody 0⟩
      | .cancel => ⟨r.terms.owner,r.terms.asset,r.terms.amount,0,.escrow f.custody 0⟩
      | _ => ⟨f.custody,0,0,0,.escrow f.custody 0⟩
    let closed := match f.method with
      | .accept | .trigger | .refund | .cancel =>
        r.result.map fun _ => Escrow.Receipt.mk f.custody 0 .cancelled
      | _ => none
    ⟨offer,0,closed⟩}

variable {x : Loaded} {f : Frame n} {event : Bytes}

theorem selected (f : Frame n) : select (mask f) = select f := by
  cases act : f.method <;> cases row : f.row <;> cases ev : f.eventCode <;>
    simp [mask,select,CodeEscrowSelect.take,CodeEscrowSelect.create,CodeEscrowSelect.cancel,
      CodeEscrowSelect.refund,act,row,ev,stored]

theorem planned (f : Frame n) : effects (plan (mask f)) = effects (plan f) := by
  cases row : f.row
  case' some r => cases k : r.terms.kind
  all_goals
    cases act : f.method <;> cases ev : f.eventCode <;>
      simp [mask,plan,CodeEscrowPlan.take,CodeEscrowPlan.opening,CodeEscrowPlan.cancel,
        CodeEscrowPlan.refund,CodeEscrowPlan.release,stored, *]
  all_goals repeat' first | rfl | split | contradiction
  all_goals simp [*] <;> rfl

theorem same_item {v : Cell} (pub : Event.publish v ∈ (CodeEscrowSpec.spec (select f)).log) :
    resolve (mask f) event v = resolve f event v := by
  have bounded := Bool.and_eq_true_iff.mp (List.all_eq_true.mp CodeEscrowFootprint.inspected
    _ (CodeEscrowSpec.exhaustive (select f)))
  have mem := List.all_eq_true.mp (Bool.and_eq_true_iff.mp bounded.1).1 _ pub
  simp only [CodeEscrowFootprint.allowed,CodeEscrowSelect.entry,List.contains_iff_mem] at mem
  cases h : f.method <;> simp [h,CodeEscrowFootprint.published] at mem <;>
    repeat' first | (obtain rfl|mem := mem) | (subst v) | rfl |
      (solve | simp [resolve,CodeEscrowGuards.account,CodeEscrowDecode.asset,
        CodeEscrowDecode.quantity,mask,h,stored,Function.comp_def])

def projected (f : Frame n) (event : Bytes) : Option (Receipt n) := do
  let r := CodeEscrowSpec.spec (select f)
  let items ← (values r).mapM (resolve f event)
  return ⟨r,items,effects (plan f)⟩

private theorem agree {α β : Type} {g h : α → Option β} {l : List α}
    (eq : ∀ x ∈ l, g x = h x) : l.mapM g = l.mapM h := by
  induction l with
  | nil => rfl
  | cons a b ih =>
    simp only [List.mapM_cons,eq a (by simp),ih (fun x m => eq x (by simp [m]))]

theorem disclosure (ok : CodeEscrowImage.Checked x) :
    report x.file f event = projected (mask f) event := by
  have items : (values (CodeEscrowSpec.spec (select f))).mapM (resolve (mask f) event) =
      (values (CodeEscrowSpec.spec (select f))).mapM (resolve f event) := by
    apply agree
    intro v mem
    obtain ⟨e,hit,eq⟩ := List.mem_filterMap.mp mem
    cases e <;> simp at eq
    subst v
    exact same_item hit
  simp [report,projected,CodeEscrowDecode.inspect,CodeEscrowGuards.actual ok,
    CodeEscrowPlan.proposed ok,selected,planned,items]

theorem independent (ok : CodeEscrowImage.Checked x)
    (frames : Privacy.Secrets → Frame n) (event : Bytes)
    (same : ∀ i j, mask (frames i) = mask (frames j)) :
    ∀ i j, report x.file (frames i) event = report x.file (frames j) event := by
  intro i j
  rw [disclosure ok,disclosure ok,same i j]

open EscrowExecution (Call Context)
open Escrow (Config State)

def observe (file : CodeImage.File) (c : Config n) (ctx : Context n)
    (s : State n) (i : Nat) (op : Call n) (event : Bytes) :=
  ((CodeEscrowSelect.input c ctx s i op).bind (fun u => report file u event),
   (CodeEscrowCommit.execute file c ctx s i op).isSome)

theorem admission {c d : Config n} {ctx other : Context n} {s t : State n}
    {i : Nat} {op : Call n} (ok : CodeEscrowImage.Checked x)
    (same : (CodeEscrowSelect.input c ctx s i op).map mask =
      (CodeEscrowSelect.input d other t i op).map mask) :
    observe x.file c ctx s i op event = observe x.file d other t i op event ↔
      (CodeEscrowCommit.execute x.file c ctx s i op).isSome =
      (CodeEscrowCommit.execute x.file d other t i op).isSome := by
  have eq := congrArg (fun u : Option (Frame n) => u.bind fun w => projected w event) same
  simp only [Option.bind_map,Function.comp_def] at eq
  simp only [observe,disclosure ok,Prod.mk.injEq,eq,true_and]

end SoraSwap.CodeEscrowPrivacy
