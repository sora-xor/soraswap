/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorReceipt
import SoraSwap.Privacy
import SoraSwap.CodeOperatorHistory

/-!
Determine the ordered publications, symbolic outcome and payment proposal
using a redacted row. The public view's concrete return values are handled
separately by CodeOperatorRead.
-/
namespace SoraSwap.CodeOperatorPrivacy
open CodeOperatorSelect (Frame select)
open CodeOperatorBlocks (Action)
open CodeOperatorMachine (Cell Event)
open CodeOperatorReceipt (report resolve values effects Receipt)
open CodeOperatorExecution (dry)
open CodePolicy (Loaded)
open OperatorExecution (Service State)
open CodeOperatorSpec (key value)

variable {n : Nat}

def keep (a : Fin n) (m : Action) (r : Service n) : Service n :=
  let t := r.terms
  let u := r.funds
  let blank : OperatorExecution.Terms n := ⟨a,0,a,0,a,0⟩
  let empty := Staking.Operator.initial
  match m with
  | .bond =>
    ⟨{blank with owner := t.owner,bond := t.bond,bondVault := t.bondVault,minimum := t.minimum},
     {empty with bonded := u.bonded,healthy := u.healthy},0⟩
  | .request =>
    ⟨{blank with owner := t.owner,bond := t.bond,minimum := t.minimum},
     {empty with bonded := u.bonded,pending := u.pending,due := u.due},0⟩
  | .withdraw =>
    ⟨{blank with owner := t.owner,bond := t.bond,bondVault := t.bondVault},
     {empty with pending := u.pending,due := u.due},0⟩
  | .heartbeat =>
    ⟨{blank with owner := t.owner,minimum := t.minimum},{empty with bonded := u.bonded},r.last⟩
  | .accrue => ⟨{blank with fee := t.fee,feeVault := t.feeVault},empty,0⟩
  | .claim =>
    ⟨{blank with owner := t.owner,fee := t.fee,feeVault := t.feeVault},
     {empty with fees := u.fees,jailed := u.jailed},0⟩
  | .unbond => ⟨blank,{empty with pending := u.pending,due := u.due},0⟩
  | _ => ⟨blank,empty,0⟩

def mask (f : Frame n) : Frame n := {f with row := f.row.map (keep f.actor f.method)}

variable {x : Loaded} {f : Frame n}

theorem selected (f : Frame n) : select (mask f) = select f := by
  cases act : f.method <;> cases row : f.row <;>
    simp [mask,keep,select,act,row,CodeOperatorSelect.registration,CodeOperatorSelect.delay,
      CodeOperatorSelect.bond,CodeOperatorSelect.request,CodeOperatorSelect.recorded,
      CodeOperatorSelect.withdraw,CodeOperatorSelect.claim,CodeOperatorSelect.heartbeat,
      CodeOperatorSelect.accrual,Frame.previous]

theorem planned (f : Frame n) : effects (dry (mask f)) = effects (dry f) := by
  rw [dry,dry,selected]
  have method := CodeOperatorSelect.entry f
  generalize select f = p at method ⊢
  obtain ⟨m,a,t,c,q,s,h,d,row,found,digits⟩ := f
  change p.action = m at method
  subst m
  cases p <;> try rfl
  all_goals rename_i reason; cases reason <;> try rfl
  all_goals cases row <;> try rfl
  all_goals rename_i _ _ configured _ _
  all_goals cases configured <;> cases d <;> rfl

theorem same_item {v : Cell} (pub : Event.publish v ∈ (CodeOperatorSpec.spec (select f)).log) :
    resolve (mask f) v = resolve f v := by
  have bounded := Bool.and_eq_true_iff.mp (List.all_eq_true.mp CodeOperatorFootprint.inspected
    _ (CodeOperatorSpec.exhaustive (select f)))
  have mem := List.all_eq_true.mp (Bool.and_eq_true_iff.mp bounded.1).1 _ pub
  simp only [CodeOperatorFootprint.allowed,CodeOperatorSelect.entry,List.contains_iff_mem] at mem
  cases h : f.method <;> simp [h,CodeOperatorFootprint.published] at mem <;>
    repeat' first | (obtain rfl|mem := mem) | (subst v) | rfl |
      (solve | cases row : f.row <;> simp [resolve,mask,keep,h,value,key,row])

def projected (f : Frame n) : Option (Receipt n) := do
  let r := CodeOperatorSpec.spec (select f)
  let items ← (values r).mapM (resolve f)
  return ⟨r,items,effects (dry f)⟩

private theorem agree {α β : Type} {g h : α → Option β} {l : List α}
    (eq : ∀ x ∈ l, g x = h x) : l.mapM g = l.mapM h := by
  induction l with
  | nil => rfl
  | cons a b ih =>
    simp only [List.mapM_cons,eq a (by simp),ih (fun x m => eq x (by simp [m]))]

theorem disclosure (ok : CodeOperatorImage.Checked x) :
    report x.file f = projected (mask f) := by
  have items : (values (CodeOperatorSpec.spec (select f))).mapM (resolve (mask f)) =
      (values (CodeOperatorSpec.spec (select f))).mapM (resolve f) := by
    apply agree
    intro v mem
    obtain ⟨e,hit,eq⟩ := List.mem_filterMap.mp mem
    cases e <;> simp at eq
    subst v
    exact same_item hit
  simp [report,projected,CodeOperatorRuntime.actual ok,
    CodeOperatorRuntime.planned ok,selected,planned,items]

theorem independent (ok : CodeOperatorImage.Checked x)
    (frames : Privacy.Secrets → Frame n)
    (same : ∀ i j, mask (frames i) = mask (frames j)) :
    ∀ i j, report x.file (frames i) = report x.file (frames j) := by
  intro i j
  rw [disclosure ok,disclosure ok,same i j]

open CodeOperatorHistory (Attempt)
open CodeOperatorSelect (input Registry)
open OperatorExecution.Projection (role)

variable {m : Nat}

def observe (file : CodeImage.File) (assets : Registry) (s : State n m) (a : Attempt n m) :=
  (if a.ctx.granted (role a.call) then report file (input assets a.ctx s a.call) else none,
   (CodeOperatorCommit.execute file assets a.ctx s a.call).isSome)

theorem admission {s t : State n m} {a b : Attempt n m} {d g : Registry}
    (ok : CodeOperatorImage.Checked x)
    (grant : a.ctx.granted (role a.call) = b.ctx.granted (role b.call))
    (same : mask (input d a.ctx s a.call) = mask (input g b.ctx t b.call)) :
    observe x.file d s a = observe x.file g t b ↔
      (CodeOperatorCommit.execute x.file d a.ctx s a.call).isSome =
      (CodeOperatorCommit.execute x.file g b.ctx t b.call).isSome := by
  simp only [observe,grant,disclosure ok,same,Prod.mk.injEq,true_and]

end SoraSwap.CodeOperatorPrivacy
