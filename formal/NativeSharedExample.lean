/- SPDX-License-Identifier: Apache-2.0 -/
import NativeShared
import NativeDirectoryExample

/-!
A synthetic funding receipt and the same receipt with a
nonpaying credential alias. The prior finite packet cannot distinguish
a clean capture from a key disclosure on that alias. The full preflight
must run before projection.
-/
namespace SoraSwap.NativeSharedExample
open NativeIntent.Reserve (approval request resolver compiled)
open NativeReview.Reserve (word)
open NativeOwnerPayment (users encoding protect history)
open NativeOwnerDelivery (delivery)
open NativeDisclosure (verifier Receipt)
open NativeDisclosureExample (receipt)
open NativeScaleExamples (m)
open SignedFunding (start root unit)
open PermitFunding (people payment)
open NativeDirectory.Reserve (window passed Settlement linked)
open NativeShared (audit check reduce)
open NativeFunding (transfer)
open NativeCompact (Record)
open CoverExecution (Controls)
open AssetAccess (Entry)
open AssetPath (Rule)
open AssetIntent (Ticket)
open NativeContinuity (Window)
open NativeInput (Notice)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

variable {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function} {e : Entry}

def exposure (e : Entry) : Receipt 2 :=
  {receipt e with notices := .exposure 1 :: (receipt e).notices}

def alternate (e : Entry) := NativeCompact.Reserve.other request (receipt e)
def browser (e : Entry) : Receipt 2 :=
  {receipt e with notices := .release 1 request true :: (receipt e).notices}

theorem original (e : Entry) :
    NativeFinite.reduce (verifier people) users [approval] (exposure e) =
      NativeFinite.reduce (verifier people) users [approval] (receipt e) ∧
    NativeFinite.reduce (verifier people) users [approval] (alternate e) =
      NativeFinite.reduce (verifier people) users [approval] (receipt e) :=
  ⟨rfl,rfl⟩

theorem guard (e : Entry) :
    check (verifier people) (receipt e).notices = true ∧
    check (verifier people) (exposure e).notices = false ∧
    check (verifier people) (alternate e).notices = false ∧
    check (verifier people) (browser e).notices = true := by
  let x := NativeOwnerPayment.request e (NativeOwnerPayment.accepted delivery)
  have input : (receipt e).notices =
      [.release 0 request true,.invoke e x.tag [payment]] := rfl
  have tag : x.tag = some (0,NativeOwnerPayment.accepted delivery) := rfl
  have req : (NativeOwnerPayment.accepted delivery).val = request := rfl
  have keys : people.verification 1 = people.verification 0 := rfl
  have hashes : people.sha 1 = people.sha 0 := rfl
  simp only [exposure,alternate,browser,NativeCompact.Reserve.other,input,tag]
  simp [check,NativeContinuity.payments,verifier,SharedCheck.check,SharedCheck.guard,
    List.filterMap_cons,SharedCheck.safe,Notice.timing,Notice.payment,PostedHistory.batch,req,keys,hashes]

def budget (q : Nat) : NativeShared.Limit 2 :=
  ⟨people.verification 0,7,0,[request,request],fun _ => q⟩

theorem single (q : Nat) : SharedBudget.cap (budget q).requests (budget q).amount = q := by
  have once (r : CanonicalRequest.Request) : [r,r].eraseDups = [r] := by
    simp [List.eraseDups_cons]
  simp [SharedBudget.cap,budget,once]

theorem limits (e : Entry) (q : Nat) :
    NativeShared.within (verifier people) request.network users resolver
      (NativeIntentFocus.select (receipt e).notices [approval]) (budget q) = true ↔ unit ≤ q := by
  have needed : NativeIntentFocus.needed (receipt e).notices approval = true := by
    rw [NativeIntentFocus.needed,List.any_eq_true]
    refine ⟨NativeInput.eraseAdmission (NativeOwnerPayment.request e
        (NativeOwnerPayment.accepted delivery)),.head _,?_⟩
    exact decide_eq_true (show approval.ticket.key = 0 ∧
      approval.ticket.request = (NativeOwnerPayment.accepted delivery).val from ⟨rfl,rfl⟩)
  rw [NativeIntentFocus.select,List.filter_cons_of_pos needed,List.filter_nil]
  have key : (verifier people).verification approval.ticket.key = (budget q).key := rfl
  have payer : SharedBudget.gross (budget q).asset (budget q).account [payment] = unit := rfl
  have pos : unit ≠ 0 := by decide +kernel
  have req : approval.ticket.request = request := rfl
  simp only [NativeShared.within,SharedBudget.check,List.all_cons,key,ite_true,compiled,payer]
  simp [budget,pos,req]

def run (table : List Rule) (fs : List AssetBinding.Function) (w : Window 2)
    (v : Ticket → SwapIntent.Venue 2) (h : Ticket → N3xIntent.Snapshot 2)
    (pad : NativeFinite.Defaults) (q : Nat) (x : Receipt 2) :=
  NativeShared.enforce table fs true request.network resolver word w 369 encoding protect m v h pad [budget q]
    (reduce (verifier people) users [approval] x)

def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out, NativeCompact.inspect table out = true ∧
    ∀ k v h, Settlement entries table fs e out k v h ∧
      NativeShared.Covered request.network users resolver
        (NativeIntentFocus.select (receipt e).notices [approval]) start (history e delivery)
        369 encoding protect m [] transfer [] ∧
      ∀ v' h' pad,
        let f := run table fs (window k v h) v' h' pad
        f unit (receipt e) = some out ∧ f (unit - 1) (receipt e) = none ∧
        f unit (exposure e) = none ∧ f unit (alternate e) = none ∧
        f unit (browser e) = some out

theorem verified (prior : NativeReview.Reserve.Example entries table fs)
    (full : NativeContinuity.Checked entries table fs) :
    Example entries table fs := by
  obtain ⟨e,mem,name,out,inspected,each⟩ := prior
  refine ⟨e,mem,name,out,inspected,?_⟩
  intro k v h
  obtain ⟨made,_,_,_⟩ := each v h
  have pass := (passed name k v h).1
  let w := window k v h
  have ok : NativeContinuity.audit table fs true (verifier people) request.network users resolver
      word w [approval] 369 encoding protect m (receipt e) = some out := by
    rw [NativeContinuity.audit]
    exact (ite_eq_left pass).trans made
  have result := linked full out k v h ok
  refine ⟨result,?_,?_⟩
  · obtain ⟨_,_,z,_,_,_,_,_,_,link,_⟩ := result
    have shared : SharedCheck.accepted start (history e delivery) = true :=
      (NativeShared.actual start (history e delivery)).symm.trans (guard e).1
    exact NativeShared.covered (p := people) (fun _ _ _ _ _ => rfl) (fun _ => rfl) shared link
  · intro v' h' pad
    have positive : run table fs w v' h' pad unit (receipt e) = some out := by
      unfold run
      rw [NativeShared.enforce_eq _ _ _ _ (fun _ => rfl), NativeShared.constrained]
      have yes := (limits e unit).mpr (Nat.le_refl _)
      rw [List.all_cons,yes,List.all_nil,ite_eq_left (show (true && true) = true from rfl),
        audit,ite_eq_left (guard e).1]
      exact ok
    refine ⟨positive,?_,?_,?_,?_⟩
    · have no := Bool.eq_false_iff.mpr (mt (limits e (unit - 1)).mp (by decide +kernel))
      unfold run
      rw [NativeShared.enforce_eq _ _ _ _ (fun _ => rfl),NativeShared.constrained,List.all_cons,no]
      rfl
    · unfold run
      rw [reduce, ite_eq_right (Bool.eq_false_iff.mp (guard e).2.1)]
      rfl
    · unfold run
      rw [reduce, ite_eq_right (Bool.eq_false_iff.mp (guard e).2.2.1)]
      rfl
    · have same : reduce (verifier people) users [approval] (browser e) =
          reduce (verifier people) users [approval] (receipt e) := by
        rw [reduce,reduce,ite_eq_left (guard e).2.2.2,ite_eq_left (guard e).1]
        rfl
      unfold run at positive ⊢
      rw [same]
      exact positive

end SoraSwap.NativeSharedExample
