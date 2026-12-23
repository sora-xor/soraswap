/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Handlers

/-!
Optional direct ownership for positive principal debits. The retained
authority is compared with the debited account, including on a transfer
back to itself. Missing principal events fail closed. The policy alone
does not authenticate a frame or authorize a handler.
-/
namespace SoraSwap.NativeC10Owners

open Iroha (AccountId)
open CodeC10HostQueue (Effect)
open NativeScale (Layout)
open NativeC10Routing (Domains actor dispatch)
open NativeC10Host (event)
open NativeC10Handlers (Handled)
open NativeProgram (Store Call Step)
open NativeDirect (Row direct)
open NativeOwnerRules (controls controls_iff)
open NativeWallet (paid)
open Native.Principal (Authorized Privileged)

variable {n : Nat}

def permits (m : Layout n) (protect : AccountId → Bool) (e : Effect n) : Bool :=
  (event m e.instruction).any (controls protect (actor e))

def owners (m : Layout n) (protect : AccountId → Bool) (es : List (Effect n)) : Bool :=
  es.all (permits m protect)

variable {m : Layout n} {protect : AccountId → Bool} {d : Domains}
  {w v : Store} {es : List (Effect n)} {e : Effect n} {cs : List Call} {rs : List Row}

theorem checked (h : Handled m d w es cs rs v) :
    owners m protect es = true ↔ direct protect rs = true := by
  induction h with
  | done => rfl
  | cons hit scope step _ ih =>
    simp only [owners,direct] at ih ⊢
    simp only [List.all_cons,Bool.and_eq_true,ih]
    rw [permits,NativeC10Routing.principal hit scope step,Option.any_some,step.actor,
      (NativeC10Routing.properties hit).1]

theorem owners_iff :
    owners m protect es = true ↔
      ∀ e ∈ es, ∃ op, event m e.instruction = some op ∧
        ∀ k, 0 < paid k op → protect k.account = true → k.account = actor e := by
  simp only [owners,List.all_eq_true,permits,Option.any_eq_true,controls_iff]

/-- Identify the first refusal, even before any handler has run. -/
theorem first :
    owners m protect es = false ↔
      ∃ left e right, es = left ++ e :: right ∧ owners m protect left = true ∧
        permits m protect e = false := by
  constructor
  · induction es with
    | nil => intro h; contradiction
    | cons e es ih =>
      intro fail
      cases hit : permits m protect e with
      | false => exact ⟨[],e,es,rfl,rfl,hit⟩
      | true =>
        have later : owners m protect es = false := by
          simpa only [owners,List.all_cons,hit,Bool.true_and] using fail
        obtain ⟨left,x,right,rfl,good,bad⟩ := ih later
        refine ⟨e :: left,x,right,rfl,?_,bad⟩
        exact Bool.and_eq_true_iff.mpr ⟨hit,good⟩
  · rintro ⟨left,x,right,rfl,_,bad⟩
    simp [owners,List.all_append,bad]

theorem cause :
    permits m protect e = false ↔
      event m e.instruction = none ∨
      ∃ op k, event m e.instruction = some op ∧ 0 < paid k op ∧
        protect k.account = true ∧ actor e ≠ k.account := by
  cases hit : event m e.instruction with
  | none => simp [permits,hit]
  | some op =>
    simp only [permits,hit,Option.any_some,Bool.eq_false_iff,ne_eq,controls_iff]
    constructor
    · intro denied
      refine Or.inr ?_
      apply Classical.byContradiction
      intro missing
      apply denied
      intro k cost guard
      exact Classical.byContradiction fun diff =>
        missing ⟨op,k,rfl,cost,guard,Ne.symm diff⟩
    · rintro (bad | ⟨_,k,eq,cost,guard,diff⟩) good
      · contradiction
      · cases eq
        exact diff (good k cost guard).symm

/-- For a handled batch the first refusal is an actual protected debit.
The same occurrence in the native receipt has the mismatched actor. -/
theorem refused (h : Handled m d w es cs rs v) :
    owners m protect es = false ↔
      ∃ left e right before r after k, es = left ++ e :: right ∧ rs = before ++ r :: after ∧
        left.length = before.length ∧ owners m protect left = true ∧
        event m e.instruction = some r.segment.operation ∧ r.actor = actor e ∧
        0 < paid k r.segment.operation ∧ protect k.account = true ∧ actor e ≠ k.account := by
  constructor
  · intro fail
    obtain ⟨left,x,right,split,pass,bad⟩ := first.mp fail
    obtain ⟨_,_,_,_,_,before,r,after,_,cut,early,_,_,_,same,found,_⟩ := h.position split
    rcases cause.mp bad with missing | ⟨op,k,hit,cost,guard,diff⟩
    · rw [found] at missing
      contradiction
    · rw [found] at hit
      cases hit
      refine ⟨left,x,right,before,r,after,k,split,cut,?_,pass,found,same,cost,guard,diff⟩
      simpa only [List.length_map] using congrArg List.length early.exact.2.2.1.symm
  · rintro ⟨left,x,right,_,r,_,k,split,_,_,pass,found,_,cost,guard,diff⟩
    exact first.mpr ⟨left,x,right,split,pass,cause.mpr (.inr ⟨_,k,found,cost,guard,diff⟩)⟩

/-- At a specified retained occurrence the stamp, dispatched call and
native principal row all name the protected payer. The charge is checked
on the world reached by executing exactly the preceding prefix. -/
theorem position (h : Handled m d w es cs rs v) (pass : owners m protect es = true)
    {left right} (split : es = left ++ e :: right) :
    ∃ x y pre c post before r after, cs = pre ++ c :: post ∧ rs = before ++ r :: after ∧
      left.length = before.length ∧
      Handled m d w left pre before x ∧ Handled m d y right post after v ∧
      dispatch m d e = some c ∧ Step x c r y ∧ event m e.instruction = some r.segment.operation ∧
      ∀ k, 0 < paid k r.segment.operation → protect k.account = true →
        actor e = k.account ∧ e.origin.authority = k.account.id ∧
        c.actor = k.account ∧ r.actor = k.account ∧
        ∃ request burn, let charge : Native.Principal.Charge :=
          ⟨x.numeric,k.account,request,paid k r.segment.operation,burn⟩
        Authorized k charge ∧ Privileged k charge := by
  obtain ⟨x,y,pre,c,post,before,r,after,order,cut,early,later,hit,step,same,found,charge⟩ :=
    h.position split
  refine ⟨x,y,pre,c,post,before,r,after,order,cut,?_,early,later,hit,step,found,?_⟩
  · simpa only [List.length_map] using congrArg List.length early.exact.2.2.1.symm
  · intro k cost guard
    have directRow := NativeDirect.direct_iff.mp ((checked h).mp pass)
      r (by rw [cut]; simp) k cost guard
    have who := same.symm.trans directRow
    refine ⟨who,congrArg AccountId.id who,step.actor.symm.trans directRow,directRow,?_⟩
    have granted := charge k cost
    rw [who] at granted
    exact granted

namespace Example
open NativeC10Host.Example (layout)

def selected (a : AccountId) := decide (a.id = 0)
def delegated (i : CodeC10HostQueue.Instruction 2) : Effect 2 :=
  ⟨CodeC10HostQueue.stamp ⟨0,some ⟨1,40⟩,some 17⟩,i⟩

/-- The active subject differs from the sender. Positive self-payments
count as gross debits. The scope check applies even when the protected
set is empty. -/
theorem policy :
    owners layout selected [delegated (.mint 7 0 4),delegated (.move 7 0 0 0 .global)] = true ∧
    owners layout selected [delegated (.move 7 0 0 4 .global)] = false ∧
    owners layout selected [delegated (.burn 7 0 4)] = false ∧
    owners layout (fun _ => false) [delegated (.burn 7 0 4)] = true ∧
    owners layout (fun _ => false) [delegated (.move 7 0 1 4 (.dataspace 0))] = false := by
  decide +kernel

end Example

end SoraSwap.NativeC10Owners
