/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10CallPolicy

/-! Pair a caller-supplied offline policy with each node of the actual
dispatch tree. There is no default for a missing node. The same payout
and gas trace must pass ordinary verification after removing the policy. -/
namespace SoraSwap.CodeC10CallRestrictions
open CodeC10CallPolicy (Extra mark dispatch result)
open CodeC10ReturnTree (Trace Bill walk replay)
open CodeC10ReturnCheck (Snapshot)
open CodeC10GuestHistory (Occurrence)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestTree (Tree)
open CodeC10ChildTree (Env)
open CodeC10DeliveryTree (Hint)
open IdSyntax (Profile)

inductive Policy where
  | call (extra : Extra) (inside : List Policy)

def restrict : Nat → List Policy → List Trace → Option (List Trace)
  | _,[],[] => some []
  | n+1,.call e inside::es,.call s sub::ss => do
    let body ← restrict n inside sub
    let tail ← restrict n es ss
    return .call (mark s e) body::tail
  | _,_,_ => none

def verify (p : Profile) (env : Env) (fuel : Nat) (j : Invocation) (xs : List Tree)
    (cs : List Hint) (ss : List Trace) (es : List Policy) := do
  let marked ← restrict fuel es ss
  replay p env fuel j xs cs marked

inductive Added : List Trace → List Trace → List Policy → Prop where
  | nil : Added [] [] []
  | call {x : Snapshot} {e : Extra} {inside es sub ss secured rest} :
      Added secured sub inside → Added rest ss es →
      Added (.call (mark x e) secured::rest) (.call x sub::ss) (.call e inside::es)

variable {env : Env} {p : Profile} {j : Invocation}
    {xs : List Tree} {cs : List Hint} {es : List Policy} {ss ms : List Trace}
    {fuel before last : Nat} {bs : List Bill} {vs : List Occurrence}

theorem complete (ok : restrict fuel es ss = some ms) : Added ms ss es := by
  induction fuel generalizing es ss ms with
  | zero =>
    cases es <;> cases ss <;> simp [restrict] at ok
    cases ok
    exact .nil
  | succ fuel ih =>
    cases es with
    | nil =>
      cases ss <;> simp [restrict] at ok
      cases ok
      exact .nil
    | cons e es =>
      cases ss with
      | nil => cases e; contradiction
      | cons s ss =>
        cases e
        cases s
        simp only [restrict,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
        obtain ⟨_,body,_,rest,rfl⟩ := ok
        exact .call (ih body) (ih rest)

theorem count (added : Added ms ss es) : ms.length = ss.length ∧ es.length = ss.length := by
  induction added with
  | nil => exact ⟨rfl,rfl⟩
  | call _ _ _ tail => simp only [List.length_cons,tail.1,tail.2,and_self]

theorem weaken (added : Added ms ss es)
    (ok : walk p env fuel j before last vs xs cs ms = some bs) :
    walk p env fuel j before last vs xs cs ss = some bs := by
  induction added generalizing fuel j before last vs xs cs bs with
  | nil => exact ok
  | call _ _ sub tail =>
    cases fuel with
    | zero => cases vs <;> cases xs <;> cases cs <;> contradiction
    | succ n =>
      cases vs with
      | nil => cases xs <;> cases cs <;> contradiction
      | cons v vs =>
        cases xs with
        | nil => contradiction
        | cons t ts =>
          cases t
          cases cs with
          | nil => contradiction
          | cons hint cs =>
            cases hint
            simp only [walk,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok ⊢
            obtain ⟨unit0,bound,price,admitted,start,opened,ys,ran,body,inner,endBills,rest,rfl⟩ := ok
            exact ⟨unit0,bound,price,result admitted,start,dispatch opened,ys,ran,body,sub inner,
              endBills,tail rest,rfl⟩

theorem ordinary (added : Added ms ss es) (ok : replay p env fuel j xs cs ms = some bs) :
    replay p env fuel j xs cs ss = some bs := by
  obtain ⟨_,ran,charged⟩ := Option.bind_eq_some_iff.mp ok
  exact Option.bind_eq_some_iff.mpr ⟨_,ran,weaken added charged⟩

theorem verified (ok : verify p env fuel j xs cs ss es = some bs) :
    replay p env fuel j xs cs ss = some bs ∧
    ∃ ms, Added ms ss es ∧ replay p env fuel j xs cs ms = some bs := by
  obtain ⟨ms,applied,seen⟩ := Option.bind_eq_some_iff.mp ok
  have added := complete applied
  exact ⟨ordinary added seen,ms,added,seen⟩

end SoraSwap.CodeC10CallRestrictions
