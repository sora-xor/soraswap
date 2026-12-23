/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10PriceDebit
import SoraSwap.CodeC10ReturnTree

/-! Restore direct operations between contract calls. The price plan
uses the same return bills, snapshots and child invocations as the
checked receipt. A call's balance is sampled after its SCALL debit. -/
namespace SoraSwap.CodeC10PricePlan
open CodeC10PrincipalTree (Visit)
open CodeC10PriceDebit (scall)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestHistory (Occurrence)
open CodeC10GuestTree (Tree)
open CodeC10ChildTree (Env)
open CodeC10DeliveryTree (Hint)
open CodeC10ReturnTree (Trace Bill returns)
open CodeC10ReturnGas (Grant Charges refund maximum)

inductive Plan where
  | done
  | write (a : Visit) (tail : Plan)
  | call (gas : Grant) (start : Nat) (bill : Charges) (body tail : Plan)

def entries : Plan → List Visit
  | .done => []
  | .write a tail => a :: entries tail
  | .call _ _ _ body tail => entries body ++ entries tail

def dispatch : Plan → Nat
  | .done => 0
  | .write _ tail => dispatch tail
  | .call g _ _ body tail => scall + g.boundary + dispatch body + dispatch tail

def returning : Plan → Nat
  | .done => 0
  | .write _ tail => returning tail
  | .call _ _ bill body tail => bill.total + returning body + returning tail

def overhead : Trace → Nat
  | .call s inner => scall + s.gas.boundary + (inner.map overhead).sum

def Linked (g : Grant) (child start : Nat) (bill : Charges) (debit : Nat) :=
  g.before = g.boundary + child ∧ start ≤ child ∧ g.remaining ≤ start ∧
  refund g bill + bill.total = g.remaining ∧ refund g bill + debit = g.before

instance (g : Grant) (child start : Nat) (bill : Charges) (debit : Nat) :
    Decidable (Linked g child start bill debit) := by unfold Linked; infer_instance

def walk (env : Env) : Nat → Invocation → List Occurrence → List Tree →
    List Hint → List Trace → List Bill → Option Plan
  | _,_,[],[],[],[],[] => some .done
  | _,_,[],_,_,_,_ => none
  | 0,_,_::_,_,_,_,_ => none
  | fuel+1,j,v::vs,ts,cs,ss,bs => do
    if v.id = 0xa9 then
      let .node k sub :: ts := ts | none
      let .call cursor inside :: cs := cs | none
      let .call snapshot inner :: ss := ss | none
      let .call debit bill calls :: bs := bs | none
      let start ← CodeC10ReturnDispatch.check env j v k cursor snapshot
      guard (Linked snapshot.gas k.ctx.gas start bill debit)
      let ys ← k.calls
      let body ← walk env fuel k ys sub inside inner calls
      return .call snapshot.gas start bill body (← walk env fuel j vs ts cs ss bs)
    else
      return .write ⟨j,v⟩ (← walk env fuel j vs ts cs ss bs)

def make (env : Env) (fuel : Nat) (j : Invocation) (ts : List Tree)
    (cs : List Hint) (ss : List Trace) (bs : List Bill) :=
  j.calls.bind fun vs => walk env fuel j vs ts cs ss bs

def Sound : Plan → Prop
  | .done => True
  | .write _ tail => Sound tail
  | .call g start bill body tail =>
    g.boundary + start ≤ g.before ∧ refund g bill + bill.total = g.remaining ∧
    Sound body ∧ Sound tail

variable {env : Env} {fuel : Nat} {j k : Invocation} {vs : List Occurrence}
    {ts us : List Tree} {cs : List Hint} {ss : List Trace} {bs : List Bill} {p : Plan}

theorem checked (ok : walk env fuel j vs ts cs ss bs = some p) :
    CodeC10PrincipalTree.walk fuel j vs ts = some (entries p) ∧
    dispatch p = (ss.map overhead).sum ∧ returning p = (bs.map returns).sum ∧ Sound p := by
  induction fuel generalizing j vs ts cs ss bs p with
  | zero =>
    cases vs <;> cases ts <;> cases cs <;> cases ss <;> cases bs <;> try contradiction
    cases Option.some.inj ok
    exact ⟨rfl,rfl,rfl,trivial⟩
  | succ n ih =>
    cases vs with
    | nil =>
      cases ts <;> cases cs <;> cases ss <;> cases bs <;> try contradiction
      cases Option.some.inj ok
      exact ⟨rfl,rfl,rfl,trivial⟩
    | cons v vs =>
      simp only [walk] at ok
      split at ok
      · rename_i id
        cases ts with
        | nil => contradiction
        | cons tree ts =>
          cases tree
          cases cs with
          | nil => contradiction
          | cons hint cs =>
            cases hint
            cases ss with
            | nil => contradiction
            | cons trace ss =>
              cases trace
              cases bs with
              | nil => contradiction
              | cons bill bs =>
                cases bill
                simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
                obtain ⟨start,_,_,link,ys,ran,body,child,tail,rest,rfl⟩ := ok
                simp [guard,Linked] at link
                obtain ⟨left,x,y,inside⟩ := ih child
                obtain ⟨right,z,w,after⟩ := ih rest
                refine ⟨?_,?_,?_,by exact ⟨by omega,link.2.2.2.1,inside,after⟩⟩
                · simp [CodeC10PrincipalTree.walk,id,ran,left,right,entries]
                · simp [dispatch,overhead,x,z]
                · simp [returning,returns,y,w]
      · rename_i id
        simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
        obtain ⟨tail,rest,rfl⟩ := ok
        obtain ⟨more,h⟩ := ih rest
        exact ⟨by simp [CodeC10PrincipalTree.walk,id,more,entries],h⟩

theorem made (ok : make env fuel j ts cs ss bs = some p) :
    CodeC10PrincipalTree.collect fuel j ts = some (entries p) ∧
    dispatch p = (ss.map overhead).sum ∧ returning p = (bs.map returns).sum ∧ Sound p := by
  obtain ⟨_,seen,ran⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨out,proof⟩ := checked ran
  exact ⟨Option.bind_eq_some_iff.mpr ⟨_,seen,out⟩,proof⟩

open CodeC10GuestIsolation (Same Children outputs)
open CodeC10MemoryPort (Mirrors)

inductive Related : Plan → Plan → Prop where
  | done : Related .done .done
  | write {j k v x y} : Same j k → Related x y →
      Related (.write ⟨j,v⟩ x) (.write ⟨k,v⟩ y)
  | call {g start bill a b x y} : Related a b → Related x y →
      Related (.call g start bill a x) (.call g start bill b y)

theorem parallel (same : Same j k) (sub : Children ts us) :
    Mirrors Related (walk env fuel j vs ts cs ss bs) (walk env fuel k vs us cs ss bs) := by
  intro p ok
  induction fuel generalizing j k vs ts us cs ss bs p with
  | zero =>
    cases vs <;> cases sub <;> cases cs <;> cases ss <;> cases bs <;> try contradiction
    cases Option.some.inj ok
    exact ⟨.done,rfl,.done⟩
  | succ n ih =>
    cases vs with
    | nil =>
      cases sub <;> cases cs <;> cases ss <;> cases bs <;> try contradiction
      cases Option.some.inj ok
      exact ⟨.done,rfl,.done⟩
    | cons v vs =>
      by_cases call : v.id = 0xa9
      · cases sub with
        | nil => simp [walk,call] at ok
        | @cons l d _ _ _ _ child nested tail =>
          have limit : l.ctx.gas = d.ctx.gas := by cases child; rfl
          simp only [walk,call,↓reduceIte] at ok
          cases cs with
          | nil => contradiction
          | cons hint cs =>
            cases hint
            cases ss with
            | nil => contradiction
            | cons trace ss =>
              cases trace
              cases bs with
              | nil => contradiction
              | cons bill bs =>
                cases bill
                simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
                obtain ⟨start,paid,t,link,ys,ran,body,inside,more,after,rfl⟩ := ok
                obtain ⟨_,left,bodyEq⟩ := ih child nested _ inside
                obtain ⟨_,right,tailEq⟩ := ih same tail _ after
                refine ⟨_,?_,.call bodyEq tailEq⟩
                simp only [walk,call,↓reduceIte,← CodeC10ReturnDispatch.unchanged same child,
                  ← limit,← (outputs child).2,bind,pure,Option.bind_eq_some_iff,Option.some.injEq]
                exact ⟨start,paid,t,link,ys,ran,_,left,_,right,rfl⟩
      · simp only [walk,call,↓reduceIte,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
        obtain ⟨tail,found,rfl⟩ := ok
        obtain ⟨more,pass,eq⟩ := ih same sub _ found
        exact ⟨.write ⟨k,v⟩ more,by simp [walk,call,pass],.write same eq⟩

theorem related (same : Same j k) (sub : Children ts us) :
    Mirrors Related (make env fuel j ts cs ss bs) (make env fuel k us cs ss bs) := by
  intro p ok
  obtain ⟨vs,calls,ran⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨q,next,eq⟩ := parallel same sub p ran
  exact ⟨q,Option.bind_eq_some_iff.mpr ⟨vs,(outputs same).2.symm.trans calls,next⟩,eq⟩

end SoraSwap.CodeC10PricePlan
