/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ReturnDispatch

/-! Align one snapshot per actual dispatch with the delivery cursors.
Count nested charges inside child execution, never a second time in
the amount debited for a sibling group. -/
namespace SoraSwap.CodeC10ReturnTree
open CodeC10ChildTree (Env)
open CodeC10GuestTree (Tree)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestHistory (Occurrence)
open CodeC10DeliveryTree (Hint Delivered LinkedReturns visits)
open CodeC10ReturnCheck (Snapshot Authorized check authorized)
open CodeC10ReturnGas (Charges actual refund)
open CodeC10GuestIsolation (Same Children outputs)
open IdSyntax (Profile)

inductive Trace where
  | call (snapshot : Snapshot) (inside : List Trace)

inductive Bill where
  | call (charged : Nat) (price : Charges) (inside : List Bill)
  deriving Repr

def debit : Bill → Nat
  | .call n _ _ => n

def total (bs : List Bill) := (bs.map debit).sum

def returns : Bill → Nat
  | .call _ b inner => b.total + (inner.map returns).sum

def walk (p : Profile) (env : Env) :
    Nat → Invocation → Nat → Nat → List Occurrence → List Tree → List Hint → List Trace →
      Option (List Bill)
  | _,_,before,last,[],[],[],[] => if last ≤ before then some [] else none
  | n+1,j,before,last,v::vs,.node k sub::ts,.call c inside::cs,.call s inner::ss => do
    guard (s.gas.before ≤ before)
    let price ← check p v k c s
    let start ← CodeC10ReturnDispatch.check env j v k c s
    let ys ← k.calls
    let body ← walk p env n k start s.gas.remaining (visits ys) sub inside inner
    let tail ← walk p env n j (refund s.gas price) last vs ts cs ss
    return .call (actual s.gas price) price body :: tail
  | _,_,_,_,_,_,_,_ => none

def replay (p : Profile) (env : Env) (fuel : Nat) (j : Invocation) (ts : List Tree)
    (cs : List Hint) (ss : List Trace) := do
  let vs ← j.calls
  walk p env fuel j j.ctx.gas 0 (visits vs) ts cs ss

inductive Posted (p : Profile) (env : Env) :
    Invocation → Nat → Nat → List Occurrence → List Tree → List Hint → List Trace → List Bill →
      Prop where
  | nil {j before last} : last ≤ before → Posted p env j before last [] [] [] [] []
  | call {j before last v vs k ys sub inside ts cs c s inner ss price body tail start} :
      s.gas.before ≤ before → Authorized p env j v k c s price →
      CodeC10ReturnDispatch.Funded env j v k c s start → k.calls = some ys →
      Posted p env k start s.gas.remaining (visits ys) sub inside inner body →
      Posted p env j (refund s.gas price) last vs ts cs ss tail →
      Posted p env j before last (v::vs) (.node k sub::ts) (.call c inside::cs) (.call s inner::ss)
        (.call (actual s.gas price) price body::tail)

def Passed (p : Profile) (env : Env) (j : Invocation) (ts : List Tree) (cs : List Hint)
    (ss : List Trace) (bs : List Bill) :=
  ∃ vs, j.calls = some vs ∧ Posted p env j j.ctx.gas 0 (visits vs) ts cs ss bs

variable {p : Profile} {env : Env} {j k : Invocation} {vs : List Occurrence}
  {xs ys : List Tree} {cs : List Hint} {ss : List Trace} {bs : List Bill} {fuel before last : Nat}

theorem posted (tree : LinkedReturns p env j vs xs cs)
    (ok : walk p env fuel j before last vs xs cs ss = some bs) :
    Posted p env j before last vs xs cs ss bs := by
  induction tree generalizing ss bs fuel before last with
  | nil =>
    cases ss with
    | nil =>
      rw [walk] at ok
      split at ok <;> simp_all
      exact .nil (by assumption)
    | cons => cases fuel <;> contradiction
  | call edge ran _ _ left right =>
    cases ss with
    | nil => cases fuel <;> contradiction
    | cons t ss =>
      cases t with
      | call s inner =>
        cases fuel with
        | zero => contradiction
        | succ n =>
          simp only [walk,ran,bind,pure,Option.bind_some,Option.bind_eq_some_iff,
            Option.some.injEq] at ok
          obtain ⟨_,bound,price,go,start,opening,body,sub,tail,after,rfl⟩ := ok
          simp [guard] at bound
          have auth := authorized edge go
          have ready := auth
          obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,admission⟩ := ready
          exact .call bound auth (CodeC10ReturnDispatch.funded opening admission.allowance)
            ran (left sub) (right after)

theorem accepted (tree : Delivered p env j xs cs)
    (ok : replay p env fuel j xs cs ss = some bs) : Passed p env j xs cs ss bs := by
  obtain ⟨vs,ran,links⟩ := tree
  rw [replay,ran] at ok
  exact ⟨vs,ran,posted links ok⟩

theorem accounting (ok : Posted p env j before last vs xs cs ss bs) :
    ss.length = vs.length ∧ bs.length = vs.length ∧ (bs.map returns).sum ≤ total bs ∧
    total bs + last ≤ before := by
  induction ok with
  | nil bound => exact ⟨rfl,rfl,Nat.le_refl _,by simpa [total]⟩
  | call bound edge funded _ _ _ left right =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,admission⟩ := edge
    obtain ⟨_,_,_,_,_,_,_,_,fit,_,install,_⟩ := funded
    have paid := admission.conserved
    have spent := admission.charged
    unfold CodeC10ReturnDispatch.fits at fit
    dsimp only at fit
    unfold CodeC10ReturnGas.childSpent at spent
    refine ⟨congrArg Nat.succ right.1,congrArg Nat.succ right.2.1,?_⟩
    simp only [List.map_cons,List.sum_cons,returns,total,debit]
    unfold total at left right
    omega

theorem covered (ok : Passed p env j xs cs ss bs) :
    (bs.map returns).sum ≤ total bs ∧ total bs ≤ j.ctx.gas := by
  obtain ⟨_,_,posted⟩ := ok
  exact (accounting posted).2.2

theorem parallel (same : Same j k) (sub : Children xs ys) :
    walk p env fuel j before last vs xs cs ss = walk p env fuel k before last vs ys cs ss := by
  induction sub generalizing j k before last vs cs ss fuel with
  | nil => cases vs <;> cases cs <;> cases ss <;> cases fuel <;> rfl
  | cons child _ _ inner tail =>
    cases fuel with
    | zero => cases vs <;> rfl
    | succ n =>
      cases vs with
      | nil => rfl
      | cons v vs =>
        cases cs with
        | nil => rfl
        | cons hint cs =>
          cases hint
          cases ss with
          | nil => rfl
          | cons t ss =>
            cases t
            simp only [walk,CodeC10ReturnCheck.unchanged child,(outputs child).2,
              CodeC10ReturnDispatch.unchanged same child,tail same,inner child]

theorem isolated (same : Same j k) (sub : Children xs ys) :
    replay p env fuel j xs cs ss = replay p env fuel k ys cs ss := by
  have gas : j.ctx.gas = k.ctx.gas := by cases same; rfl
  simp only [replay,(outputs same).2,gas,parallel same sub]

end SoraSwap.CodeC10ReturnTree
