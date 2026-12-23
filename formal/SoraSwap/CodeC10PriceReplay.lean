/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10PricePlan

/-! Replay ordinary asset reservations across the suspended caller and
each child. Direct readings are taken before the SCALL opcode. A return
snapshot records the reservation after that opcode. -/
namespace SoraSwap.CodeC10PriceReplay
open CodeC10PricePlan (Plan Sound Related dispatch returning entries)
open CodeC10PriceDebit (Reading Payment scall evaluate At Fits)
open CodeC10PrincipalValue (Context)
open CodeC10ReturnGas (refund maximum)
open CodeC10PrincipalTree (Visit)

variable {n : Nat}

def run (c : Context n) :
    Plan → Nat → Nat → List Reading → Option (List Payment × List Reading)
  | .done,before,last,ms => if last ≤ before then some ([],ms) else none
  | .write _ _,_,_,[] => none
  | .write a rest,before,last,m::ms => do
      let p ← evaluate c a m
      guard (Fits a.guest.ctx.gas before p)
      let (tail,unused) ← run c rest p.next last ms
      return (p::tail,unused)
  | .call g start bill body rest,before,last,ms => do
      guard (scall + g.before ≤ before)
      let (inside,next) ← run c body start g.remaining ms
      let (tail,unused) ← run c rest (refund g bill) last next
      return (inside ++ tail,unused)

inductive Paid (c : Context n) : Plan → Nat → Nat → List Reading → List Payment → Prop where
  | done {before last} : last ≤ before → Paid c .done before last [] []
  | write {a tail before last m ms p ps} :
      At c a m p → Fits a.guest.ctx.gas before p →
      Paid c tail p.next last ms ps →
      Paid c (.write a tail) before last (m::ms) (p::ps)
  | call {g start bill body tail before last ms ns ps qs} :
      scall + g.before ≤ before → g.boundary + start ≤ g.before →
      refund g bill + bill.total = g.remaining →
      Paid c body start g.remaining ms ps →
      Paid c tail (refund g bill) last ns qs →
      Paid c (.call g start bill body tail) before last (ms ++ ns) (ps ++ qs)

variable {c : Context n} {p q : Plan} {before last : Nat} {ms extra : List Reading}
    {ps : List Payment}

theorem paid (sound : Sound p) (ok : run c p before last ms = some (ps,extra)) :
    ∃ used, ms = used ++ extra ∧ Paid c p before last used ps := by
  induction p generalizing before last ms ps extra with
  | done =>
    rw [run] at ok
    split at ok <;> try contradiction
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    exact ⟨[],rfl,.done (by assumption)⟩
  | write a tail ih =>
    cases ms with
    | nil => contradiction
    | cons m ms =>
      simp only [run,bind,pure,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,
        Prod.mk.injEq] at ok
      obtain ⟨r,got,_,fits,qs,more,next,rfl,rfl⟩ := ok
      simp [guard] at fits
      obtain ⟨used,rfl,paidTail⟩ := ih sound next
      exact ⟨m::used,rfl,.write (CodeC10PriceDebit.evaluated got) fits paidTail⟩
  | call g start bill body rest child tail =>
    simp only [run,bind,pure,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,
      Prod.mk.injEq] at ok
    obtain ⟨_,limit,xs,ns,inside,ys,more,next,rfl,rfl⟩ := ok
    simp [guard] at limit
    obtain ⟨bound,back,inner,later⟩ := sound
    obtain ⟨left,rfl,one⟩ := child inner inside
    obtain ⟨right,rfl,two⟩ := tail later next
    exact ⟨left ++ right,(List.append_assoc _ _ _).symm,.call limit bound back one two⟩

def spent (ps : List Payment) := (ps.map Payment.spent).sum

def host (ps : List Payment) := ps.map (fun p => p.price.actual)

theorem exact (ps : List Payment) : spent ps = (host ps).sum + scall * ps.length := by
  induction ps with
  | nil => simp [spent,host]
  | cons p ps ih =>
    simp only [spent,host,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at *
    unfold Payment.spent at *
    omega

theorem bound (ok : Paid c p before last ms ps) :
    spent ps + dispatch p + returning p + last ≤ before := by
  induction ok with
  | done lim => simpa [spent,dispatch,returning]
  | write _ fits _ ih =>
    obtain ⟨_,eq,_⟩ := CodeC10PriceDebit.charged fits
    simp only [spent,List.map_cons,List.sum_cons,dispatch,returning] at ih ⊢
    unfold Fits at fits
    omega
  | call limit budget back _ _ inside tail =>
    simp only [spent,List.map_append,List.sum_append,dispatch,returning] at inside tail ⊢
    omega

theorem isolated (eq : Related p q) : run c p before last ms = run c q before last ms := by
  induction eq generalizing before last ms with
  | done => rfl
  | @write j k v x y same _ ih =>
    have gas : j.ctx.gas = k.ctx.gas := by cases same; rfl
    cases ms with
    | nil => rfl
    | cons =>
      simp only [run,CodeC10PriceDebit.parallel same,gas,ih]
  | call _ _ left right => simp only [run,left,right]

end SoraSwap.CodeC10PriceReplay
