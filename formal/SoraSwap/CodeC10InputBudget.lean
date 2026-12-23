/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10InputReplay

/-! Once a path is possible, varying just the budget changes only
the residual gas, provided the new budget covers all charges. -/
namespace SoraSwap.CodeC10InputBudget
open CodeC10InputSteps (State Output Command Op fee amount advance plan run)
open CodeC10InputHost (cost issue)
open CodeC10InputReplay (Capture execute eligible initial)
open CodeC10Image (File)
open CodeC10InputTransport (Packet)
open CodeC10TagMachine (Event)

def refuel (s : State) (gas : Nat) : State := {s with gas}
def budget (a : Capture) (gas : Nat) : Capture := {a with gas}
def residual (o : Output) (gas : Nat) : Output := {o with final := refuel o.final gas}

variable {f : File} {rs : Packet} {s t : State} {e : Event} {c : Command}
    {cs : List Command} {o : Output} {a : Capture} {gas : Nat}

theorem step (go : advance f rs s c = some (e,t)) (funds : c.charge + fee c.op ≤ gas) :
    advance f rs (refuel s gas) c =
      some (e,refuel t (gas - (c.charge + fee c.op))) := by
  have more : ¬ c.charge > gas := by omega
  unfold advance at go ⊢
  split at go
  · contradiction
  simp only [refuel,more,ite_false]
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at go
  obtain ⟨⟨r,u⟩,got,_,tr,_,act,rfl,rfl⟩ := go
  have select : plan rs (refuel s gas) (gas-c.charge) c.op = some (r,u) := by
    cases op : c.op <;> rw [op] at got funds
    · exact got
    · simp only [fee] at funds
      obtain ⟨g,chosen,eq⟩ := Option.map_eq_some_iff.mp got
      have req := CodeC10InputHost.requested.mp chosen
      exact Option.map_eq_some_iff.mpr ⟨g,CodeC10InputHost.requested.mpr
        {req with funds := by omega},eq⟩
    · exact got
  unfold refuel at select
  simp only [select,tr,act,bind,pure,Option.bind_some,Nat.sub_sub]

theorem path (go : run f rs s cs = some o) (funds : amount cs ≤ gas) :
    run f rs (refuel s gas) cs = some (residual o (gas - amount cs)) := by
  induction cs generalizing o s gas with
  | nil =>
    cases Option.some.inj go
    rfl
  | cons c cs ih =>
    simp only [run,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at go
    obtain ⟨⟨e,t⟩,one,z,rest,rfl⟩ := go
    have sum : amount (c::cs) = c.charge + fee c.op + amount cs := by simp [amount]
    rw [sum] at funds ⊢
    have next := ih rest (gas := gas - (c.charge + fee c.op)) (by omega)
    rw [run,step one (by omega)]
    simp only [bind,pure,Option.bind_some,next,Nat.sub_sub]
    rfl

theorem sufficient (go : execute a = some o) (funds : amount a.path ≤ gas) (cap : gas < 2^64) :
    execute (budget a gas) = some (residual o (gas - amount a.path)) := by
  unfold execute at go ⊢
  split at go
  · rename_i ok
    have yes : eligible (budget a gas) := by
      obtain ⟨init,room⟩ := Bool.and_eq_true_iff.mp ok
      have lo := of_decide_eq_true room
      exact Bool.and_eq_true_iff.mpr ⟨init,decide_eq_true ⟨lo.1,lo.2.1,cap⟩⟩
    rw [ite_eq_left yes]
    exact path go funds
  · contradiction

theorem threshold (go : execute a = some o) :
    (execute (budget a gas)).isSome ↔ amount a.path ≤ gas ∧ gas < 2^64 := by
  constructor
  · intro hit
    obtain ⟨z,pass⟩ := Option.isSome_iff_exists.mp hit
    have eq : z.final.gas + amount a.path = gas := (CodeC10InputReplay.verified pass).gas
    unfold execute at pass
    split at pass
    · rename_i ok
      exact ⟨by omega,(of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2).2.2⟩
    · contradiction
  · rintro ⟨lo,hi⟩
    rw [sufficient go lo hi]
    rfl

/- ZK dispatch has returned from the final instruction. Assume any
required recorder backing can be admitted. The padding counter advances
even on an out-of-gas trap, but that trap does not debit the shortfall. -/
structure Padding where
  cycles : Nat
  left : Nat
  paid : Bool
  deriving DecidableEq

def pad (used limit left : Nat) : Padding :=
  if limit ≠ 0 ∧ used < limit then
    let n := limit-used
    if left < n then ⟨limit,left,false⟩ else ⟨limit,left-n,true⟩
  else ⟨used,left,true⟩

def finish (a : Capture) (used limit : Nat) := do
  let o ← execute a
  let charge := pad used limit o.final.gas
  if charge.paid then some (residual o charge.left) else none

variable {used limit left : Nat}

theorem padded :
    (pad used limit left).cycles = max used limit ∧
    ((pad used limit left).paid ↔ limit-used ≤ left) ∧
    (pad used limit left).left =
      if limit-used ≤ left then left-(limit-used) else left := by
  unfold pad
  split
  · dsimp
    split <;> simp <;> omega
  · simp only [true_iff]
    split <;> omega

theorem paid (go : execute a = some o) (funds : limit-used ≤ o.final.gas) :
    finish a used limit = some (residual o (o.final.gas - (limit-used))) := by
  obtain ⟨_,pass,eq⟩ := padded (used := used) (limit := limit) (left := o.final.gas)
  simp only [finish,go,bind,Option.bind_some,pass.mpr funds,eq,funds,ite_true]

theorem late (go : execute a = some o) (short : o.final.gas < limit-used) :
    finish a used limit = none ∧ pad used limit o.final.gas = ⟨limit,o.final.gas,false⟩ := by
  have stopped : pad used limit o.final.gas = ⟨limit,o.final.gas,false⟩ := by
    rw [pad,ite_eq_left (by omega)]
    exact ite_eq_left short
  exact ⟨by simp [finish,go,stopped],stopped⟩

theorem total (go : execute a = some o) (used limit : Nat) :
    (finish (budget a gas) used limit).isSome ↔
      amount a.path + (limit-used) ≤ gas ∧ gas < 2^64 := by
  by_cases ok : amount a.path ≤ gas ∧ gas < 2^64
  · have ran := sufficient go ok.1 ok.2
    by_cases enough : limit-used ≤ gas - amount a.path
    · rw [paid ran enough]
      exact iff_of_true rfl ⟨by omega,ok.2⟩
    · rw [(late ran (Nat.lt_of_not_ge enough)).1]
      simp only [Option.isSome_none,Bool.false_eq_true,false_iff]
      omega
  · have miss := mt (threshold (gas := gas) go).mp ok
    cases h : execute (budget a gas) with
    | none =>
      simp only [finish,h,bind,Option.bind_none,Option.isSome_none,Bool.false_eq_true,false_iff]
      omega
    | some o => exact (miss (by rw [h]; rfl)).elim

theorem paired {b : Capture} (h : CodeC10InputReplay.Related a b) (used limit : Nat) :
    Option.Rel CodeC10InputIsolation.Same (finish a used limit) (finish b used limit) := by
  unfold finish
  apply CodeC10InputIsolation.both (CodeC10InputReplay.paired h)
  intro x y eq
  simp only [eq.1.2.2]
  split
  · exact .some ⟨⟨eq.1.1,eq.1.2.1,rfl⟩,eq.2⟩
  · exact .none

end SoraSwap.CodeC10InputBudget
