/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginRouting

/-! A register-once market table and an append-only binding between
account keys and markets. The ledger is shared by every market. -/
namespace SoraSwap.CodeMarginRegistry
open CodeMarginBook (Book)
open CodeMarginRouting (Request Registration Directory Coherent Stable target opening config state attempt)
open MarginExecution (State Config)
open MarginExecution.Projection (put)

variable {n m k : Nat}

def add (b : Book n m k) (i : Fin k) (c : Config n) :=
  {b with markets := fun j => if j = i then some c else b.markets j}

def approved : MarginExecution.Call → Bool
  | .approve _ => true
  | _ => false

def save (b : Book n m k) (r : Request n m k) (t : State n m) :=
  match r.method with
  | .penalty _ =>
    {b with rates := fun j => if j = target b r then some t.penalty else b.rates j}
  | .account call =>
    {b with
      ledger := t.ledger
      row := t.account
      stored := fun j => b.stored j || (decide (j = r.id) && approved call)
      linked := fun j => if j = r.id then some (target b r) else b.linked j}

inductive Command (n m k : Nat) where
  | register (o : Registration n k)
  | call (r : Request n m k)

def next (d : Directory) (b : Book n m k) : Command n m k → Option (Book n m k)
  | .register o =>
    if o.admin then
      (CodeMarginPlan.install (opening d b o)).bind fun p =>
        match p.change with
        | .register c => some (add b o.market c)
        | _ => none
    else none
  | .call r => do
    let c ← b.markets (target b r)
    let t ← CodeMarginHistory.execute c (state b (target b r)) (attempt d b r c)
    return save b r t

structure Extends (b t : Book n m k) : Prop where
  markets : ∀ i c, b.markets i = some c → t.markets i = some c
  links : ∀ j i, b.linked j = some i → t.linked j = some i
  occupied : ∀ j x, b.row j = some x → ∃ y, t.row j = some y ∧ y.owner = x.owner

variable {b u : Book n m k} {d : Directory} {r : Request n m k} {c : Config n}
  {o : Registration n k} {t : State n m}

theorem identity (b : Book n m k) : Extends b b :=
  ⟨fun _ _ h => h,fun _ _ h => h,fun _ x h => ⟨x,h,rfl⟩⟩

theorem compose {v : Book n m k} (first : Extends b u) (second : Extends u v) : Extends b v := by
  refine ⟨fun i c h => second.markets i c (first.markets i c h),
    fun j i h => second.links j i (first.links j i h),?_⟩
  intro j x old
  obtain ⟨y,row,owner⟩ := first.occupied j x old
  obtain ⟨z,last,who⟩ := second.occupied j y row
  exact ⟨z,last,who.trans owner⟩

theorem registered :
    next d b (.register o) = some u ↔ o.admin = true ∧ b.markets o.market = none ∧
      CodeMarginRouting.valid o ∧ u = add b o.market (config d o) := by
  simp only [next,CodeMarginPlan.install]
  have red : ∀ (p : Prop) [Decidable p] (x : CodeMarginExecution.Proposal n)
      (k : CodeMarginExecution.Proposal n → Option (Book n m k)),
      (if p then some x else none).bind k = if p then k x else none := by
    intro p inst x cont
    split <;> rfl
  rw [red]
  simp [opening,config,CodeMarginRouting.valid]
  grind only

theorem remains (h : Coherent b) (stable : Stable d b) (hit : next d b (.register o) = some u) :
    Coherent u ∧ Stable d u ∧ Extends b u := by
  obtain ⟨_,free,good,rfl⟩ := registered.mp hit
  have keep : ∀ i c, b.markets i = some c →
      (add b o.market (config d o)).markets i = some c := by
    intro i c old
    have ne : i ≠ o.market := by intro eq; rw [eq,free] at old; contradiction
    simp [add,ne,old]
  refine ⟨⟨h.1,?_,?_⟩,?_,⟨keep,fun _ _ a => a,fun _ x a => ⟨x,a,rfl⟩⟩⟩
  · intro j x row
    obtain ⟨i,c,link,listed⟩ := h.2.1 j x row
    exact ⟨i,c,link,keep i c listed⟩
  · intro i missing
    simp only [add] at missing
    split at missing
    · contradiction
    · exact h.2.2 i missing
  · intro i c listed
    simp only [add] at listed
    split at listed
    · cases listed
      exact ⟨CodeMarginRouting.configured good,rfl⟩
    · exact stable i c listed

theorem owner {x : MarginExecution.Account n} {call : MarginExecution.Call} {p : Nat}
    {actor : Fin n} {out : MarginExecution.Update n}
    (prep : MarginExecution.Projection.prepare c p actor (some x) call = some out) :
    out.next.owner = x.owner := by
  cases call <;> simp only [MarginExecution.Projection.prepare,Option.bind_some,Option.getD_some] at prep <;>
    split at prep <;> cases prep <;> rfl

theorem saved (h : Coherent b) (stable : Stable d b)
    (listed : b.markets (target b r) = some c)
    (hit : CodeMarginHistory.execute c (state b (target b r)) (attempt d b r c) = some t) :
    Coherent (save b r t) ∧ Stable d (save b r t) ∧ Extends b (save b r t) := by
  unfold save
  cases meth : r.method with
  | penalty q =>
    refine ⟨⟨h.1,h.2.1,?_⟩,stable,⟨fun _ _ a => a,fun _ _ a => a,fun _ x a => ⟨x,a,rfl⟩⟩⟩
    intro i missing
    have diff : i ≠ target b r := by intro eq; rw [eq,listed] at missing; contradiction
    simp [diff,h.2.2 i missing]
  | account call =>
    obtain ⟨out,prep,_,rows,_⟩ := MarginExecution.unpack
      (CodeMarginHistory.acted (call := call) (show (attempt d b r c).method = _ from meth) hit)
    simp only [state,attempt] at prep rows
    have same := CodeMarginRouting.bound hit meth h
    refine ⟨⟨?_,?_,h.2.2⟩,stable,⟨fun _ _ a => a,?_,?_⟩⟩
    · intro j missing
      simp only [rows,put] at missing
      split at missing
      · contradiction
      · rename_i diff
        simpa [diff] using h.1 j missing
    · intro j x row
      by_cases eq : j = r.id
      · exact ⟨_,_,by simp [eq],listed⟩
      · simp only [rows,put,ite_eq_right eq] at row
        simpa [eq] using h.2.1 j x row
    · intro j i link
      by_cases eq : j = r.id
      · subst j
        rcases same with empty|yes
        · rw [(h.1 _ empty).1] at link
          contradiction
        · simp [yes.symm.trans link]
      · simp [eq,link]
    · intro j x old
      by_cases eq : j = r.id
      · subst j
        rw [old] at prep
        exact ⟨out.next,by simp [rows,put],owner prep⟩
      · exact ⟨x,by simp [rows,put,eq,old],rfl⟩

theorem preserved (ok : Coherent b) (stable : Stable d b) {a : Command n m k}
    (hit : next d b a = some u) : Coherent u ∧ Stable d u ∧ Extends b u := by
  cases a with
  | register => exact remains ok stable hit
  | call r =>
    obtain ⟨c,listed,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨t,paid,out⟩ := Option.bind_eq_some_iff.mp rest
    cases out
    exact saved ok stable listed paid

end SoraSwap.CodeMarginRegistry
