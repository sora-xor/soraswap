/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10InputHost

/-! A private-mode data path with fixed-width guest instructions,
explicit public host writes, and metered input reads. A charge covers
intervening costs (including the instruction) before a service quote.
Only GET_PRIVATE_INPUT allocates heap in this projection. -/
namespace SoraSwap.CodeC10InputSteps
open CodeC10Image (File)
open CodeC10ScrubState (Image)
open CodeC10TagStage (Stage Sound)
open CodeC10TagMachine (Event step)
open CodeC10TagWords (Record translate Evidence)
open CodeC10InputTransport (Packet Bounded)
open CodeC10InputHost (cost issue Grant Requested reserve)
open CodeC10Region (Store)

inductive Op where
  | data (word slots : Nat)
  | input (word slots : Nat)
  | publish (w : Store) (slots : Nat)

structure Command where
  op : Op
  charge : Nat

structure State where
  stage : Stage
  cursor : Nat
  gas : Nat

structure Output where
  final : State
  events : List Event

def fee : Op → Nat
  | .input .. => cost
  | _ => 0

def amount (xs : List Command) := (xs.map fun c => c.charge + fee c.op).sum

def plan (rs : Packet) (s : State) (gas : Nat) : Op → Option (Record × Nat)
  | .data w k => some (.data w k,s.cursor)
  | .publish w k => some (.hostWrite w k,s.cursor)
  | .input w k => (issue rs s.stage.vm s.cursor gas).map fun g => (.input w g.write k,g.cursor)

def advance (f : File) (rs : Packet) (s : State) (c : Command) : Option (Event × State) := do
  if c.charge > s.gas then none else
    let fuel := s.gas - c.charge
    let (r,u) ← plan rs s fuel c.op
    let e ← translate f r
    let p ← step s.stage e
    return (e,⟨p,u,fuel - fee c.op⟩)

def run (f : File) (rs : Packet) (s : State) : List Command → Option Output
  | [] => some ⟨s,[]⟩
  | c::cs => do
    let (e,t) ← advance f rs s c
    let o ← run f rs t cs
    return ⟨o.final,e::o.events⟩

def Service (rs : Packet) (s t : State) (fuel : Nat) (r : Record) (op : Op) : Prop :=
  match op with
  | .input w k => ∃ g : Grant, r = .input w g.write k ∧ t.cursor = g.cursor ∧
      Requested rs s.stage.vm s.cursor fuel g ∧
      ∀ frame, reserve rs s.stage.vm s.cursor fuel frame = (t.gas,some g)
  | .data w k => r = .data w k ∧ t.cursor = s.cursor
  | .publish w k => r = .hostWrite w k ∧ t.cursor = s.cursor

structure Action (f : File) (rs : Packet) (s : State) (c : Command) (e : Event) (t : State) : Prop where
  spent : t.gas + (c.charge + fee c.op) = s.gas
  grows : s.cursor ≤ t.cursor
  aligned : t.cursor % 8 = 0
  executed : step s.stage e = some t.stage
  service : ∃ r, translate f r = some e ∧ Evidence f s.stage t.stage r ∧
    Service rs s t (s.gas-c.charge) r c.op

inductive Chain (f : File) (rs : Packet) : State → List Command → List Event → State → Prop where
  | nil {s} : Chain f rs s [] [] s
  | cons {s t u c cs e es} : Action f rs s c e t → Chain f rs t cs es u →
      Chain f rs s (c::cs) (e::es) u

variable {s t u : State} {f : File} {rs : Packet} {origin : Image} {c : Command}
    {cs : List Command} {es : List Event} {e : Event} {o : Output}

theorem action (ok : Sound origin s.stage) (mode : origin.zk) (aligned : s.cursor % 8 = 0)
    (bound : Bounded rs) (go : advance f rs s c = some (e,t)) : Action f rs s c e t := by
  obtain ⟨safe,zk⟩ := CodeC10InputSelector.sound ok
  unfold advance at go
  split at go
  · contradiction
  rename_i funds
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at go
  obtain ⟨⟨r,v⟩,got,_,translated,_,act,rfl,rfl⟩ := go
  have proof := CodeC10TagWords.evidence translated act
  rcases c with ⟨a,n⟩
  change ¬n > s.gas at funds
  cases a with
  | data w k =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj got)
    exact ⟨by simp only [fee]; omega,Nat.le_refl _,aligned,act,_,translated,proof,rfl,rfl⟩
  | publish w k =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj got)
    exact ⟨by simp only [fee]; omega,Nat.le_refl _,aligned,act,_,translated,proof,rfl,rfl⟩
  | input w k =>
    obtain ⟨g,chosen,eq⟩ := Option.map_eq_some_iff.mp got
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have req := CodeC10InputHost.requested.mp chosen
    obtain ⟨_,_,_,_,pos,parity,_⟩ := CodeC10InputHost.geometry req safe.layout.heap aligned
    have enough : cost ≤ s.gas - n := req.funds
    refine ⟨?_,Nat.le_of_lt pos,parity,act,_,translated,proof,g,rfl,rfl,req,fun _ => ?_⟩
    · simp only [fee]
      omega
    · apply (CodeC10InputHost.metered safe (zk.trans mode) bound).mpr
      exact ⟨req,Nat.sub_add_cancel enough⟩

theorem chain (ok : Sound origin s.stage) (mode : origin.zk) (aligned : s.cursor % 8 = 0)
    (bound : Bounded rs) (go : run f rs s cs = some o) :
    Chain f rs s cs o.events o.final := by
  induction cs generalizing s o with
  | nil =>
    cases Option.some.inj go
    exact .nil
  | cons c cs ih =>
    simp only [run,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at go
    obtain ⟨⟨e,t⟩,one,z,rest,rfl⟩ := go
    have first := action ok mode aligned bound one
    exact .cons first (ih (CodeC10TagMachine.soundStep ok first.executed) first.aligned rest)

theorem totals (h : Chain f rs s cs es t) :
    CodeC10TagMachine.run s.stage es = some t.stage ∧
    t.gas + amount cs = s.gas ∧ s.cursor ≤ t.cursor ∧
    (s.cursor % 8 = 0 → t.cursor % 8 = 0) := by
  induction h with
  | nil => exact ⟨rfl,rfl,Nat.le_refl _,id⟩
  | cons a _ ih =>
    refine ⟨?_,?_,Nat.le_trans a.grows ih.2.2.1,fun _ => ih.2.2.2 a.aligned⟩
    · rw [CodeC10TagMachine.run,a.executed,Option.bind_some]
      exact ih.1
    · have rest := ih.2.1
      have part := a.spent
      simp only [amount,List.map_cons,List.sum_cons] at rest ⊢
      omega

theorem history (h : Chain f rs s cs es t) :
    ∃ words, CodeC10TagWords.events f words = some es ∧
      CodeC10TagWords.History f s.stage words t.stage := by
  induction h with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons a _ ih =>
    obtain ⟨r,translated,act,_⟩ := a.service
    obtain ⟨words,go,more⟩ := ih
    exact ⟨r::words,by rw [CodeC10TagWords.events,translated,go]; rfl,.cons act more⟩

end SoraSwap.CodeC10InputSteps
