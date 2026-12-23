/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10InputIsolation

/-! Convert a capture to the exact events consumed by the tag checker.
An ordinary snapshot has no prior private execution to synthesize. -/
namespace SoraSwap.CodeC10InputReplay
open CodeC10Image (File)
open CodeC10ScrubState (Image)
open CodeC10TagStage (Sound start)
open CodeC10TagBoundary (Past idle finish Alike)
open CodeC10InputTransport (Packet Bounded retain)
open CodeC10InputSteps (State Output Command Chain amount run)
open CodeC10TagMachine (ready opened)
open CodeC10InputEffects (Ordered)

structure Capture where
  file : File
  snapshot : Image
  raw : Packet
  cursor : Nat
  gas : Nat
  path : List Command

def initial (a : Capture) : State := ⟨start a.snapshot,a.cursor,a.gas⟩

def eligible (a : Capture) :=
  ready a.snapshot && retain a.raw && decide
    (a.cursor % 8 = 0 ∧ a.cursor ≤ a.snapshot.layout.heap ∧ a.gas < 2^64)

def execute (a : Capture) :=
  if eligible a then run a.file a.raw (initial a) a.path else none

structure Verified (a : Capture) (o : Output) : Prop where
  bounded : Bounded a.raw
  execution : Chain a.file a.raw (initial a) a.path o.events o.final
  code : ∃ words, CodeC10TagWords.events a.file words = some o.events ∧
    CodeC10TagWords.History a.file (start a.snapshot) words o.final.stage
  gas : o.final.gas + amount a.path = a.gas
  cursor : a.cursor ≤ o.final.cursor ∧ o.final.cursor % 8 = 0
  allocations : Ordered (initial a) o.final o.events
  replay : finish ⟨a.snapshot,o.events⟩ = some o.final.stage
  sound : Sound a.snapshot o.final.stage

structure Related (a b : Capture) : Prop where
  file : a.file = b.file
  snapshot : CodeC10TagIsolation.Same a.snapshot b.snapshot
  admission : retain a.raw = retain b.raw
  packet : CodeC10InputTransport.Alike a.raw b.raw
  cursor : a.cursor = b.cursor
  gas : a.gas = b.gas
  instructions : a.path = b.path

inductive Source where
  | ordinary (vm : Image)
  | privateRun (data : Capture)

def prepare : Source → Option Past
  | .ordinary vm => if !vm.zk && idle vm then some ⟨vm,[]⟩ else none
  | .privateRun a => (execute a).map fun o => ⟨a.snapshot,o.events⟩

def Recorded (z : Source) (p : Past) : Prop :=
  match z with
  | .ordinary vm => vm.zk = false ∧ idle vm ∧ p = ⟨vm,[]⟩
  | .privateRun a => ∃ o, execute a = some o ∧ Verified a o ∧ p = ⟨a.snapshot,o.events⟩

inductive Similar : Source → Source → Prop where
  | ordinary (vm : Image) : Similar (.ordinary vm) (.ordinary vm)
  | runs {a b} : Related a b → Similar (.privateRun a) (.privateRun b)

variable {a b : Capture} {o : Output} {x y : Source} {p : Past}

theorem verified (go : execute a = some o) : Verified a o := by
  unfold execute at go
  split at go
  · rename_i ok
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,CodeC10InputTransport.retained] at ok
    have init := opened ok.1.1
    have mode := (Bool.and_eq_true_iff.mp ok.1.1).1
    have h := CodeC10InputSteps.chain init mode (s := initial a) ok.2.1 ok.1.2 go
    obtain ⟨replayed,spent,more,aligned⟩ := CodeC10InputSteps.totals h
    refine ⟨ok.1.2,h,CodeC10InputSteps.history h,spent,⟨more,aligned ok.2.1⟩,
      CodeC10InputEffects.ordered h,?_,CodeC10TagMachine.soundRun init replayed⟩
    simp only [finish,mode,ite_true,CodeC10TagMachine.replay,ok.1.1]
    exact replayed
  · contradiction

theorem recorded : prepare x = some p ↔ Recorded x p := by
  cases x with
  | ordinary vm =>
    simp only [prepare,Recorded,Bool.and_eq_true,Bool.not_eq_true']
    split
    · rename_i ok
      simp [ok.1,ok.2,eq_comm]
    · rename_i no
      simp
      grind
  | privateRun a =>
    simp only [prepare,Recorded,Option.map_eq_some_iff]
    exact ⟨fun ⟨v,h,eq⟩ => ⟨v,h,verified h,eq.symm⟩,fun ⟨v,h,_,eq⟩ => ⟨v,h,eq.symm⟩⟩

theorem paired (h : Related a b) : Option.Rel CodeC10InputIsolation.Same (execute a) (execute b) := by
  have enabled : eligible a = eligible b := by
    simp only [eligible,CodeC10TagIsolation.readyTogether h.snapshot,h.admission,h.cursor,
      h.snapshot.2.layout,h.gas]
  rw [execute,execute,← enabled]
  split
  · rename_i test
    have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp test).1).1
    have state : CodeC10InputIsolation.Equal (initial a) (initial b) :=
      ⟨⟨h.snapshot.2,CodeC10TagMachine.ordered (opened ok)⟩,h.cursor,h.gas⟩
    rw [h.file,h.instructions]
    exact CodeC10InputIsolation.isolated h.packet state _
  · exact .none

theorem together (h : Similar x y) : Option.Rel Alike (prepare x) (prepare y) := by
  cases h with
  | ordinary vm =>
    rw [prepare]
    split
    · have same : CodeC10ScrubIsolation.Same vm vm :=
        ⟨rfl,rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
      exact .some ⟨⟨rfl,same⟩,.nil⟩
    · exact .none
  | @runs a b eq =>
    simp only [prepare]
    have pair := paired eq
    generalize execute a = l, execute b = r at *
    cases pair with
    | none => exact .none
    | some ok => exact .some ⟨eq.snapshot,ok.2⟩

end SoraSwap.CodeC10InputReplay
