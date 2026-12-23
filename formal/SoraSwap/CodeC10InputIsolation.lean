/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10InputEffects

/-! The input service reads its selectors from the current register
file. For related transports, derive equal heap cursors and remaining
gas, as well as aligned histories for the cleanup proof. -/
namespace SoraSwap.CodeC10InputIsolation
open CodeC10InputTransport (Packet Alike)
open CodeC10InputSteps (Op Command State Output plan advance run)
open CodeC10TagWords (translate Record)
open CodeC10TagMachine (Event step)
open CodeC10TagIsolation (Matching Parallel)
open CodeC10TagStage (Pair)
open CodeC10Image (File)
open CodeC10Region (Store)

def Equal (s t : State) := Pair s.stage t.stage ∧ s.cursor = t.cursor ∧ s.gas = t.gas

def Same (x y : Output) := Equal x.final y.final ∧ Parallel x.events y.events

inductive Aligned : Record → Record → Prop where
  | fixed (r : Record) : Aligned r r
  | privateRead {w v : Store} {n k : Nat} :
      w.range = v.range → Aligned (.input n w k) (.input n v k)

def Scheduled (a b : Record × Nat) := Aligned a.1 b.1 ∧ a.2 = b.2
def Together (a b : Event × State) := Matching a.1 b.1 ∧ Equal a.2 b.2

variable {s t : State} {f : File} {rs ts : Packet} {r v : Record} {gas : Nat}

theorem both {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    {l r : Option α} {f g : α → Option β}
    (eq : Option.Rel R l r) (next : ∀ a b, R a b → Option.Rel S (f a) (g b)) :
    Option.Rel S (l.bind f) (r.bind g) := by
  cases eq with
  | none => exact .none
  | some ok => exact next _ _ ok

theorem scheduled (sim : Alike rs ts) (same : Equal s t) (op : Op) :
    Option.Rel Scheduled (plan rs s gas op) (plan ts t gas op) := by
  cases op with
  | data | publish => exact .some ⟨.fixed _,same.2.1⟩
  | input w k =>
    have go := CodeC10InputHost.paired (gas := gas) (u := s.cursor) sim same.1
    simp only [plan,← same.2.1]
    generalize CodeC10InputHost.issue rs s.stage.vm s.cursor gas = l,
      CodeC10InputHost.issue ts t.stage.vm s.cursor gas = r at *
    cases go with
    | none => exact .none
    | some eq => exact .some ⟨.privateRead eq.1,eq.2⟩

theorem translated (h : Aligned r v) :
    Option.Rel Matching (translate f r) (translate f v) := by
  cases h with
  | fixed =>
    cases translate f r with
    | none => exact .none
    | some => exact .some (.fixed _)
  | privateRead eq =>
    rw [translate,translate]
    split
    · exact .some (.input eq)
    · exact .none

theorem transition (sim : Alike rs ts) (same : Equal s t) (c : Command) :
    Option.Rel Together (advance f rs s c) (advance f ts t c) := by
  simp only [advance,← same.2.2]
  split
  · exact .none
  · apply both (scheduled sim same c.op)
    rintro ⟨r,u⟩ ⟨v,z⟩ ⟨h,cur⟩
    apply both (translated h)
    intro a b eq
    apply both (CodeC10TagIsolation.related same.1 eq)
    intro p q ok
    exact .some ⟨eq,ok,cur,rfl⟩

theorem isolated (sim : Alike rs ts) (same : Equal s t) (cs : List Command) :
    Option.Rel Same (run f rs s cs) (run f ts t cs) := by
  induction cs generalizing s t with
  | nil => exact .some ⟨same,.nil⟩
  | cons c cs ih =>
    rw [run,run]
    apply both (transition sim same c)
    rintro ⟨e,u⟩ ⟨a,v⟩ ⟨pair,matchState⟩
    apply both (ih matchState)
    intro x y eq
    exact .some ⟨eq.1,.cons pair eq.2⟩

end SoraSwap.CodeC10InputIsolation
