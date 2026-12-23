/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10TagStage

/-! Replay data effects of a previous private-mode VM. The caller supplies
the path of successful operations, including accepted host allocations and
public writes. No store tag, load tag or intermediate register is an input.
These checks supplement instruction fetch, ordinary permissions and the
host's validation of the selected input. -/
namespace SoraSwap.CodeC10TagMachine
open CodeC10TagStage (Stage change push Sound Pair)
open CodeC10TagRegisters (write binary immediate)
open CodeC10TagMemory (permit spill)
open CodeC10WordMemory (valid effective deposit)
open CodeC10ScrubState (Image)
open CodeC10ScrubRegisters (File)
open CodeC10Region (Store)
open CodeC10GuestISA (Alu)
open CodeC10BytePC (Word)

inductive Event where
  | binary (op : Alu) (dst lhs rhs : Nat)
  | immediate (op : Alu) (dst src : Nat) (disp : Int)
  | constant (dst : Nat) (value : Word)
  | load (dst base : Nat) (disp : Int)
  | store (src base : Nat) (disp : Int) (slots : Nat)
  | receive (envelope : Store) (slots : Nat)
  | publish (write : Store) (slots : Nat)
  | requirePublic (registers : List Nat)

def address (p : Stage) (x : Nat) (k : Int) :=
  effective p.vm.regs.words x k

def fetch (p : Stage) (d x : Nat) (k : Int) : Option Stage :=
  let a := address p x k
  if d < 32 ∧ x < 32 ∧ p.vm.regs.tags x = false ∧ valid a then
    (CodeC10TagMemory.load true p.vm.labels p.vm.layout.top a 8).map fun tag =>
      change p (write p.vm.regs d (CodeC10WordMemory.load p.vm.mem a) tag)
  else none

def save (p : Stage) (r x : Nat) (k : Int) (slots : Nat) : Option Stage :=
  let a := address p x k
  let f := p.vm.regs
  if r < 32 ∧ x < 32 ∧ f.tags x = false ∧ valid a ∧ spill true (f.tags r) p.vm.layout.top a 8
  then push p (deposit f.words r x k) (f.tags r) slots
  else none

def receive (p : Stage) (w : Store) (slots : Nat) : Option Stage :=
  if permit true p.vm.regs.tags [10,11] ∧ 0x100000 ≤ w.range.start ∧
      w.range.stop ≤ 0x100000 + p.vm.layout.heap then
    (push p w true slots).map fun q =>
      change q (write q.vm.regs 10 (BitVec.ofNat 64 w.range.start) true)
  else none

def step (p : Stage) : Event → Option Stage
  | .binary op d x y =>
    if d < 32 ∧ x < 32 ∧ y < 32 then some (change p (binary p.vm.regs op d x y)) else none
  | .immediate op d x k =>
    if d < 32 ∧ x < 32 then some (change p (immediate p.vm.regs op d x k)) else none
  | .constant d v =>
    if d < 32 then some (change p (write p.vm.regs d v false)) else none
  | .load d x k => fetch p d x k
  | .store r x k slots => save p r x k slots
  | .receive w slots => receive p w slots
  | .publish w slots => push p w false slots
  | .requirePublic rs =>
    if rs.all (fun x => x < 32) && permit true p.vm.regs.tags rs then some p else none

def run (p : Stage) : List Event → Option Stage
  | [] => some p
  | e::es => (step p e).bind fun t => run t es

def ready (s : Image) :=
  s.zk && CodeC10ScrubReplay.withinBounds s []

def replay (s : Image) (es : List Event) :=
  if ready s then run (CodeC10TagStage.start s) es else none

variable {s : Image} {p q : Stage} {e : Event} {es : List Event} {r x d slots : Nat}
    {k : Int} {w : Store}

theorem bank (ok : Sound s p) : CodeC10ScrubRegisters.valid p.vm.regs :=
  ok.valid.2.2.2.1

theorem fetched (go : fetch p d x k = some q) :
    d < 32 ∧ x < 32 ∧ p.vm.regs.tags x = false ∧ valid (address p x k) ∧
    ∃ tag, CodeC10TagMemory.load true p.vm.labels p.vm.layout.top (address p x k) 8 = some tag ∧
      q = change p (write p.vm.regs d (CodeC10WordMemory.load p.vm.mem (address p x k)) tag) := by
  unfold fetch at go
  dsimp only at go
  split at go
  · rename_i ok
    obtain ⟨tag,seen,rfl⟩ := Option.map_eq_some_iff.mp go
    exact ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2,tag,seen,rfl⟩
  · contradiction

theorem saved (go : save p r x k slots = some q) :
    p.vm.regs.tags x = false ∧
    (p.vm.regs.tags r = true → 0x300000 ≤ address p x k ∧ address p x k + 8 ≤ p.vm.layout.top) ∧
    push p (deposit p.vm.regs.words r x k) (p.vm.regs.tags r) slots = some q := by
  unfold save at go
  dsimp only at go
  split at go
  · rename_i ok
    refine ⟨ok.2.2.1,?_,go⟩
    intro tag
    have pass := ok.2.2.2.2
    rw [tag] at pass
    exact (CodeC10TagMemory.spills.mp pass).2
  · contradiction

theorem received (go : receive p w slots = some q) :
    0x100000 ≤ w.range.start ∧ w.range.stop ≤ 0x100000 + p.vm.layout.heap ∧
    ∃ t, push p w true slots = some t ∧
      q = change t (write t.vm.regs 10 (BitVec.ofNat 64 w.range.start) true) := by
  unfold receive at go
  split at go
  · rename_i ok
    obtain ⟨t,seen,rfl⟩ := Option.map_eq_some_iff.mp go
    exact ⟨ok.2.1,ok.2.2,t,seen,rfl⟩
  · contradiction

open CodeC10TagStage (changed extended)
open CodeC10TagRegisters (preserved)

theorem soundStep (ok : Sound s p) (go : step p e = some q) : Sound s q := by
  cases e with
  | binary | immediate | constant =>
    rw [step] at go
    split at go
    · cases Option.some.inj go
      exact changed ok (preserved (bank ok))
    · contradiction
  | load =>
    obtain ⟨_,_,_,_,_,_,rfl⟩ := fetched go
    exact changed ok (preserved (bank ok))
  | store => exact extended ok (saved go).2.2
  | receive =>
    obtain ⟨_,_,_,act,rfl⟩ := received go
    have next := extended ok act
    exact changed next (preserved (bank next))
  | publish => exact extended ok go
  | requirePublic =>
    rw [step] at go
    split at go
    · cases Option.some.inj go
      exact ok
    · contradiction

theorem soundRun (ok : Sound s p) (go : run p es = some q) : Sound s q := by
  induction es generalizing p with
  | nil =>
    cases Option.some.inj go
    exact ok
  | cons e es ih =>
    obtain ⟨_,first,more⟩ := Option.bind_eq_some_iff.mp go
    exact ih (soundStep ok first) more

theorem opened (ok : ready s) : Sound s (CodeC10TagStage.start s) := by
  simp only [ready,CodeC10ScrubReplay.withinBounds,Bool.and_eq_true,
    CodeC10ScrubState.accepted] at ok
  exact CodeC10TagStage.initial ok.2.1.1
    ((CodeC10ScrubWalk.validated ok.2.1.1.2.2.2.2).mp ok.2.1.2)

theorem sound (go : replay s es = some q) :
    s.zk ∧ Sound s q ∧ CodeC10ScrubReplay.rebuild (CodeC10TagStage.source s q) = some q.vm := by
  unfold replay at go
  split at go
  · rename_i ok
    have proof := soundRun (opened ok) go
    exact ⟨(Bool.and_eq_true_iff.mp ok).1,proof,CodeC10TagStage.sound proof⟩
  · contradiction

theorem ordered (ok : Sound s p) : CodeC10ScrubRanges.Canonical p.vm.labels := by
  have ran := ok.ran
  simp only [CodeC10ScrubHistory.apply,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ran
  obtain ⟨_,go,eq⟩ := ran
  rw [← eq]
  exact CodeC10ScrubHistory.canonical ok.valid.2.2.2.2 go

end SoraSwap.CodeC10TagMachine
