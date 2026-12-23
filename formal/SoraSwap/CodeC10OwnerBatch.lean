/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10OwnerMap
import SoraSwap.CodeC10OwnerCursor
import SoraSwap.CodeC10Guest

/-! Ordinary memory checks and strict-frame commits must agree on the
same stores in the same order. Once an output byte precedes the cursor
it is immutable, even if a forward write skipped that byte. -/
namespace SoraSwap.CodeC10OwnerBatch
open CodeC10OwnerMap (Map Valid allow Checked Writable write_iff bounds)
open CodeC10OwnerCursor (capacity advance located prior future)
open CodeC10Region (Memory Region Store inside)
open CodeC10MemoryPort (Space writes)
open CodeC10Guest (State Context adjust commit)
open CodeC10GuestISA (Action Reply)
open CodeC10ByteTrace (Trail)
open CodeC10ControlStep (Bank)

/-- Host writes may be whole byte ranges. Guest stores have already
passed the ISA's alignment check. -/
def record (x : Map) (c : Nat) (r : Region) :=
  if allow x r true then advance c r else none

def check (x : Map) : Nat → List Store → Option Nat
  | c,[] => some c
  | c,w::ws => (record x c w.range).bind fun k => check x k ws

def locked (x : Map) (i : Nat) := ¬allow x ⟨i,i+1⟩ true

structure Safe (x : Map) (c k : Nat) (m n : Memory) : Prop where
  monotone : c ≤ k
  bounded : k ≤ capacity
  same : ∀ i, locked x i ∨ prior c i ∨ future k i → m i = n i

variable {x : Map} {c k l i : Nat} {r : Region} {m n h : Memory}
  {p q : Space} {ws : List Store} {g : Context} {s u : State}
  {a : Action} {t : Trail} {b : Bank} {res : Reply}

theorem Safe.refl (x : Map) (c : Nat) (m : Memory) (small : c ≤ capacity) : Safe x c c m m :=
  ⟨Nat.le_refl _,small,fun _ _ => rfl⟩

theorem Safe.trans (one : Safe x c k m n) (two : Safe x k l n h) : Safe x c l m h := by
  refine ⟨Nat.le_trans one.monotone two.monotone,two.bounded,?_⟩
  intro i status
  rcases status with no|old|later
  · exact (one.same i (.inl no)).trans (two.same i (.inl no))
  · exact (one.same i (.inr (.inl old))).trans
      (two.same i (.inr (.inl (CodeC10OwnerCursor.earlier old one.monotone))))
  · exact (one.same i (.inr (.inr (CodeC10OwnerCursor.later later two.monotone)))).trans
      (two.same i (.inr (.inr later)))

theorem readOnly (ok : Valid x) (atByte : i < x.code ∨ (0x200000 ≤ i ∧ i < 0x210000)) :
    locked x i := by
  unfold locked
  rw [write_iff ok (by dsimp; omega)]
  simp only [Writable,Checked]
  unfold Valid at ok
  omega

theorem Safe.immutable (go : Safe x c k m n) (ok : Valid x)
    (atByte : i < x.code ∨ (0x200000 ≤ i ∧ i < 0x210000)) : m i = n i :=
  go.same i (.inl (readOnly ok atByte))

theorem stored (ok : Valid x) (write : allow x r true) (hit : inside r i) :
    allow x ⟨i,i+1⟩ true ∧ (0x210000 ≤ i → i < 0x218000 → located r) := by
  simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at hit
  rw [write_iff ok (by omega)] at write
  rw [write_iff ok (by dsimp; omega)]
  simp only [Checked,Writable,located,Valid] at *
  omega

theorem intact (ok : Valid x) (small : c ≤ capacity) (moved : record x c r = some k)
    (status : locked x i ∨ prior c i ∨ future k i) : ¬inside r i := by
  unfold record at moved
  split at moved
  · rename_i write
    intro hit
    obtain ⟨permitted,whereAt⟩ := stored ok write hit
    have live : located r := by
      rcases status with deny|old|later
      · exact (deny permitted).elim
      · unfold prior at old
        unfold capacity at small
        exact whereAt old.1 (by omega)
      · unfold future at later
        exact whereAt (by omega) later.2
    exact CodeC10OwnerCursor.outside moved live (status.resolve_left (fun h => h permitted)) hit
  · contradiction

theorem written (ok : Valid x) (small : c ≤ capacity) {w : Store}
    (moved : record x c w.range = some k) (go : CodeC10MemoryPort.write p w = some q) :
    Safe x c k p.mem q.mem := by
  have step : advance c w.range = some k := by
    unfold record at moved
    split at moved
    · exact moved
    · contradiction
  refine ⟨CodeC10OwnerCursor.moves step,CodeC10OwnerCursor.bounded small step,?_⟩
  intro i status
  have missed := intact ok small moved status
  rcases p with ⟨_|⟨s,ss⟩,m⟩
  · contradiction
  simp only [CodeC10MemoryPort.write] at go
  split at go
  · cases Option.some.inj go
    simp [CodeC10WordMemory.applyStore,CodeC10Region.memory,missed]
  · contradiction

theorem batch (ok : Valid x) (small : c ≤ capacity)
    (moved : check x c ws = some k) (go : writes p ws = some q) :
    Safe x c k p.mem q.mem := by
  induction ws generalizing p c with
  | nil =>
    cases Option.some.inj moved
    cases Option.some.inj go
    exact .refl _ _ _ small
  | cons w ws ih =>
    obtain ⟨l,move,rest⟩ := Option.bind_eq_some_iff.mp moved
    obtain ⟨t,write,tail⟩ := Option.bind_eq_some_iff.mp go
    have one := written ok small move write
    exact one.trans (ih one.bounded rest tail)

theorem adjusted (go : adjust g t a b p = some q) : p.mem = q.mem := by
  unfold adjust at go
  generalize t.link = link at go
  cases link with
  | some =>
    simp only [bind,Option.bind_eq_some_iff] at go
    obtain ⟨_,_,_,_,push⟩ := go
    unfold CodeC10MemoryPort.push at push
    split at push
    · contradiction
    · split at push
      · cases Option.some.inj push; rfl
      · contradiction
  | none =>
    cases a with
    | leave =>
      simp only [CodeC10MemoryPort.pop] at go
      split at go
      · split at go
        · cases Option.some.inj go; rfl
        · contradiction
      · contradiction
    | _ => cases Option.some.inj go; rfl

theorem committed (ok : Valid x) (small : c ≤ capacity)
    (moved : check x c res.stores = some k) (go : commit g s t a res = some u) :
    Safe x c k s.space.mem u.space.mem := by
  simp only [commit,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at go
  obtain ⟨p,write,q,move,rfl⟩ := go
  have safe := batch ok small moved write
  rw [adjusted move] at safe
  exact safe

end SoraSwap.CodeC10OwnerBatch
