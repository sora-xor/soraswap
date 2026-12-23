/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ScrubIsolation
import SoraSwap.CodeC10ScrubRangesWalk

/-! Reconstruct the tags accompanying a supplied history of successful
memory writes, newest first as in CodeC10Region. Slots are available
capacity after reservation. Labels are the effective privacy outcomes
of the owner of each write. -/
namespace SoraSwap.CodeC10ScrubHistory
open CodeC10Region (Region Memory Store inside memory)
open CodeC10ScrubRanges (Covered Canonical needs)
open CodeC10ScrubRangesWalk (walk edited visits)
open CodeC10ScrubState (Image clean)
open CodeC10Bitmap (Byte)

structure Edit where
  write : Store
  hidden : Bool
  capacity : Nat

def edit (xs : List Region) (e : Edit) : Option (List Region) := do
  guard (xs.length ≤ e.capacity ∧ (needs xs e.write.range e.hidden → xs.length < e.capacity))
  return walk xs e.write.range e.hidden

def replay (xs : List Region) : List Edit → Option (List Region)
  | [] => some xs
  | e::es => (replay xs es).bind (fun ys => edit ys e)

def last : List Edit → Nat → Option (Bool × Byte)
  | [],_ => none
  | e::es,i =>
    if inside e.write.range i then some (e.hidden,e.write.byteAt (i-e.write.range.start))
    else last es i

def apply (s : Image) (es : List Edit) : Option Image := do
  let labels ← replay s.labels es
  return {s with labels, mem := memory s.mem (es.map Edit.write)}

variable {xs ys : List Region} {e : Edit} {es : List Edit} {s u t : Image}
  {i : Nat} {m : Memory}

theorem room (h : Canonical xs) (space : xs.length ≤ e.capacity) :
    edit xs e = some ys ↔
    ys = walk xs e.write.range e.hidden ∧ ys.length ≤ e.capacity := by
  have fits := CodeC10ScrubRangesSlots.fits h e.write.range e.hidden space
  rw [← visits h] at fits
  simp only [edit,guard,bind,pure]
  split
  · rename_i ok
    simp [eq_comm]
    intro a
    rw [a]
    exact fits.mpr ok.2
  · rename_i no
    apply iff_of_false (by change ¬(none : Option (List Region)) = some ys; simp)
    intro fail
    obtain ⟨rfl,le⟩ := fail
    exact no ⟨space,fits.mp le⟩

theorem admitted (h : Canonical xs) (ran : edit xs e = some ys) :
    Canonical ys ∧ ys.length ≤ e.capacity ∧
      ∀ i, Covered ys i ↔ if inside e.write.range i then e.hidden = true else Covered xs i := by
  have bound : xs.length ≤ e.capacity := by
    unfold edit guard at ran
    split at ran
    · exact (by assumption : xs.length ≤ e.capacity ∧
        (needs xs e.write.range e.hidden → xs.length < e.capacity)).1
    · contradiction
  obtain ⟨rfl,le⟩ := (room h bound).mp ran
  obtain ⟨ok,labels,_⟩ := edited h e.write.range e.hidden
  exact ⟨ok,le,fun i => by simpa [inside] using labels i⟩

theorem canonical (h : Canonical xs) (go : replay xs es = some ys) : Canonical ys := by
  induction es generalizing ys with
  | nil =>
    cases Option.some.inj go
    exact h
  | cons e es ih =>
    obtain ⟨_,prior,lastEdit⟩ := Option.bind_eq_some_iff.mp go
    exact (admitted (ih prior) lastEdit).1

theorem latest (h : Canonical xs) (go : replay xs es = some ys) (m : Memory) (i : Nat) :
    match last es i with
    | none => (Covered ys i ↔ Covered xs i) ∧ memory m (es.map Edit.write) i = m i
    | some (secret,b) => (Covered ys i ↔ secret = true) ∧ memory m (es.map Edit.write) i = b := by
  induction es generalizing ys with
  | nil =>
    cases Option.some.inj go
    exact ⟨Iff.rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨zs,prior,changed⟩ := Option.bind_eq_some_iff.mp go
    have old := ih prior
    have eq := (admitted (canonical h prior) changed).2.2 i
    cases flag : inside e.write.range i with
    | true => simp [memory,last,flag,eq]
    | false =>
      simp only [flag,Bool.false_eq_true,ite_false] at eq
      simpa only [last,List.map_cons,memory,flag,Bool.false_eq_true,ite_false,eq] using old

theorem retired (h : Canonical s.labels) (ran : apply s es = some u)
    (go : clean u = some t) (i : Nat) :
    match last es i with
    | none => (Covered s.labels i → t.mem i = 0) ∧ (¬Covered s.labels i → t.mem i = s.mem i)
    | some (hidden,b) => t.mem i = if hidden then 0 else b := by
  have final := CodeC10ScrubState.done go
  simp only [apply,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ran
  obtain ⟨labels,run,rfl⟩ := ran
  have info := latest h run s.mem i
  cases prior : last es i with
  | none =>
    rw [prior] at info
    exact ⟨fun hit => final.erased i (info.1.mpr hit),
      fun miss => (final.publicByte i (mt info.1.mp miss)).trans info.2⟩
  | some pair =>
    rcases pair with ⟨hidden,b⟩
    rw [prior] at info
    cases hidden with
    | true => exact final.erased i (info.1.mpr rfl)
    | false => exact (final.publicByte i (fun bad => Bool.false_ne_true (info.1.mp bad))).trans info.2

/-- Final private writes may vary freely. Earlier values hidden by later
writes have no remaining influence on the scrubbed byte. -/
def Visible (s : Image) (es : List Edit) (i : Nat) (b : Byte) :=
  last es i = some (false,b) ∨
  (last es i = none ∧ ¬Covered s.labels i ∧ s.mem i = b)

theorem nonzero (h : Canonical s.labels) (ran : apply s es = some u)
    (go : clean u = some t) {b : Byte} (nz : b ≠ 0) :
    t.mem i = b ↔ Visible s es i b := by
  have seen := retired h ran go i
  unfold Visible
  cases value : last es i with
  | none =>
    rw [value] at seen
    by_cases hit : Covered s.labels i
    · simp [hit,seen.1 hit]
      exact Ne.symm nz
    · simp [hit,seen.2 hit]
  | some pair =>
    rcases pair with ⟨hidden,z⟩
    rw [value] at seen
    cases hidden <;> simp_all only [ite_true,reduceCtorEq,or_false,false_and,
      Prod.mk.injEq,Option.some.injEq,Bool.false_eq_true,ite_false,true_and,
      Bool.true_eq_false,Ne.symm nz]

end SoraSwap.CodeC10ScrubHistory
