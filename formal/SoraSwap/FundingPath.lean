/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FundingPorts

/-! Walk alternating pairs of local allocations and transfers. Reversing
the path exchanges the two lookups. Distance decreases at each transfer,
so an account may appear again without creating an infinite path. -/
namespace SoraSwap.FundingPath
variable {α : Type} {L C : α → α → Prop} {x y z w : α}

inductive Path (L C : α → α → Prop) : α → α → Prop
  | one {x y : α} (edge : L x y) : Path L C x y
  | more {x y z w : α} (edge : L x y) (via : C y z) (tail : Path L C z w) : Path L C x w

theorem Path.append (p : Path L C x y) (c : C y z) (l : L z w) : Path L C x w := by
  induction p with
  | one edge => exact .more edge c (.one l)
  | more edge via _ ih => exact .more edge via (ih c)

theorem Path.reverse (p : Path L C x y) : Path (flip L) (flip C) y x := by
  induction p with
  | one edge => exact .one edge
  | more edge via _ ih => exact ih.append via edge

def walk (leg jump : α → Option α) : Nat → α → Option α
  | 0,_ => none
  | k+1,x => do
    let y ← leg x
    match jump y with
    | none => some y
    | some z => walk leg jump k z

structure Direction (L C : α → α → Prop) (enter leave : α → Prop)
    (leg jump : α → Option α) (dist : α → Nat) : Prop where
  available : ∀ x, enter x → ∃ y, L x y
  next : ∀ {x y}, L x y → leave y ∨ ∃ z, C y z ∧ enter z
  shorter : ∀ {x y z}, L x y → C y z → dist z < dist x
  select : ∀ {x y}, L x y → leg x = some y
  follow : ∀ {y z}, C y z → jump y = some z
  done : ∀ {y}, leave y → jump y = none

variable {enter leave : α → Prop} {leg jump : α → Option α} {dist : α → Nat}
  {fuel : Nat}

theorem Direction.existsPath (d : Direction L C enter leave leg jump dist)
    (ok : enter x) (enough : dist x < fuel) : ∃ y, Path L C x y ∧ leave y := by
  induction fuel generalizing x with
  | zero => omega
  | succ k ih =>
    obtain ⟨y,edge⟩ := d.available x ok
    rcases d.next edge with last | ⟨z,link,more⟩
    · exact ⟨y,.one edge,last⟩
    have := d.shorter edge link
    obtain ⟨w,tail,final⟩ := ih more (by omega)
    exact ⟨w,.more edge link tail,final⟩

theorem Direction.replay (d : Direction L C enter leave leg jump dist)
    (p : Path L C x y) (last : leave y) (enough : dist x < fuel) :
    walk leg jump fuel x = some y := by
  induction p generalizing fuel with
  | one edge =>
    cases fuel with
    | zero => omega
    | succ k => simp [walk,d.select edge,d.done last]
  | more edge via _ ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      have less := d.shorter edge via
      simp only [walk,d.select edge,Option.bind_eq_bind,Option.bind_some,d.follow via]
      exact ih last (by omega)

theorem Direction.unique (d : Direction L C enter leave leg jump dist)
    (first : Path L C x y) (one : leave y) (second : Path L C x z) (two : leave z) : y = z :=
  Option.some.inj ((d.replay first one (Nat.lt_succ_self _)).symm.trans
    (d.replay second two (Nat.lt_succ_self _)))

end SoraSwap.FundingPath
