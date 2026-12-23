/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EventCoverage

/-! Every asset or definition wrapper in a successful audit reaches
the projection at its original position. An unsupported enclosed type
forces rejection of the whole capture. -/
namespace SoraSwap.EventInclusion
open StateRoot (Bytes)
open EventWire (single split box tag wrap decode route)
open KeyedDefinition (pack unique)
open EventProjection (project Indexed Item read)

theorem singleField (x : Bytes) :
    single (pack [x]) = none ∨ single (pack [x]) = some x := by
  cases eq : single (pack [x]) with
  | none => exact .inl rfl
  | some y =>
    have same := unique (EventWire.one y eq)
    cases same
    exact .inr rfl

theorem variant (k : UInt8) (x : Bytes) :
    split (tag k x) = none ∨ split (tag k x) = some (k,x) := by
  cases eq : split (tag k x) with
  | none => exact .inl rfl
  | some pair =>
    obtain ⟨j,y⟩ := pair
    have same := EventWire.tagged eq
    simp only [tag,List.cons_append,List.nil_append,List.cons.injEq,true_and] at same
    obtain ⟨rfl,body⟩ := same
    cases unique body
    exact .inr rfl

theorem data (t : UInt8) (body : Bytes) (pass : route (box (tag t body)) = some .other) :
    t ≠ 3 ∧ t ≠ 4 ∧ (t = 1 → ∀ u x, body = tag u x → u ≠ 2 ∧ u ≠ 3) := by
  let a := tag t body
  let b := pack [a]
  let c := pack [b]
  change route (tag 2 c) = some .other at pass
  unfold route at pass
  rcases variant 2 c with h | h
  · simp [h] at pass
  simp [h,guard] at pass
  rcases singleField b with s | s
  · simp [c,s] at pass
  rw [show single c = some b from s] at pass
  rcases singleField a with p | p
  · simp [b,p] at pass
  simp [show single b = some a from p] at pass
  rcases variant t body with v | v
  · simp [a,v] at pass
  simp [a,v] at pass
  refine ⟨?_,?_,?_⟩
  · intro eq
    subst t
    simp at pass
  · intro eq
    subst t
    simp at pass
  · intro eq u x part
    subst t body
    rcases variant u x with z | z
    · simp [z] at pass
    constructor <;> intro hbad <;> subst u <;> simp [z] at pass <;>
      obtain ⟨_,_,bad⟩ := Option.bind_eq_some_iff.mp pass <;>
      split at bad <;> cases bad

theorem neverSkipped (domain : Option Bytes) (kind : Bool) (inner : Bytes) :
    decode (wrap domain kind inner) ≠ .unrelated := by
  intro skipped
  have h := EventWire.unrelated skipped
  cases domain with
  | none =>
    cases kind
    · exact (data _ _ h).1 rfl
    · exact (data _ _ h).2.1 rfl
  | some key =>
    cases kind
    · exact ((data _ _ h).2.2 rfl 3 _ rfl).2 rfl
    · exact ((data _ _ h).2.2 rfl 2 _ rfl).1 rfl

theorem present {actual : List Bytes} {rows : List Indexed} {j : Nat}
    {domain : Option Bytes} {kind : Bool} {inner : Bytes}
    (ok : project decode 0 actual = some rows)
    (atIndex : actual[j]? = some (wrap domain kind inner)) :
    ∃ (x : Item Bytes) (e : EventProjection.Effect Nat), Indexed.mk j ⟨x.domain,e⟩ ∈ rows ∧
      decode (wrap domain kind inner) = .asset x ∧ read x.effect = some e ∧
      wrap domain kind inner = EventWire.encode x := by
  obtain ⟨x,e,parsed,amount⟩ :=
    (EventProjection.supported ok _ (List.mem_of_getElem? atIndex)).resolve_left
      (neverSkipped _ _ _)
  have item := (EventProjection.position ok j ⟨x.domain,e⟩).2 ⟨_,x,atIndex,parsed,rfl,amount⟩
  exact ⟨x,e,by simpa using item,parsed,amount,(EventWire.selected parsed).1⟩

end SoraSwap.EventInclusion
