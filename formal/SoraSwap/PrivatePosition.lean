/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrivateHistory

/-!
Recover the private observation for a particular browser delivery by its
position in the projected history. Repeated deliveries may have different
source material, even when their projected events are equal.
-/
namespace SoraSwap.PrivatePosition

open BrowserSubmission (Delivery)
open CredentialBinding (Derive)
open CredentialReads (Reads)
open PrivateHistory (Observation event Authentic Stable)
open PrivateRecord (Nonzero wire)
open PrivateSelection (Material Chosen agrees config)
open SignerTimeline (Population Event)

variable {p : Population}

def At (derive : Derive) (xs : List (Observation p)) (pre : List (Event p))
    (j : Nat) (delivery : Delivery (p.context j)) (post : List (Event p)) : Prop :=
  ∃ left right a, xs = left ++ .browser j delivery a :: right ∧
    left.map event = pre ∧ right.map event = post ∧
    Chosen a (p.secret j) ∧ a.publicKey = derive (p.secret j) ∧
    agrees a delivery.input.secret = true ∧
    ∃ chain other, Reads derive delivery chain other (config a)

variable {derive : Derive} {xs left right : List (Observation p)}
  {pre post : List (Event p)} {j : Nat} {delivery : Delivery (p.context j)}
  {a : Material}

private theorem origin {x : Observation p} (eq : event x = .send j (.browser delivery)) :
    ∃ a, x = .browser j delivery a := by
  cases x <;> simp only [event] at eq <;> cases eq
  exact ⟨_,rfl⟩

theorem located (native : Authentic derive xs) (same : Stable xs)
    (position : xs.map event = pre ++ .send j (.browser delivery) :: post) :
    At derive xs pre j delivery post := by
  obtain ⟨l,tail,split,before,after⟩ := List.map_eq_append_iff.mp position
  obtain ⟨x,r,rfl,eq,rest⟩ := List.map_eq_cons_iff.mp after
  obtain ⟨m,rfl⟩ := origin eq
  have mem : Observation.browser j delivery m ∈ xs := by rw [split]; simp
  obtain ⟨chain,other,read⟩ := native _ mem
  have chosen := same _ _ _ mem
  have source := PrivateSelection.source_iff.mpr chosen
  obtain ⟨_,⟨_,original,pair⟩,_⟩ := CredentialReads.delivered read
  have verified := pair.trans (congrArg derive (CredentialReads.unique original source))
  exact ⟨l,r,m,split,before,rest,chosen,verified,PrivateSelection.frozen.mpr source,
    chain,other,read⟩

theorem indexed (split : xs = left ++ .browser j delivery a :: right)
    (before : left.map event = pre) :
    xs[pre.length]? = some (.browser j delivery a) := by
  rw [← before,List.length_map,split]
  simp

/-- The prefix fixes the occurrence even if the event occurs elsewhere. -/
theorem unique {l r : List (Observation p)} {b : Material}
    (first : xs = left ++ .browser j delivery a :: right) (before : left.map event = pre)
    (second : xs = l ++ .browser j delivery b :: r) (prior : l.map event = pre) :
    a = b := by
  have eq := (indexed first before).symm.trans (indexed second prior)
  cases eq
  rfl

/-- A file source includes the exact bytes and their successful admission. -/
theorem sources (found : At derive xs pre j delivery post) :
    ∃ a : Material, xs[pre.length]? = some (.browser j delivery a) ∧
      Nonzero (p.secret j) ∧ a.publicKey = derive (p.secret j) ∧
      ((∃ key, a.direct = some key ∧ a.file = none ∧ key.val = p.secret j) ∨
       (a.direct = none ∧ ∃ lf, a.file = some (some (wire (p.secret j) lf)) ∧
         PrivateAdmission.read (wire (p.secret j) lf) = some (p.secret j))) := by
  obtain ⟨l,r,m,split,before,_,chosen,verified,_⟩ := found
  refine ⟨m,indexed split before,PrivateSelection.positive chosen,verified,?_⟩
  rcases chosen with direct | ⟨absent,ok,lf,file⟩
  · exact .inl direct
  · exact .inr ⟨absent,lf,file,PrivateAdmission.admitted ok lf⟩

end SoraSwap.PrivatePosition
