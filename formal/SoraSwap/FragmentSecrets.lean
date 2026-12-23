/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FragmentWindows
import SoraSwap.PrincipalPrivacy
import SoraSwap.CodeC10Needles

/-!
Offline fragment checks for the complete credential inventory. Enrollment
ties that inventory to all active and explicitly selected idle signers and
confidential strings. The caller supplies all views to compare, including
any decoded views. Only hexadecimal seed matching folds ASCII case.
-/
namespace SoraSwap.FragmentSecrets

open PrincipalPrivacy (Selection Form)
open SignerTimeline (Population Event)
open CredentialBinding (Uses)
open ClientEcho (utf8)
open CurlRelease.Projection (codecs)
open CodeC10Boundary (Forbidden Selected)
open CodeC10Needles (inventory enumerated)
open SeedEcho.Projection (lower)
open FragmentBudget (Bytes Assembled)

def check {p : Population} (selection : Selection) (es : List (Event p))
    (views : List Bytes) (k threshold : Nat) : Bool :=
  let c := codecs selection.encoding
  let ns := inventory c selection.credentials
  decide (0 < k ∧ 0 < threshold) &&
    PrivateCoverage.ready c selection.credentials es selection.idle selection.confidential &&
    ns.plain.all (FragmentWindows.check views k threshold) &&
    ns.folded.all (FragmentWindows.check (views.map (List.map lower)) k threshold)

structure Safe {p : Population} (selection : Selection) (es : List (Event p))
    (views : List Bytes) (k threshold : Nat) : Prop where
  budget : 0 < k
  positive : 0 < threshold
  ready : PrivateCoverage.Complete (codecs selection.encoding) selection.credentials
    es selection.idle selection.confidential
  targets : ∀ f needle, Forbidden (codecs selection.encoding) selection.credentials f needle →
    FragmentWindows.Safe (views.map (List.map f)) k threshold needle

variable {p : Population} {selection : Selection} {es : List (Event p)}
  {views other : List Bytes} {k l threshold next : Nat} {word raw : Bytes}

theorem check_iff : check selection es views k threshold = true ↔
    Safe selection es views k threshold := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,PrivateCoverage.ready_iff,
    List.all_eq_true,FragmentWindows.check_iff]
  constructor
  · rintro ⟨⟨⟨⟨count,pos⟩,ready⟩,plain⟩,folded⟩
    refine ⟨count,pos,ready,?_⟩
    intro f needle hit
    rcases enumerated.mp hit with ⟨rfl,mem⟩ | ⟨rfl,mem⟩
    · simpa using plain needle mem
    · exact folded needle mem
  · intro ok
    refine ⟨⟨⟨⟨ok.budget,ok.positive⟩,ok.ready⟩,?_⟩,?_⟩
    · intro needle mem
      simpa using ok.targets id needle (enumerated.mpr (.inl ⟨rfl,mem⟩))
    · exact fun n mem => ok.targets lower n (enumerated.mpr (.inr ⟨rfl,mem⟩))

theorem Safe.plain (ok : Safe selection es views k threshold)
    (hit : Forbidden (codecs selection.encoding) selection.credentials id word) :
    FragmentWindows.Safe views k threshold word := by
  simpa using ok.targets _ _ hit

theorem Safe.selected (ok : Safe selection es views k threshold)
    (i : Nat) (use : Uses es i ∨ i ∈ selection.idle) :
    Selected (codecs selection.encoding) selection.credentials (p.secret i) :=
  ok.ready.2.1 i use

theorem Safe.signer (ok : Safe selection es views k threshold)
    (i : Nat) (use : Uses es i ∨ i ∈ selection.idle) :
    FragmentWindows.Safe views k threshold (p.secret i).val :=
  ok.plain (.raw (ok.selected i use))

theorem Safe.sensitive (ok : Safe selection es views k threshold)
    (t : String) (hit : t ∈ selection.confidential) (w : String)
    (nonempty : w ≠ "") (form : Form selection t w) :
    FragmentWindows.Safe views k threshold (utf8 w) :=
  ok.plain (.text ⟨nonempty,t,(ok.ready.2.2 t hit).2,form⟩)

theorem mapped (f : UInt8 → UInt8) (found : Assembled views k raw) :
    Assembled (views.map (List.map f)) k (raw.map f) := by
  induction found with
  | empty => exact .empty
  | cons present ne _ ih =>
    obtain ⟨v,mem,inside⟩ := present
    rw [List.map_append]
    exact .cons ⟨_,List.mem_map_of_mem mem,inside.map f⟩ (by simpa using ne) ih

/-- Each digit may independently be uppercase or lowercase. The byte
    offsets and the fragment budget survive ASCII case folding. -/
theorem Safe.hex (ok : Safe selection es views k threshold)
    (i : Nat) (use : Uses es i ∨ i ∈ selection.idle)
    (digits : SeedEcho.Hex word (p.secret i).val) :
    FragmentWindows.Safe views k threshold word := by
  have safe := ok.targets _ _ (.hex (ok.selected i use))
  rw [← SeedEcho.normalize digits] at safe
  refine ⟨ok.budget,ok.positive,by simpa using safe.2.2.1,?_⟩
  intro part sub len found
  exact safe.2.2.2 _ (sub.map lower) (by simpa using len) (mapped lower found)

/-- The seed scanner's byte predicates hold on every stream the observer
    can construct, including rearranged pieces from different views. -/
theorem Safe.stream (ok : Safe selection es views k threshold)
    (i : Nat) (use : Uses es i ∨ i ∈ selection.idle)
    (found : Assembled views k raw) : SeedEcho.Safe (p.secret i) raw := by
  have key := ok.selected i use
  exact ⟨fun sub => FragmentWindows.whole (ok.signer i use) (found.infix sub),
    fun sub => FragmentWindows.whole (ok.plain (.unpadded key)) (found.infix sub),
    fun sub => FragmentWindows.whole (ok.plain (.envelope key)) (found.infix sub),
    fun sub => FragmentWindows.whole (ok.targets _ _ (.hex key)) ((mapped lower found).infix sub)⟩

theorem Safe.spelling (ok : Safe selection es views k threshold)
    (i : Nat) (use : Uses es i ∨ i ∈ selection.idle)
    (bytes : Bytes) (form : SignerSpelling.Spelling (p.secret i) bytes) :
    ¬ Assembled views k bytes := by
  intro found
  have safe := PrivateRecordPrivacy.no_spelling (ok.stream i use found)
  exact SignerSpelling.excludes_iff.mp safe bytes form ⟨[],[],by simp⟩

theorem restricted (ok : check selection es other l threshold = true)
    (sub : views ⊆ other) (le : k ≤ l) (pos : 0 < k) :
    check selection es views k threshold = true := by
  have safe := check_iff.mp ok
  refine check_iff.mpr ⟨pos,safe.positive,safe.ready,?_⟩
  intro f n hit
  apply FragmentWindows.check_iff.mp
  exact FragmentWindows.restricted (FragmentWindows.check_iff.mpr (safe.targets f n hit))
    (List.map_subset _ sub) le pos

theorem relaxed (ok : check selection es views k threshold = true)
    (le : threshold ≤ next) : check selection es views k next = true := by
  have safe := check_iff.mp ok
  refine check_iff.mpr ⟨safe.budget,Nat.lt_of_lt_of_le safe.positive le,safe.ready,?_⟩
  intro f n hit
  exact FragmentWindows.check_iff.mp (FragmentWindows.relaxed
    (FragmentWindows.check_iff.mpr (safe.targets f n hit)) le)

theorem invalid (bad : k = 0 ∨ threshold = 0) :
    check selection es views k threshold = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have safe := check_iff.mp ok
  exact bad.elim (Nat.ne_of_gt safe.budget) (Nat.ne_of_gt safe.positive)

end SoraSwap.FragmentSecrets
