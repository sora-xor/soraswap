/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Slices

/-! An offline check for arbitrary contiguous response fragments. A
consumer may start decoding in the middle of an escape, so checking
only prefixes from offset zero would give a different specification. -/
namespace SoraSwap.CodeC10Intervals
open ClientEcho (Credentials Covered utf8)
open ClientEcho.Projection (passed)
open SignerTimeline (Population Event)
open SigningFiles (Bytes)
open ResponseTokens (Codecs)
open CodeC10Prefixes (read)
open PrivateCoverage (ready scan)
open CurlRelease (Reading)

def starts (test : Bytes → Bool) (raw : Bytes) :=
  (List.range (raw.length + 1)).all fun i => test (raw.drop i)

def check (c : Codecs) (k : Credentials) {p : Population} (es : List (Event p))
    (idle : List Nat) (texts : List String) (raw : Bytes) :=
  ready c k es idle texts &&
    starts (fun suffix => read c k CodeC10Scan.start [(true,suffix)]) raw

variable {p : Population} {es : List (Event p)} {c : Codecs} {k : Credentials}
    {idle : List Nat} {texts : List String} {raw bs view part : Bytes}

theorem fragments {test : Bytes → Bool} {P : Bytes → Prop}
    (spec : ∀ x, test x = true ↔ ∀ y, List.IsPrefix y x → P y) :
    starts test raw = true ↔ ∀ y, List.IsInfix y raw → P y := by
  rw [starts,List.all_eq_true]
  constructor
  · rintro all y ⟨left,right,rfl⟩
    have pass := all left.length (List.mem_range.mpr (by simp; omega))
    apply (spec _).mp pass y
    rw [List.append_assoc,List.drop_left]
    exact ⟨right,rfl⟩
  · intro all i _
    apply (spec _).mpr
    rintro y ⟨right,eq⟩
    apply all y
    exact ⟨raw.take i,right,by rw [List.append_assoc,eq,List.take_append_drop]⟩

theorem accepted :
    check c k es idle texts raw = true ↔
      ∀ b, List.IsInfix b raw → scan c k es idle texts [(true,b)] = true := by
  have single (x : Bytes) : read c k CodeC10Scan.start [(true,x)] = true ↔
      ∀ y, List.IsPrefix y x → passed c k [(true,y)] = true := by
    simp [CodeC10Prefixes.accepted,CodeC10Prefixes.all_iff]
  rw [check,Bool.and_eq_true,fragments single]
  simp only [scan,Bool.and_eq_true]
  exact ⟨fun ⟨s,h⟩ b cut => ⟨s,h b cut⟩,
    fun h => ⟨(h raw (by simp)).1,fun b cut => (h b cut).2⟩⟩

theorem narrow (ok : check c k es idle texts raw = true) (hit : List.IsInfix bs raw) :
    check c k es idle texts bs = true :=
  accepted.mpr fun _ cut => accepted.mp ok _ (cut.trans hit)

theorem safe (ok : check c k es idle texts raw = true) (hit : List.IsInfix bs raw) :
    CodeC10Slices.Safe c es idle texts bs :=
  CodeC10Slices.safeOfScan (accepted.mp ok _ hit)

theorem excludes {needle : Bytes}
    (hidden : ¬List.IsInfix needle bs ∧ ¬List.IsInfix needle (OutputEscapes.decode bs))
    (seen : Reading bs view) (cut : List.IsInfix part view) : ¬List.IsInfix needle part := by
  intro leaked
  have found := leaked.trans cut
  cases seen with
  | literal => exact hidden.1 found
  | decoded => exact hidden.2 found
  | quoted wire enc => exact hidden.2 (found.trans (OutputEscapes.quoted enc _ wire))

/-- All selected forms, even when not separately named by the caller. -/
theorem covered (ok : check c k es idle texts raw = true) (hit : List.IsInfix bs raw)
    (seen : Reading bs view) (cut : List.IsInfix part view) {word : String}
    (selected : Covered c k word) : ¬List.IsInfix (utf8 word) part := by
  have pass := (PrivateCoverage.scan_iff.mp (accepted.mp ok _ hit)).2
  have hidden := (ClientEcho.passed_iff _ |>.mp pass).2.2.1 word selected
  exact excludes (by simpa using hidden) seen cut

theorem password (ok : check c k es idle texts raw = true) (hit : List.IsInfix bs raw)
    (seen : Reading bs view) (cut : List.IsInfix part view) {user pwd : String}
    (login : k.login = some (user,pwd)) (nonempty : pwd ≠ "") :
    ¬List.IsInfix (utf8 pwd) part :=
  covered ok hit seen cut ⟨nonempty,pwd,.password login,.inl rfl⟩

theorem signer (ok : check c k es idle texts raw = true) (hit : List.IsInfix bs raw)
    (seen : Reading bs view) (cut : List.IsInfix part view)
    {i : Nat} (user : CredentialBinding.Uses es i ∨ i ∈ idle) {word : Bytes}
    (form : SignerSpelling.Spelling (p.secret i) word) : ¬List.IsInfix word part :=
  ((safe ok hit).1 _ user).2 _ _ seen cut word form

theorem denied (hit : List.IsInfix bs raw)
    (refused : scan c k es idle texts [(true,bs)] = false) : check c k es idle texts raw = false :=
  Bool.eq_false_iff.mpr fun ok => Bool.noConfusion (refused.symm.trans (accepted.mp ok _ hit))

theorem surrounding {left right : Bytes} (bad : check c k es idle texts bs = false) :
    check c k es idle texts (left ++ bs ++ right) = false :=
  Bool.eq_false_iff.mpr fun ok => Bool.noConfusion (bad.symm.trans (narrow ok ⟨left,right,rfl⟩))

end SoraSwap.CodeC10Intervals
