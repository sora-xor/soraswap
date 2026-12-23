/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.InlineSource
import SoraSwap.SignedExample

/-!
Synthetic fixtures for native credential selection and CLI redaction.
The constant derivation is a test double and proves no cryptographic relation.
-/
namespace SoraSwap.InlineExamples

open SignedExample (sk pk)
open SigningBoundary (Seed)
open PrivateRecord (text wire Nonzero)
open InlineSource (Input Admitted Supplied borrow load)
open InlineAdmission (half joined Spelling)
open ClientEcho (Credentials)
open ClientEcho.Projection (passed)
open ResponseTokens (Codecs)
open PrivateCoverage (includes)
open SignerCommitment.Projection (ed)

def derive : CredentialBinding.Derive := fun _ => pk

def direct (s : String) : Input := ⟨some s,none,pk⟩
def account (s : String) : Credentials := ⟨some s,none,[]⟩
def pair := "ed25519:" ++ joined derive sk

def Accepted (x : Input) (creds : Credentials) : Prop :=
  (∃ a, load derive x = some a ∧ PrivateSelection.Chosen a sk) ∧
  borrow derive x = some (ed pk) ∧ Supplied creds x ∧
  ∀ c, includes c creds sk = true

private theorem nonzero : Nonzero sk := by
  exact ⟨0x9d,by decide +kernel,by decide⟩

private theorem accepted {x : Input} {creds : Credentials}
    (ok : Admitted derive x sk) (right : x.publicKey = pk) (sent : Supplied creds x) :
    Accepted x creds := by
  exact ⟨InlineSource.loaded.mpr ok,
    InlineSource.borrow_iff.mpr ⟨sk,ok,right,congrArg ed right.symm⟩,
    sent,fun _ => InlineSource.supplied ok sent⟩

private theorem inline_ok {s : String} (form : Spelling derive s sk) :
    Accepted (direct s) (account s) := by
  apply accepted ⟨nonzero,.inl ⟨rfl,s,rfl,form⟩⟩ rfl
  simp [Supplied,direct,account]

theorem inline_forms :
    Accepted (direct (text sk)) (account (text sk)) ∧
    Accepted (direct ("ed25519:" ++ text sk)) (account ("ed25519:" ++ text sk)) ∧
    Accepted (direct (joined derive sk)) (account (joined derive sk)) ∧
    Accepted (direct pair) (account pair) := by
  exact ⟨inline_ok (.inl (.inl rfl)),inline_ok (.inl (.inr rfl)),
    inline_ok (.inr (.inl rfl)),inline_ok (.inr (.inr rfl))⟩

theorem file_forms (lf : Bool) :
    Accepted ⟨none,some (some (wire sk lf)),pk⟩ ⟨none,none,[text sk]⟩ := by
  apply accepted ⟨nonzero,.inr ⟨rfl,lf,rfl⟩⟩ rfl
  refine ⟨by simp,?_⟩
  intro raw hit
  have eq : wire sk lf = raw := Option.some.inj (Option.some.inj hit)
  subst raw
  refine ⟨[wire sk lf],?_,by simp⟩
  simp [List.mapM_cons,PrivateToken.native (PrivateAdmission.admitted nonzero lf)]

theorem unreadable_conflict :
    load derive ⟨some pair,some none,pk⟩ = none ∧
    borrow derive ⟨some pair,some none,pk⟩ = none := by
  exact ⟨InlineSource.no_fallback (s := pair) (reply := none) rfl rfl,rfl⟩

def Refused (s : String) (k : Seed) : Prop :=
  load derive (direct s) = none ∧ borrow derive (direct s) = none ∧
  ∀ c, includes c (account s) k = true

private theorem refused {s : String} {k : Seed} (norm : InlineKey.normalize s = some (text k))
    (bad : InlineAdmission.read derive s = none) : Refused s k := by
  have fail : load derive (direct s) = none := by
    simp only [InlineSource.load,direct,Option.map_eq_none_iff]
    cases h : InlineSource.validated derive s with
    | none => rfl
    | some i => rw [InlineSource.validated_iff, bad] at h; contradiction
  refine ⟨fail,by simp [borrow,fail],fun c => ?_⟩
  have nonempty : s ≠ "" := by
    intro eq
    subst s
    contradiction
  exact PrivateCoverage.includes_iff.mpr
    ⟨_,.normalized (by simp [ClientEcho.Projection.original,account,nonempty]) norm,
      SigningKeys.parse_encode .secret true k⟩

def mismatch := "ed25519:" ++ InlineSpelling.pair (half sk) (half sk)

theorem wrong_half : Refused mismatch sk := by
  have bad : sk ≠ derive sk := by decide
  have result := InlineAdmission.wrong_half (s := mismatch) (k := sk) (.inr rfl) bad
  exact refused result.1 result.2

def zero : Seed := ⟨List.replicate 32 0,by simp⟩

theorem zero_refused : Refused (text zero) zero := by
  have norm := InlineKey.direct (SigningKeys.parse_encode .secret true zero)
  apply refused norm
  cases h : InlineAdmission.read derive (text zero) with
  | none => rfl
  | some k =>
    have eq : k = zero := SigningKeys.encode_injective
      (Option.some.inj ((InlineAdmission.redacted h).1.symm.trans norm))
    subst k
    have nz := (InlineAdmission.read_iff.mp h).1
    simp [Nonzero,zero] at nz

theorem suppressed (c : Codecs) :
    passed c (account pair) [(true,sk.val)] = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have safe := InlinePrivacy.inspected (inline_forms.2.2.2.2.2.2 c) ok
  exact safe.1.1.1 ⟨[],[],by simp⟩

private theorem long {s t : String} (norm : InlineKey.normalize s = some t) :
    2 < (PrivateRecord.utf8 s).length ∧ 2 < (PrivateRecord.utf8 t).length := by
  obtain ⟨_,xs,_,rfl,forms⟩ := InlineSpelling.normalize_iff.mp norm
  have single : 2 < (PrivateRecord.utf8 (InlineKey.token xs)).length := by
    rw [InlineKey.token,String.ofList_append,String.ofList_toList,PrivateRecord.utf8_append,
      List.length_append]
    exact Nat.lt_of_lt_of_le (show 2 < (PrivateRecord.utf8 "802620").length by decide)
      (Nat.le_add_right _ _)
  refine ⟨?_,single⟩
  rcases forms with ⟨_,rfl | rfl⟩ | ⟨ys,_,_,rfl | rfl⟩
  · exact single
  · rw [PrivateRecord.utf8_append,List.length_append]
    omega
  · rw [InlineSpelling.pair,String.ofList_append,String.ofList_append,String.ofList_toList,
      PrivateRecord.utf8_append,PrivateRecord.utf8_append,List.length_append,List.length_append]
    have size : (PrivateRecord.utf8 "802640").length = 6 := by decide
    omega
  · rw [PrivateRecord.utf8_append,List.length_append]
    have size : (PrivateRecord.utf8 "ed25519:").length = 8 := by decide
    omega

private theorem token_size {s : String} {c : Codecs}
    {t : String} (shape : Spelling derive t sk)
    (selected : ClientEcho.Seed c (account t) s) : 2 < (PrivateRecord.utf8 s).length := by
  cases selected with
  | key hit _ =>
    have eq : t = s := Option.some.inj hit
    subst s
    exact (long (InlineAdmission.redacted
      (InlineAdmission.read_iff.mpr ⟨nonzero,shape⟩)).1).1
  | signer _ norm => exact (long norm).1
  | normalized _ norm => exact (long norm).2
  | file hit | password hit | joined hit | encoded hit | header hit =>
    simp [account] at hit

private theorem short (key : Seed) : SeedEcho.Safe key [111,107] := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have le := h.length_le
    simp [key.property] at le
  · have le := h.length_le
    rw [(SeedEcho.padding key).2] at le
    contradiction
  · have le := h.length_le
    rw [SeedEcho.Projection.base64,List.length_map,String.length_toList,
      (SignatureEncoding.shape _).1,SigningBoundary.der_length] at le
    contradiction
  · have le := h.length_le
    rw [← SeedEcho.normalize (PrivateRecord.spelling key.val).2] at le
    rw [List.length_map] at le
    change (PrivateRecord.payload key).length ≤ 2 at le
    rw [PrivateRecord.payload_size] at le
    contradiction

/-- Identity encoders isolate credential selection and scanning in this fixture. -/
theorem clean {input : String} (shape : Spelling derive input sk) :
    passed ⟨id,id,id⟩ (account input) [(true,ClientEcho.utf8 "ok")] = true := by
  apply (ClientEcho.passed_iff _).mpr
  refine ⟨by simp,by decide,?_,?_⟩
  · rintro s ⟨_,t,selected,form⟩
    have eq : s = t := by simpa using form
    subst s
    have miss : ¬ List.IsInfix (PrivateRecord.utf8 t) [111,107] :=
      fun h => Nat.not_lt_of_le h.length_le (token_size shape selected)
    exact ⟨miss,miss⟩
  · exact fun _ _ key _ => ⟨short key,short key⟩

end SoraSwap.InlineExamples
