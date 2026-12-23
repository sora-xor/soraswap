/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.InlinePrivacy
import SoraSwap.PrivateHistory

/-!
Keep configured-but-invalid inline input distinct from absence. A second
source is never a fallback. Compare the actual configuration string or
file bytes with the inputs selected for the short-lived output scan.
-/
namespace SoraSwap.InlineSource

open InlineAdmission (read Spelling)
open PrivateSelection (Inline Material Chosen config)
open PrivateRecord (Nonzero wire)
open PrivateCoverage (includes)
open SigningBoundary (Seed)
open SigningFiles (Bytes)
open CredentialBinding (Derive)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open SignerCommitment.Projection (Key ed)

structure Input where
  direct : Option String
  file : Option (Option Bytes)
  publicKey : Seed

def validated (derive : Derive) (s : String) : Option Inline :=
  match h : read derive s with
  | some k => some ⟨k,(InlineAdmission.read_iff.mp h).1⟩
  | none => none

def load (derive : Derive) (x : Input) : Option Material :=
  match x.direct, x.file with
  | some s, none => (validated derive s).map fun k => ⟨some k,none,x.publicKey⟩
  | none, some (some raw) =>
    if (PrivateAdmission.read raw).isSome then some ⟨none,x.file,x.publicKey⟩ else none
  | _, _ => none

def Admitted (derive : Derive) (x : Input) (k : Seed) : Prop :=
  Nonzero k ∧
    ((x.file = none ∧ ∃ s, x.direct = some s ∧ Spelling derive s k) ∨
     (x.direct = none ∧ ∃ lf, x.file = some (some (wire k lf))))

def borrow (derive : Derive) (x : Input) :=
  (load derive x).bind fun a => CredentialReads.borrow derive (config a)

/-- Input correspondence, checked on the selected strings or supplied
    file bytes. This is independent of the public-key derivation. -/
def Supplied (creds : Credentials) (x : Input) : Prop :=
  (∀ s, x.direct = some s → creds.privateKey = some s ∨ s ∈ creds.files) ∧
  (∀ raw, x.file = some (some raw) → ∃ inputs : List Bytes, inputs.mapM PrivateToken.token = some creds.files ∧
    raw ∈ inputs)

variable {k : Seed} {x : Input} {a : Material} {s : String}
  {c : Codecs} {creds : Credentials} {derive : Derive} {key : Key}

theorem validated_iff {i : Inline} :
    validated derive s = some i ↔ read derive s = some i.val := by
  unfold validated
  split <;> simp_all [Subtype.ext_iff]

theorem loaded :
    (∃ a, load derive x = some a ∧ Chosen a k) ↔ Admitted derive x k := by
  cases x with
  | mk direct file pub =>
    cases direct with
    | none =>
      cases file with
      | none => simp [load,Admitted]
      | some reply =>
        cases reply with
        | none => simp [load,Admitted]
        | some raw =>
          simp only [load,Admitted,Chosen]
          cases good : PrivateAdmission.read raw with
          | none =>
            simp
            intro nz
            have absent : ∀ b, raw ≠ wire k b := by
              intro b eq
              rw [eq,PrivateAdmission.admitted nz b] at good
              contradiction
            exact ⟨absent _,absent _⟩
          | some found => simp
    | some value =>
      cases file with
      | some reply => cases reply <;> simp [load,Admitted]
      | none =>
        simp only [load,Admitted,Option.map_eq_some_iff,Option.some.injEq,
          exists_eq_left',true_and,reduceCtorEq,false_and,or_false]
        constructor
        · rintro ⟨_,⟨i,ok,rfl⟩,chosen⟩
          have eq : i.val = k := by simpa [Chosen] using chosen
          rw [← eq]
          exact InlineAdmission.read_iff.mp (validated_iff.mp ok)
        · rintro ⟨nz,valid⟩
          let i : Inline := ⟨k,nz⟩
          have ok : validated derive value = some i :=
            validated_iff.mpr (InlineAdmission.read_iff.mpr ⟨nz,valid⟩)
          exact ⟨_,⟨i,ok,rfl⟩,.inl ⟨i,rfl,rfl,rfl⟩⟩

theorem same_public (done : load derive x = some a) : a.publicKey = x.publicKey := by
  unfold load at done
  split at done
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp done
    rfl
  · split at done
    · cases done; rfl
    · contradiction
  · contradiction

theorem borrow_iff :
    borrow derive x = some key ↔
    ∃ k, Admitted derive x k ∧ x.publicKey = derive k ∧ key = ed x.publicKey := by
  rw [borrow,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨a,done,checked⟩
    obtain ⟨seed,chosen,pair,eq⟩ := PrivateSelection.borrowed.mp checked
    rw [same_public done] at pair eq
    exact ⟨seed,loaded.mp ⟨_,done,chosen⟩,pair,eq⟩
  · rintro ⟨seed,ok,pair,eq⟩
    obtain ⟨a,done,chosen⟩ := loaded.mpr ok
    exact ⟨a,done,PrivateSelection.borrowed.mpr ⟨seed,chosen,by rw [same_public done,pair],
      by rw [same_public done,eq]⟩⟩

theorem supplied (ok : Admitted derive x k) (sent : Supplied creds x) :
    includes c creds k = true := by
  rcases ok with ⟨nz,⟨_,s,direct,shape⟩ | ⟨_,lf,file⟩⟩
  · have native := InlineAdmission.read_iff.mpr ⟨nz,shape⟩
    exact (sent.1 s direct).elim (fun source => InlinePrivacy.configured source native)
      (fun source => InlinePrivacy.file source native)
  · obtain ⟨_,tokens,hit⟩ := sent.2 _ file
    exact PrivateCoverage.supplied tokens hit (PrivateAdmission.admitted nz lf)

theorem no_fallback (inlineSetting : x.direct = some s) {reply : Option Bytes}
    (fileSetting : x.file = some reply) : load derive x = none := by
  cases reply <;> simp [load,inlineSetting,fileSetting]

end SoraSwap.InlineSource
