/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.InlineSpelling
import SoraSwap.PrivateAdmission
import SoraSwap.CredentialBinding

/-!
Specialize the reviewed native inline parser to Ed25519. The multihash
reader checks the canonical case of both halves. The private-key parser
checks that the seed is nonzero and a supplied public half is exactly the
one derived from that seed. Derivation itself is an explicit parameter.
-/
namespace SoraSwap.InlineAdmission

open InlineKey (normalize token bare)
open InlineSpelling (Word pair Marked Frame)
open PrivateRecord (text Nonzero wire)
open SigningBoundary (Seed)
open SigningKeys (digits)
open SigningKeys.Projection (parse)
open CredentialBinding (Derive)

def half (k : Seed) := digits true k.val
def joined (derive : Derive) (k : Seed) := pair (half k) (half (derive k))

/-- Represent the two halves with a common 32-byte decoder. The extra
    multihash tag on the second token is internal to this projection. -/
def read (derive : Derive) (s : String) : Option Seed := do
  let (secret,pub) ← InlineKey.split (bare s)
  let k ← PrivateAdmission.normalized PrivateAdmission.bare secret
  if pub.all (fun q => q == text (derive k)) then some k else none

def Spelling (derive : Derive) (s : String) (k : Seed) :=
  Marked s (text k) ∨ Marked s (joined derive k)

variable {s t : String} {k : Seed} {derive : Derive} {xs : List Char}

theorem canonical (k : Seed) : token (half k) = text k :=
  rfl

theorem word (k : Seed) : Word (half k) :=
  InlineSpelling.word_iff.mp (by rw [canonical,PrivateRecord.text,SigningKeys.parse_encode]; rfl)

theorem half_iff : token xs = text k ↔ xs = half k := by
  rw [← canonical]
  constructor
  · intro same
    have eq := congrArg String.toList same
    simp only [token,String.toList_ofList] at eq
    exact List.append_cancel_left eq
  · rintro rfl; rfl

theorem frame_iff :
    (∃ pub, Frame s (text k) pub ∧ pub.all (fun q => q == text (derive k)) = true) ↔
      Spelling derive s k := by
  constructor
  · rintro ⟨pub,⟨a,_,eq,forms⟩,matchPub⟩
    have secret := half_iff.mp eq.symm
    rcases forms with ⟨_,single⟩ | ⟨b,_,rfl,marked⟩
    · exact .inl single
    · have publicPart : token b = text (derive k) := beq_iff_eq.mp matchPub
      rw [secret,half_iff.mp publicPart] at marked
      exact .inr marked
  · rintro (one | both)
    · exact ⟨none,⟨_,word k,(canonical k).symm,.inl ⟨rfl,one⟩⟩,rfl⟩
    · exact ⟨some (text (derive k)),⟨_,word k,(canonical k).symm,
        .inr ⟨_,word (derive k),rfl,both⟩⟩,by simp⟩

theorem decoded :
    read derive s = some k ↔ Nonzero k ∧
      ∃ pub, InlineKey.split (bare s) = some (text k,pub) ∧
        pub.all (fun q => q == text (derive k)) = true := by
  simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    PrivateAdmission.normalized_iff PrivateAdmission.canonical]
  constructor
  · rintro ⟨t,u,found,j,⟨nz,rfl⟩,ok⟩
    split at ok
    · cases ok
      exact ⟨nz,u,found,by assumption⟩
    · contradiction
  · rintro ⟨nz,u,found,ok⟩
    exact ⟨_,_,found,k,⟨nz,rfl⟩,by rw [ite_eq_left ok]⟩

theorem read_iff :
    read derive s = some k ↔ Nonzero k ∧ Spelling derive s k := by
  simp only [decoded,InlineSpelling.split_iff,frame_iff]

theorem redacted (accepted : read derive s = some k) :
    normalize s = some (text k) ∧ parse .secret (text k) = some k := by
  obtain ⟨_,_,hit,_⟩ := decoded.mp accepted
  exact ⟨by rw [normalize,hit]; rfl,SigningKeys.parse_encode .secret true k⟩

theorem private_file (derive : Derive) :
    PrivateAdmission.Canonical (read derive) := by
  intro k
  exact ⟨fun ok => (read_iff.mp ok).1,fun nz => read_iff.mpr ⟨nz,.inl (.inl rfl)⟩⟩

theorem file_iff {raw : SigningFiles.Bytes} :
    PrivateAdmission.inspect (read derive) raw = .ok k ↔ Nonzero k ∧ ∃ lf, raw = wire k lf :=
  PrivateAdmission.inspect_iff (private_file derive)

theorem pair_iff {j : Seed} (m : Marked s (pair (half k) (half j))) :
    read derive s = some k ↔ Nonzero k ∧ j = derive k := by
  have found := InlineSpelling.joined (word k) (word j) m
  rw [canonical,canonical] at found
  have eq : text j = text (derive k) ↔ j = derive k :=
    ⟨SigningKeys.encode_injective,congrArg text⟩
  simp [decoded,found,eq]

theorem wrong_half {j : Seed} (m : Marked s (pair (half k) (half j))) (bad : j ≠ derive k) :
    normalize s = some (text k) ∧ read derive s = none := by
  have found := InlineSpelling.joined (word k) (word j) m
  rw [canonical,canonical] at found
  refine ⟨by rw [normalize,found]; rfl,?_⟩
  cases ok : read derive s with
  | none => rfl
  | some other =>
    have same : text other = text k := (redacted ok).1.symm.trans (by rw [normalize,found]; rfl)
      |> Option.some.inj
    have equal : other = k := SigningKeys.encode_injective same
    subst other
    exact (bad ((pair_iff m).mp ok).2).elim

end SoraSwap.InlineAdmission
