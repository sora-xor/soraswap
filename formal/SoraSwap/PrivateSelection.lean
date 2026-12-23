/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrivateAdmission
import SoraSwap.CredentialReceipt

/-!
A private comparison on the selected inputs. The inline branch starts
after native Ed25519 parsing. The file branch starts with an optional
bounded read result and preserves failure separately from absence.
The browser uses the actual frozen string supplied for signing.
-/
namespace SoraSwap.PrivateSelection

open SigningBoundary (Seed)
open SigningFiles (Bytes)
open SigningKeys.Projection (parse)
open PrivateRecord (wire Nonzero)
open CredentialReads (Config Source select borrow Reads)
open CredentialBinding (Derive)
open BrowserSubmission (Delivery)
open SignedCalls (Context)

abbrev Inline := {k : Seed // Nonzero k}

structure Material where
  direct : Option Inline
  file : Option (Option Bytes)
  publicKey : Seed

def config (a : Material) : Config :=
  ⟨a.direct.map Subtype.val,a.file.map fun reply => reply.bind PrivateAdmission.read,a.publicKey⟩

def Chosen (a : Material) (k : Seed) : Prop :=
  (∃ key, a.direct = some key ∧ a.file = none ∧ key.val = k) ∨
  (a.direct = none ∧ Nonzero k ∧ ∃ lf, a.file = some (some (wire k lf)))

/-- The file comparison generates the only two admissible byte strings.
    No other spelling and no failed read can be treated as a match. -/
def compareSeed (a : Material) (k : Seed) : Bool :=
  match a.direct, a.file with
  | some key, none => key.val == k
  | none, some (some raw) =>
    !(k.val.all (· == 0)) && (raw == wire k false || raw == wire k true)
  | _, _ => false

def agrees (a : Material) (secret : String) : Bool :=
  (parse .secret secret).any (compareSeed a)

variable {a : Material} {k : Seed} {c : Context} {d : Delivery c}
  {derive : Derive} {chain other : UInt16}

theorem source_iff : Source (config a) k ↔ Chosen a k := by
  cases a with
  | mk direct file pk =>
    cases direct <;> cases file with
    | none => simp [Source,config,Chosen]
    | some res =>
      cases res <;> simp [Source,config,Chosen,PrivateAdmission.read_iff]

theorem compare_iff : compareSeed a k = true ↔ Chosen a k := by
  cases a with
  | mk direct file pk =>
    cases direct <;> cases file with
    | none =>
      simp [compareSeed,Chosen] <;> exact ⟨Subtype.ext,congrArg Subtype.val⟩
    | some res =>
      cases res <;> simp [compareSeed,Chosen,Nonzero,List.all_eq_false]

theorem agrees_iff {secret : String} :
    agrees a secret = true ↔ ∃ key, parse .secret secret = some key ∧ Source (config a) key := by
  simp only [agrees,Option.any_eq_true,compare_iff,source_iff]

theorem frozen : agrees a d.input.secret = true ↔ Source (config a) c.sk := by
  simp [agrees_iff,d.input.secretKey]

theorem positive (chosen : Chosen a k) : Nonzero k := by
  rcases chosen with ⟨key,_,_,rfl⟩ | ⟨_,ok,_⟩
  · exact key.property
  · exact ok

theorem file_read {raw : Bytes} (chosen : Chosen a k) (file : a.file = some (some raw)) :
    PrivateAdmission.read raw = some k := by
  rcases chosen with ⟨_,_,empty,_⟩ | ⟨_,ok,lf,matchFile⟩
  · rw [file] at empty; contradiction
  · exact PrivateAdmission.read_iff.mpr
      ⟨ok,lf,Option.some.inj (Option.some.inj (file.symm.trans matchFile))⟩

theorem borrowed {key : SignerCommitment.Projection.Key} :
    borrow derive (config a) = some key ↔
    ∃ seed, Chosen a seed ∧ a.publicKey = derive seed ∧
      key = SignerCommitment.Projection.ed a.publicKey := by
  rw [CredentialReads.borrow_iff]
  simp only [source_iff]
  rfl

theorem disagreement (native : Reads derive d chain other (config a)) :
    agrees a d.input.secret = false ↔
    ∃ seed, Chosen a seed ∧ a.publicKey = derive seed ∧ seed ≠ c.sk := by
  rw [Bool.eq_false_iff,ne_eq,frozen]
  constructor
  · intro bad
    obtain ⟨_,⟨seed,source,pair⟩,_⟩ := CredentialReads.delivered native
    exact ⟨seed,source_iff.mp source,pair,fun eq => bad (eq ▸ source)⟩
  · rintro ⟨seed,chosen,_,diff⟩ same
    exact diff (CredentialReads.unique (source_iff.mpr chosen) same)

theorem configured (native : Reads derive d chain other (config a)) :
    (agrees a d.input.secret && c.pk == a.publicKey) = true ↔
      Chosen a c.sk ∧ CredentialBinding.matchesPair derive d.sent.call.secret d.sent.call.pub = true := by
  rw [Bool.and_eq_true,beq_iff_eq,frozen,source_iff]
  constructor
  · exact fun h => ⟨h.1,(CredentialReads.stable_iff native (source_iff.mpr h.1)).mpr h.2⟩
  · exact fun h => ⟨h.1,(CredentialReads.stable_iff native (source_iff.mpr h.1)).mp h.2⟩

end SoraSwap.PrivateSelection
