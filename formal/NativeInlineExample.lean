/- SPDX-License-Identifier: Apache-2.0 -/
import NativeInlineRelease
import NativePrivateExample
import SoraSwap.InlineExamples

/-!
Compare the same funding operation under four inline spellings and two
file encodings. Use the synthetic derivation and identity text codecs
from the payment fixtures. The secret never leaves the model.
-/
namespace SoraSwap.NativeInlineExample

open SignedExample (sk pk)
open NativeCredentialExample (fixture)
open NativeOwnerDelivery (delivery)
open NativeSeriesExample (fund settings)
open NativePortfolioExample (main idle)
open NativePortfolioProof (events)
open SignedFunding (start root)
open NativePolicyExample (opening)
open NativeFunding (transfer)
open NativePrivateExample (keys)
open PrivateSelection (Material Chosen)
open PrivateHistory (Observation passed)
open PermitFunding (people)
open NativePrivateHistory (Linked output)
open NativePrivateRelease (Inspection release)
open NativeInlineRelease (Report Checked scanned)
open InlineEnrollment (Provided)
open InlineAdmission (Spelling)
open AssetAccess (Entry)
open AssetPath (Rule)

def material : Material := ⟨some ⟨sk,keys.1⟩,none,pk⟩
def log : List (Observation people) := [.browser 0 delivery material]

def inspection (s : String) (bytes : SigningFiles.Bytes) : Inspection :=
  ⟨⟨id,id,id⟩,⟨some s,none,[]⟩,[],[],[(true,bytes)]⟩

def pair := "ed25519:" ++ InlineAdmission.joined fixture sk

theorem chosen : Chosen material sk :=
  .inl ⟨_,rfl,rfl,rfl⟩

theorem linked (e k v h z) : Linked fixture [fund e k v h z] log := by
  refine ⟨?_,rfl⟩
  intro x hit
  obtain rfl := List.mem_singleton.mp hit
  exact ⟨369,369,NativeCredentialReceipt.read_ok
    (PrivateSelection.borrowed.mpr ⟨sk,chosen,rfl,rfl⟩)⟩

theorem matching : passed fixture log = true := by
  have good : PrivateHistory.Stable log := by
    intro i d a hit
    have eq := List.mem_singleton.mp hit
    cases eq
    exact chosen
  rw [PrivateHistory.split_check,PrivateHistory.stable_iff.mpr good,Bool.true_and]
  change CredentialReceipt.check [.browser pk pk] = true
  decide +kernel

theorem provided {s : String} (form : Spelling fixture s sk) (bytes) :
    Provided fixture (inspection s bytes).credentials log := by
  intro x hit
  obtain rfl := List.mem_singleton.mp hit
  refine ⟨⟨some s,none,pk⟩,?_,?_⟩
  · have parsed : InlineSource.validated fixture s = some ⟨sk,keys.1⟩ :=
      InlineSource.validated_iff.mpr (InlineAdmission.read_iff.mpr ⟨keys.1,form⟩)
    simp [InlineSource.load,parsed,material]
  · simp [InlineSource.Supplied,inspection]

theorem clean {s : String} (form : Spelling fixture s sk) :
    scanned (inspection s (ClientEcho.utf8 "ok")) = true :=
  InlineExamples.clean form

theorem suppressed {s : String} (form : Spelling fixture s sk) :
    scanned (inspection s sk.val) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have safe := InlinePrivacy.inspected (InlinePrivacy.configured
    (creds := (inspection s sk.val).credentials) rfl
    (InlineAdmission.read_iff.mpr ⟨keys.1,form⟩)) ok
  exact safe.1.1.1 ⟨[],[],by simp [inspection]⟩

def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out, ∀ k v h, ∃ z, ∀ v' h' pad,
    let d := settings v' h' pad
    let bs := [fund e k v h z]
    let publish := release table fs fixture d [main,idle] start opening bs
    events [out] = [transfer] ∧
    (∀ lf, publish (NativePrivateExample.log sk lf) (NativePrivateExample.inspection true) = some [out]) ∧
    (∀ s, Spelling fixture s sk →
      Report entries table fs fixture d [main,idle] start opening bs z [out] log (inspection s (ClientEcho.utf8 "ok")) ∧
      publish log (inspection s sk.val) = none) ∧
    publish log (inspection pair (ClientEcho.utf8 "ok")) = some [out]

theorem verified {entries table fs} (prior : NativePortfolioExample.Example entries table fs)
    (full : Checked entries table fs) : Example entries table fs := by
  obtain ⟨e,mem,identity,out,each⟩ := prior
  refine ⟨e,mem,identity,out,?_⟩
  intro k v h
  obtain ⟨z,test⟩ := each k v h
  refine ⟨z,?_⟩
  intro v' h' pad
  let d := settings v' h' pad
  let bs := [fund e k v h z]
  obtain ⟨exec,movement,_,_,_,accepted,_⟩ := test v' h' pad
  have yes : output table fs fixture d [main,idle] start opening bs log = some [out] := by
    rw [output,matching,NativeCredentials.run,ite_eq_left rfl]
    exact accepted
  have report (s) (form : Spelling fixture s sk) :=
    full fixture d [main,idle] start opening bs z [out] log (inspection s (ClientEcho.utf8 "ok"))
      (linked e k v h z) (provided form _) (fun _ => rfl) NativeFunding.matches_initial
      NativeFunding.safe exec yes rfl (clean form)
  refine ⟨movement,?_,?_,(report pair (.inr (.inr rfl))).released⟩
  · intro lf
    refine (NativePrivateRelease.permitted (xs := NativePrivateExample.log sk lf)
      (a := NativePrivateExample.inspection true) (NativePrivateExample.covered lf true).2).trans ?_
    rw [output,NativePrivateExample.matching,NativeCredentials.run,ite_eq_left rfl]
    exact accepted
  · intro s form
    refine ⟨report s form,NativePrivateRelease.denied (xs := log) (a := inspection s sk.val) ?_⟩
    rw [PrivateCoverage.scan,show ClientEcho.Projection.passed _ _ _ = false from suppressed form,
      Bool.and_false]

end SoraSwap.NativeInlineExample
