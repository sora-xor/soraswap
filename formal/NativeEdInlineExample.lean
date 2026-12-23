/- SPDX-License-Identifier: Apache-2.0 -/
import NativeEdRelease
import NativeEdChecked
import NativeInlineExample

/-!
The four inline spellings use the public RFC fixture key. The same
nonempty transfer passes both signature checks and is released for
the short safe stream. Echoing the seed suppresses release in every case.
The inspection uses the synthetic identity text codecs.
-/
namespace SoraSwap.NativeEdInlineExample

open EdPublic (derive)
open SignedExample (sk pk)
open NativeOwnerDelivery (delivery)
open NativeSeriesExample (fund settings)
open NativePortfolioExample (main idle)
open NativePortfolioProof (events)
open SignedFunding (start root)
open NativePolicyExample (opening)
open NativeFunding (transfer)
open NativePrivateExample (keys)
open NativeInlineExample (log material chosen inspection)
open NativePrivateHistory (Linked)
open NativeEdVerify (output)
open NativeInlineRelease (scanned)
open NativeEdRelease (release Report Checked)
open InlineEnrollment (Provided)
open InlineAdmission (Spelling half)
open AssetAccess (Entry)
open AssetPath (Rule)

def expanded := InlineSpelling.pair (half sk) (half pk)

def Four (P : String → Prop) :=
  P (PrivateRecord.text sk) ∧ P ("ed25519:" ++ PrivateRecord.text sk) ∧
  P expanded ∧ P ("ed25519:" ++ expanded)

theorem four {P : String → Prop} :
    Four P ↔ ∀ s, Spelling derive s sk → P s := by
  simp only [Four,expanded,Spelling,InlineAdmission.joined,← NativeEdExample.pair,
    InlineSpelling.Marked,or_imp,forall_and,forall_eq,and_assoc]

theorem linked (e k v h z) : Linked derive [fund e k v h z] log := by
  refine ⟨?_,rfl⟩
  intro x hit
  obtain rfl := List.mem_singleton.mp hit
  exact ⟨369,369,NativeCredentialReceipt.read_ok
    (PrivateSelection.borrowed.mpr ⟨sk,chosen,NativeEdExample.pair,rfl⟩)⟩

theorem stable : PrivateHistory.Stable log := by
  intro i d a hit
  have eq := List.mem_singleton.mp hit
  cases eq
  exact chosen

theorem signatures : NativeEdVerify.passed log = true := by
  change (EdDelivery.check (EdDelivery.project delivery.sent) && true) = true
  rw [EdDelivery.correct.mpr NativeEdChecked.valid]
  rfl

theorem provided {s : String} (form : Spelling derive s sk) (bytes) :
    Provided derive (inspection s bytes).credentials log := by
  intro x hit
  obtain rfl := List.mem_singleton.mp hit
  refine ⟨⟨some s,none,pk⟩,?_,?_⟩
  · have parsed : InlineSource.validated derive s = some ⟨sk,keys.1⟩ :=
      InlineSource.validated_iff.mpr (InlineAdmission.read_iff.mpr ⟨keys.1,form⟩)
    simp [InlineSource.load,parsed,material]
  · simp [InlineSource.Supplied,inspection]

theorem clean {s : String} (form : Spelling derive s sk) :
    scanned (inspection s (ClientEcho.utf8 "ok")) = true := by
  rw [Spelling,InlineAdmission.joined,← NativeEdExample.pair] at form
  exact NativeInlineExample.clean form

theorem suppressed {s : String} (form : Spelling derive s sk) :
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
    let publish := release table fs d [main,idle] start opening bs log
    events [out] = [transfer] ∧ NativeFundingExample.Values [out] ∧
    Linked derive bs log ∧
    Four fun s =>
      let safe := inspection s (ClientEcho.utf8 "ok")
      Provided derive safe.credentials log ∧
      Report entries table fs d [main,idle] start opening bs z [out] log safe ∧
      publish safe = some [out] ∧ publish (inspection s sk.val) = none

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
  have read := linked e k v h z
  have ok : output table fs d [main,idle] start opening bs log = some [out] := by
    refine NativeEdVerify.output_iff.mpr ⟨signatures,?_⟩
    apply (NativePrivateHistory.output_iff read).mpr
    refine ⟨stable,?_⟩
    have yes := (NativeCredentialExample.exact_key e k v h z).mpr NativeEdExample.pair
    rw [NativeCredentialPrivacy.output,yes,NativeCredentials.run,ite_eq_left rfl]
    exact accepted
  refine ⟨movement,NativeFundingExample.values movement,read,four.mpr ?_⟩
  intro s form
  have inputs := provided form (ClientEcho.utf8 "ok")
  have report := full d [main,idle] start opening bs z [out] log (inspection s (ClientEcho.utf8 "ok"))
    read inputs (fun _ => rfl) NativeFunding.matches_initial NativeFunding.safe exec ok rfl (clean form)
  exact ⟨inputs,report,report.released,NativeEdRelease.denied (suppressed form)⟩

end SoraSwap.NativeEdInlineExample
