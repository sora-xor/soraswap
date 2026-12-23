/- SPDX-License-Identifier: Apache-2.0 -/
import NativeRequestExample
import SoraSwap.WriterArtifactExamples

/-!
Adapt the synthetic reserve payment to a locally compared image. The
estimate and exchange use its actual marked digest. The signed request,
credential material, and packet for the transfer stay unchanged.
-/
namespace SoraSwap.NativeImageDelivery
open BrowserSubmission (Preparation Input Delivery)
open NativeOwnerDelivery (wire)
open NativeOwnerPayment (history)
open NativeSeriesExample (settings fund)
open NativePortfolioExample (main idle)
open NativePortfolioProof (events)
open NativePolicyExample (opening)
open NativeFunding (transfer)
open NativePrivateExample (source keys chosen inspection)
open NativeSeries (Block Runs)
open SignedFunding (start root)
open SignedExample (sk blake)
open PermitFunding (people)
open EdPublic (derive)
open AssetAccess (Entry)
open AssetPath (Rule)

set_option maxRecDepth 8192

def prep : Preparation :=
  let base := NativeOwnerDelivery.prep
  { base with
    stable := {base.stable with code := WriterArtifactExamples.code}
    replies := base.replies.map fun r => {r with code := WriterArtifactExamples.code} }

def exchange : Protocol.Exchange (DetachedSigning.Projection.digest blake) :=
  { NativeOwnerDelivery.exchange with
    draft := prep.draft
    code := WriterArtifactExamples.code.codeHash
    artifact := WriterArtifactExamples.code.codeHash
    reached := NativeOwnerDelivery.reached
    native := by
      intro h
      exact NativeOwnerDelivery.exchange.native h }

def input : Input BrowserExample.context :=
  { NativeOwnerDelivery.input with
    prep := prep
    native := fun _ _ => ⟨exchange,rfl⟩ }

theorem success : input.send = some (exchange,wire) := by
  have submitted := (Input.send_iff ..).mp NativeOwnerDelivery.success
  refine (Input.send_iff ..).mpr ⟨?_,submitted.2⟩
  have destination : input.attempt.destination = some BrowserExample.endpoint := by
    refine MutationConsent.key_iff.mpr ⟨?_,exchange.reached⟩
    exact (MutationConsent.key_iff.mp NativeOwnerDelivery.destination).1
  unfold BrowserSignatures.record
  split
  · rename_i miss
    rw [destination] at miss
    cases miss
  rfl

def delivery : Delivery BrowserExample.context :=
  BodyCodec.delivery BrowserExample.concrete success
    ⟨BrowserExample.fragments.payload,BrowserExample.fragments.fee⟩

theorem same : delivery.sent.req = NativeIntent.Reserve.request :=
  rfl
theorem literal : delivery.exchange.artifact =
    CallArtifact.literal WriterArtifactExamples.image :=
  WriterArtifactExamples.hash.symm
theorem code : delivery.prep.stable.code = WriterArtifactExamples.code :=
  rfl

def block (e : Entry) (k : CoverExecution.Controls 2)
    (v : AssetIntent.Ticket → SwapIntent.Venue 2)
    (h : AssetIntent.Ticket → N3xIntent.Snapshot 2) (z : NativeProgram.Store) : Block people 2 :=
  { fund e k v h z with steps := history e delivery }

def log (lf : Bool) : List (PrivateHistory.Observation people) :=
  [.browser 0 delivery (source sk lf)]

theorem linked (lf : Bool) (e k v h z) :
    NativePrivateHistory.Linked derive [block e k v h z] (log lf) := by
  refine ⟨?_,rfl⟩
  intro x hit
  obtain rfl := List.mem_singleton.mp hit
  have old := NativeCredentialReceipt.read_ok (derive := derive)
    (PrivateSelection.borrowed.mpr ⟨sk,chosen keys.1 lf,NativeEdExample.pair,rfl⟩)
  exact ⟨369,369,old.loader,old.verifier⟩

theorem provided (lf : Bool) :
    InlineEnrollment.Provided derive (inspection true).credentials (log lf) := by
  intro x hit
  obtain rfl := List.mem_singleton.mp hit
  exact NativeEdFileExample.provided lf
    (.browser 0 NativeOwnerDelivery.delivery (source sk lf)) (List.mem_singleton_self _)

private theorem replace_history {b : Block people 2} {d : NativeSeries.Settings 2}
    {z : NativeProgram.Store} (prior : Runs d start opening [b] z)
    (xs : List (MultiSigner.Step people 2))
    (sameOps : MultiSigner.invocations xs = MultiSigner.invocations b.steps) :
    Runs d start opening [{b with steps := xs}] z := by
  cases prior with
  | cons first tail =>
    refine .cons ⟨first.initial,?_,first.execution⟩ ?_
    · dsimp only
      rw [sameOps]
      exact first.budget
    · dsimp only [MultiSigner.ledger]
      rw [sameOps]
      exact tail

variable {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}

def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out, ∀ k v h, ∃ z, ∀ v' h' pad,
    let d := settings v' h' pad
    let bs := [block e k v h z]
    Runs d start opening bs z ∧ events [out] = [transfer] ∧
    ∀ lf, NativeRequest.Report entries table fs d [main,idle] start opening bs z [out]
      (log lf) (inspection true)

theorem verified (prior : NativePortfolioExample.Example entries table fs)
    (full : NativeRequest.Checked entries table fs) : Example entries table fs := by
  obtain ⟨e,mem,name,out,each⟩ := prior
  refine ⟨e,mem,name,out,?_⟩
  intro k v h
  obtain ⟨z,test⟩ := each k v h
  refine ⟨z,?_⟩
  intro v' h' pad
  let d := settings v' h' pad
  let bs := [block e k v h z]
  obtain ⟨exec,movement,_,_,_,accepted,_⟩ := test v' h' pad
  have run : Runs d start opening bs z := replace_history exec (history e delivery) rfl
  refine ⟨run,movement,?_⟩
  intro lf
  have seen := linked lf e k v h z
  refine full d [main,idle] start opening bs z [out] (log lf) (inspection true)
    seen (provided lf) (fun _ => rfl) NativeFunding.matches_initial NativeFunding.safe run ?_
  apply (NativeRequest.exact_release (provided lf)).mpr
  refine ⟨NativeRequestExample.hashes lf,?_,rfl,(NativePrivateExample.covered lf true).1⟩
  apply NativeEdVerify.output_iff.mpr
  refine ⟨NativeEdChecked.signatures lf,?_⟩
  apply (NativePrivateHistory.output_iff seen).mpr
  constructor
  · intro i msg material hit
    have eq := List.mem_singleton.mp hit
    cases eq
    exact chosen keys.1 lf
  have yes : NativeCredentials.clean derive bs = true :=
    (NativeCredentialExample.exact_key e k v h z).mpr NativeEdExample.pair
  rw [NativeCredentialPrivacy.output,yes,NativeCredentials.run,ite_eq_left rfl]
  exact accepted

end SoraSwap.NativeImageDelivery
