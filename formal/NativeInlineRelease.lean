/- SPDX-License-Identifier: Apache-2.0 -/
import NativePrivateRelease
import SoraSwap.InlineEnrollment

/-!
Discharge the signing-seed coverage test from source correspondence.
For an accepted history the ordinary output filter and the optional
checks on additional secrets suffice. The raw input and the complete
history must be authentic. They are never part of the public report.
-/
namespace SoraSwap.NativeInlineRelease

open PrivateHistory (Observation event passed Stable)
open InlineSource (Admitted Supplied load borrow)
open InlineEnrollment (Provided)
open InlinePrivacy (Shielded)
open NativePrivateHistory (Linked output)
open NativePrivateRelease (Inspection release stream)
open NativePortfolio (Plan)
open NativeSeries (Block Settings Runs steps)
open NativeProgram (Store)
open NativeCompact (Record)
open CredentialBinding (Derive Uses)
open SignerTimeline (Population)
open AssetAccess (Entry)
open AssetPath (Rule)

variable {n : Nat} {p : Population} {derive : Derive}
  {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}
  {bs : List (Block p n)} {xs : List (Observation p)}
  {d : Settings n} {plans : List (Plan n)} {s : Ledger.State n}
  {w z : Store} {os : List Record} {a : Inspection}

def extra (p : Population) (a : Inspection) :=
  PrivateCoverage.ready (p := p) a.codecs a.credentials [] a.idle a.privateText

def scanned (a : Inspection) := ClientEcho.Projection.passed a.codecs a.credentials a.files

theorem accepted (ok : output table fs derive d plans s w bs xs = some os) :
    passed derive xs = true := by
  unfold output NativeCredentials.run at ok
  split at ok
  · assumption
  · contradiction

theorem exact_release (inputs : Provided derive a.credentials xs) :
    release table fs derive d plans s w bs xs a = some os ↔
      output table fs derive d plans s w bs xs = some os ∧ extra p a = true ∧ scanned a = true := by
  rw [release]
  constructor
  · split
    · rename_i covered
      intro ok
      exact ⟨ok,(InlineEnrollment.scan_iff inputs (accepted ok)).mp covered⟩
    · simp
  · rintro ⟨ok,extras,filter⟩
    have gate : PrivateCoverage.scan a.codecs a.credentials (xs.map event)
        a.idle a.privateText a.files = true :=
      (InlineEnrollment.scan_iff inputs (accepted ok)).mpr ⟨extras,filter⟩
    rw [ite_eq_left gate,ok]

theorem ordinary (inputs : Provided derive a.credentials xs)
    (idle : a.idle = []) (text : a.privateText = []) :
    release table fs derive d plans s w bs xs a = some os ↔
    output table fs derive d plans s w bs xs = some os ∧ scanned a = true := by
  rw [exact_release inputs]
  have trivialExtras : extra p a = true := by rw [extra,idle,text]; rfl
  simp only [trivialExtras,true_and]

def Sources (derive : Derive) (xs : List (Observation p)) (a : Inspection) :=
  ∀ i delivery material, Observation.browser i delivery material ∈ xs →
    ∃ raw, load derive raw = some material ∧ Supplied a.credentials raw ∧
      Admitted derive raw (p.secret i) ∧
      borrow derive raw = some (SignerCommitment.Projection.ed (derive (p.secret i))) ∧
      Shielded (p.secret i) (stream a)

theorem sources (seen : Linked derive bs xs) (inputs : Provided derive a.credentials xs)
    (same : Stable xs) (filter : scanned a = true) : Sources derive xs a := by
  intro i delivery material hit
  obtain ⟨raw,ok,matched,valid⟩ := InlineEnrollment.browser inputs same hit
  obtain ⟨_,_,reads⟩ := seen.native _ hit
  obtain ⟨_,⟨sk,source,pair⟩,_⟩ := CredentialReads.delivered reads
  have eq : raw.publicKey = derive (p.secret i) := by
    have chosen := PrivateSelection.source_iff.mpr (same i delivery material hit)
    rw [← InlineSource.same_public ok,← CredentialReads.unique source chosen]
    exact pair
  refine ⟨raw,ok,matched,valid,InlineSource.borrow_iff.mpr ⟨_,valid,eq,by rw [eq]⟩,?_⟩
  exact InlinePrivacy.inspected (InlineSource.supplied valid matched) filter

structure Report (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (derive : Derive) (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n)
    (w : Store) (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) (a : Inspection) : Prop where
  released : release table fs derive d plans s w bs xs a = some os
  payment : NativePrivateRelease.Report entries table fs derive d plans s w bs z os xs a
  raw : Sources derive xs a
  signers : ∀ i, Uses (MultiSigner.events (steps bs)) i ∨ i ∈ a.idle →
    Shielded (p.secret i) (stream a)
  aliases : ∀ k req j delivery, SharedSafety.Released p k req j delivery →
    SignerTimeline.Event.send j (.browser delivery) ∈ MultiSigner.events (steps bs) →
    Shielded (p.secret k) (stream a)

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (derive : Derive) (d : Settings n) (plans : List (Plan n))
    (s : Ledger.State n) (w : Store) (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) (a : Inspection), Linked derive bs xs →
    Provided derive a.credentials xs →
    (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    Runs d s w bs z →
    output table fs derive d plans s w bs xs = some os → extra p a = true → scanned a = true →
    Report entries table fs derive d plans s w bs z os xs a

theorem verified (full : NativePrivateRelease.Checked entries table fs) :
    Checked entries table fs := by
  intro n p derive d plans s w bs z os xs a seen inputs codec initial safe observed ok extras filter
  have issued := (exact_release inputs).mpr ⟨ok,extras,filter⟩
  have decision := full derive d plans s w bs z os xs a seen codec initial safe observed issued
  exact ⟨issued,decision,sources seen inputs decision.payments.history.same filter,
    fun i mem => InlinePrivacy.protected_iff.mpr (decision.keys i mem),
    fun k req j delivery h hit => InlinePrivacy.protected_iff.mpr (decision.aliases k req j delivery h hit)⟩

end SoraSwap.NativeInlineRelease
