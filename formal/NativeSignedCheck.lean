/- SPDX-License-Identifier: Apache-2.0 -/
import NativeRealization
import NativeEffectPrivacy
import NativeHandlerReceipt

/-!
Check the private signer audit inputs and the complete ledger receipt in
one decision. Its expected journal is computed from the independent permit
table. A complete, authentic handler segmentation remains a host input.
-/
namespace SoraSwap.NativeSignedCheck

open SignerTimeline (Population)
open SignerAudit (inputs Input)
open MultiSigner (Directory Step invocations)
open EffectAudit (Permits batches)
open NativeOwnerRules (Encoding restrict)
open NativeScale (Layout Matches)
open NativeEffects (Segment trace)
open NativeHandlerSegments (Segmented)
open NativeRealization (expected Report)
open Iroha (AccountId AssetKey touchedKeys)
open AssetAccess (Entry)

section

variable {n : Nat} {p q : Population} {users : Directory} {entries : List Entry}
  {s : Ledger.State n} {xs : List (Step p n)} {ys : List (Step q n)} {allow : Permits n}
  {chain : UInt16} {enc : Encoding} {protect : AccountId → Bool}
  {m : Layout n} {l r v : Iroha.Ledger} {rows : List Segment} {a b : AssetKey → Nat}

def audit (p : Population) (users : Directory) (s : Ledger.State n) (seen : List (Input n))
    (allow : Permits n) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (l : Iroha.Ledger) (rows : List Segment) (limit : AssetKey → Nat) : Bool :=
  let permitted := restrict p chain enc protect m allow
  EffectAudit.replay p.sha p.fields users s seen permitted &&
    NativeEffectCheck.check l rows (NativeScale.events m
      (EffectAudit.expected permitted (batches s seen))) limit

/-- No equality of signing secrets or unreleased histories is assumed.
    The replay inputs, request interpretation and verification keys
    must agree. The native ledger can also vary outside the trace reads. -/
theorem independent (verification : p.verification = q.verification)
    (fields : p.fields = q.fields) (hashes : p.sha = q.sha) (seen : inputs xs = inputs ys)
    (ledger : NativeEffectPrivacy.Agree (trace rows) l r)
    (limits : ∀ k ∈ touchedKeys (trace rows), a k = b k) :
    audit p users s (inputs xs) allow chain enc protect m l rows a =
    audit q users s (inputs ys) allow chain enc protect m r rows b := by
  simp only [audit, NativeOwnerRules.independent verification fields, fields, hashes, seen]
  rw [NativeEffectPrivacy.independent rows _ ledger limits]

theorem audit_iff :
    audit p users s (inputs xs) allow chain enc protect m l rows a = true ↔
    EffectAudit.accept users s xs (restrict p chain enc protect m allow) = true ∧
    NativeEffectCheck.check l rows (expected m s xs) a = true := by
  simp only [audit, Bool.and_eq_true]
  constructor
  · rintro ⟨ok,pass⟩
    rw [EffectAudit.authorized (xs := xs) ok] at pass
    exact ⟨ok,pass⟩
  · rintro ⟨ok,pass⟩
    rw [EffectAudit.authorized ok]
    exact ⟨ok,pass⟩

theorem rejection (run : Segmented l rows v) :
    audit p users s (inputs xs) allow chain enc protect m l rows a = false ↔
    EffectAudit.accept users s xs (restrict p chain enc protect m allow) = false ∨
    NativeEffectCheck.Rejected l rows (expected m s xs) a := by
  rw [← NativeEffectCheck.rejected_iff run]
  simp only [← Bool.not_eq_true, audit_iff]
  cases EffectAudit.accept users s xs (restrict p chain enc protect m allow) <;>
    cases NativeEffectCheck.check l rows (expected m s xs) a <;> decide

def Checked (entries : List Entry) : Prop :=
  ∀ {n : Nat} {p : Population} (users : Directory) (s : Ledger.State n) (xs : List (Step p n))
    (allow : Permits n) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (l : Iroha.Ledger) (rows : List Segment) (v : Iroha.Ledger) (a : AssetKey → Nat),
    AssetTrace.Mapped entries (invocations xs) → Matches m s l → LedgerScale.Safe m.scale s →
    LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations xs)) →
    Segmented l rows v →
    (audit p users s (inputs xs) allow chain enc protect m l rows a = true ↔
      EffectAudit.accept users s xs (restrict p chain enc protect m allow) = true ∧
      ∃ f, Report entries users s xs allow chain enc protect m l (NativeAdmissions.prepared l (trace rows))
        f rows v a)

theorem verified (approved : AssetAccess.approved entries) : Checked entries := by
  intro n p users s xs allow chain enc protect m l rows v a mapped start safe room run
  rw [audit_iff]
  constructor
  · rintro ⟨ok, pass⟩
    rcases NativeRealization.classify approved mapped ok start safe room run a with yes | no
    · exact ⟨ok,yes.2⟩
    · exact (Bool.noConfusion (pass.symm.trans no.1))
  · rintro ⟨ok,f,report⟩
    exact ⟨ok,NativeEffectCheck.check_iff.mpr ⟨⟨v,run.replayed⟩,report.ordered,report.sideBound⟩⟩

end

open NativeOwnerPayment (users history allow accepted encoding protect)
open NativeOwnerDelivery (delivery)
open NativeHandlerReceipt (rows noneAllowed)
open PermitFunding (people)
open NativeScaleExamples (m)
open NativeFunding (initial)
open SignedFunding (start root)

def Example (entries : List Entry) : Prop :=
  ∃ e ∈ entries, e.name = root ∧
    (∀ chain, audit people users start (inputs (history e delivery)) (allow (accepted delivery))
      chain encoding protect m initial rows noneAllowed = true ↔ chain = 369) ∧
    ∃ v, Segmented initial rows v ∧ v.bal NativeFunding.payer = none ∧
      v.bal NativeFunding.vault = some SignedFunding.unit

theorem example_accepted {entries : List Entry} (approved : AssetAccess.approved entries)
    (included : root ∈ AssetAccess.origins entries .transfer) : Example entries := by
  obtain ⟨e,mem,name,paid,u,_,_,_,pass,report,payer,vault,_⟩ :=
    NativeHandlerReceipt.settled approved included
  refine ⟨e,mem,name,?_,u.ledger,report.native,payer,vault⟩
  intro chain
  rw [audit_iff, paid.1 chain]
  exact ⟨And.left,fun eq => ⟨eq,pass⟩⟩

end SoraSwap.NativeSignedCheck

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeSignedCheck.independent, `SoraSwap.NativeSignedCheck.audit_iff,
      `SoraSwap.NativeSignedCheck.rejection, `SoraSwap.NativeSignedCheck.verified,
      `SoraSwap.NativeSignedCheck.example_accepted] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked joint decision, ledger privacy and signed handler acceptance on chain 369"
