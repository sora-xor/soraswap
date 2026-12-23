/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePoolReceipt

/-!
Read back a settled swap from the allocated list and the staged draft.
Relate its disclosure to the scan on the signed history, even if the
registers other than the list pointer are arbitrary.
-/
namespace SoraSwap.CodePoolDisclosure
open CodePolicy (Loaded)
open CodePoolSettlement (venue Result)
open CodePoolReceipt (draft prepared)
open CodeRouteAttribution (History Audited Source)
open CodePoolPrivacy (Chunks projected chunks passes)
open CodePublicFrame (Names)
open CodeBinWalk (Trace)
open CodeBinTranscript (Row)
open CodeRoutePublication (Safe)
open CodePoolExecution (Snapshot)
open CodePoolApproval (caller)
open CanonicalRequest (Bytes)
open MultiSigner (events Step Call ledger)

variable {p : SignerTimeline.Population} {n : Nat} {h : History p n}
  {x router : Loaded} {s : Source p n} {u z : SwapHistory.State n} {host : CodeBinEval.Host}
  {e : CodeQuoteEval.Inputs} {t : Trace} {rows : List Row}
  {names : Names n} {scope : String} {prior later : Chunks}
  {c : ResponseTokens.Codecs} {creds : ClientEcho.Credentials}
  {idle : List Nat} {texts : List String}

theorem bundled {files : List Loaded} {roles : List AssetAccess.Entry}
    {hash : CodeTargets.Hash} {dir : CodeTargets.Directory}
    (pools : CodePoolBundle.Bundle files roles) (routes : CodeRouteBundle.Bundle files roles hash dir)
    (bins : CodeBinBundle.Bundle files roles) (sc : CodeBinOffer.Scales host h.pool.terms)
    (ok : Audited h)
    (pool : ∀ k, (h.policy.users k).resolve h.pool.poolAddress = some CodePoolABI.owner)
    {l r : List (Step p n)} {y : Call n} {after : Ledger.State n}
    (split : h.steps = l ++ .invoke y :: r)
    (ran : Ledger.run y.inv.auth (ledger h.start.ledger l) y.inv.ops = some after)
    (active : y.inv.ops ≠ []) :
    ∃ x ∈ files, ∃ router ∈ files, CodePoolBundle.Checked x ∧
      CodeRouteBundle.Checked router hash dir ∧ CodeBinBundle.Checked router.file ∧
      ∃ s u z t rows, s.before = l ∧ s.call = y ∧ s.after = r ∧ s.settled = after ∧
        Result x router host h s u z t rows := by
  obtain ⟨x,mem,image⟩ := pools.present
  obtain ⟨router,inside,route⟩ := routes.present
  have bin := (bins.all router inside route.routes.router).toChecked
  exact ⟨x,mem,router,inside,image,route,bin,
    CodePoolSettlement.each image route bin sc ok pool split ran active⟩

def read (names : Names n) (scope : String) (base : Bool) (m : FillHeap.Heap) (r : FillReader.Reg)
    (change : Option (FillRoute.Changes n)) : Option Chunks := do
  let d ← change
  let ws ← FillReader.collect m r
  return chunks names scope base d.ops ws d.paid

theorem observed (image : CodePoolBundle.Checked x) (result : Result x router host h s u z t rows)
    (snap : Snapshot (venue h s) e (caller (venue h s) s.route s.amounts))
    (handle : Trace → Nat) (old : FillHeap.Heap) (region : FillHeap.Allocated (handle t))
    (names : Names n) (scope : String) :
    let v := venue h s
    let d := draft v s u (handle t) old
    ∃ memory, FillHeap.publish (handle t) (FillHeap.init (handle t) old) t.changes = some memory ∧
      ∀ r : FillReader.Reg, r 6 = .raw (handle t) →
        read names scope v.base memory r d = some (projected h s names scope) := by
  obtain ⟨ready,_,memory,pub,_,all⟩ := CodePoolReceipt.published image result snap handle old region
  obtain ⟨ops,_,paid,_⟩ := CodePoolReceipt.accepted result
  refine ⟨memory,pub,fun r ptr => ?_⟩
  simp only [read,ready,Option.bind_eq_bind,Option.bind_some,(all r ptr).1,ops,paid,
    result.replayed.writes]
  rfl

theorem protectedOutput (image : CodePoolBundle.Checked x)
    (result : Result x router host h s u z t rows)
    (snap : Snapshot (venue h s) e (caller (venue h s) s.route s.amounts))
    (handle : Trace → Nat) (old : FillHeap.Heap) (region : FillHeap.Allocated (handle t))
    (ok : passes h s names scope prior later c creds idle texts = true)
    {decode : Bytes → Option String} {prod : Bool} {first second : KeyContinuity.Reading}
    {key : String} {user : Nat} {out : KeyContinuity.Export}
    (loaded : KeyContinuity.Loaded decode prod first second key s.delivery)
    (clock : KeyContinuity.SameClock first second)
    (written : KeyContinuity.Published user key out) (source : creds.privateKey = decode first.raw) :
    let v := venue h s
    let d := draft v s u (handle t) old
    ∃ memory files,
      FillHeap.publish (handle t) (FillHeap.init (handle t) old) t.changes = some memory ∧
      (∀ r : FillReader.Reg, r 6 = .raw (handle t) → read names scope v.base memory r d = some files) ∧
      let raw := ((prior ++ files ++ later).map Prod.snd).flatten
      Safe p s.approval.ticket.key c texts raw ∧ Safe p s.profile c texts raw ∧
      (∀ i, CredentialBinding.Uses (events h.steps) i ∨ i ∈ idle → Safe p i c texts raw) ∧
      SigningKeys.Projection.parse .secret (ClientEcho.Projection.signerKey key) =
        some (p.secret s.approval.ticket.key) ∧
      PrivateRecordPrivacy.TextSafe (p.secret s.approval.ticket.key) raw ∧
      ∀ view ∈ [raw,OutputEscapes.decode raw],
        ¬ List.IsInfix (KeyContinuity.written out) view ∧
        ¬ List.IsInfix (SigningBoundary.der (p.secret s.approval.ticket.key)) view := by
  obtain ⟨memory,pub,readback⟩ := observed image result snap handle old region names scope
  obtain ⟨files,exactly,safe,signer,all⟩ :=
    CodePoolPrivacy.protectedOutput result.toPayment snap handle ok
  obtain ⟨data,shown,protectedKey⟩ := CodePoolPrivacy.stableKey result.toPayment snap handle ok
    loaded clock written source
  have captured := CodePoolPrivacy.rendered result.toPayment snap handle names scope
  obtain rfl := Option.some.inj (captured.symm.trans exactly)
  obtain rfl := Option.some.inj (captured.symm.trans shown)
  exact ⟨memory,_,pub,readback,safe,signer,all,protectedKey⟩

end SoraSwap.CodePoolDisclosure
