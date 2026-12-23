/- SPDX-License-Identifier: Apache-2.0 -/
import NativeOccurrence
import SoraSwap.EffectAudit
import SoraSwap.Authority
import SoraSwap.BrowserDisclosure

/-!
Connect an accepted audit of ordered effects to each position in Iroha's
principal replay. The host supplies the complete interleaving, invocation
tags, credential directory, resolved native keys and independent permits.
The observation model and browser delivery assumptions are those of EffectAudit.
-/
namespace SoraSwap.NativePermits

open AssetAccess (Entry)
open AssetTrace (Invocation Attributed Mapped)
open MultiSigner (Call Directory Step invocations ledger)
open SignerTimeline (Population Before)
open SignerAudit (inputs)
open EffectAudit (Permits batches)
open Ledger (State)
open NativeScale (Layout Matches Ready Receipt events)
open Iroha (LedgerEvent)

variable {n : Nat} {p : Population} {users : Directory} {entries : List Entry}
  {s : State n} {xs : List (Step p n)} {allow : Permits n}
  {m : Layout n} {l f : Iroha.Ledger} {pre post : List LedgerEvent} {e : LedgerEvent}

/-- Restore the observations on each side of this invocation. Other
    invocations with the same operations can have different request tags. -/
theorem split_invocations {before after : List (Invocation n)} {y : Invocation n}
    (cut : invocations xs = before ++ y :: after) :
    ∃ a x b, xs = a ++ .invoke x :: b ∧ invocations a = before ∧
      x.inv = y ∧ invocations b = after := by
  induction xs generalizing before with
  | nil => simp [invocations] at cut
  | cons step rest ih =>
    cases step with
    | observe obs =>
      obtain ⟨a, x, b, eq, more⟩ := ih cut
      exact ⟨.observe obs :: a, x, b, by simp [eq], more⟩
    | invoke call =>
      change call.inv :: invocations rest = _ at cut
      cases before with
      | nil =>
        obtain ⟨head, tail⟩ := List.cons.inj cut
        exact ⟨[], call, rest, rfl, rfl, head, tail⟩
      | cons first tail =>
        obtain ⟨head, later⟩ := List.cons.inj cut
        obtain ⟨a, x, b, eq, prior, hit, remaining⟩ := ih later
        refine ⟨.invoke call :: a, x, b, by simp [eq], ?_, hit, remaining⟩
        change call.inv :: invocations a = first :: tail
        rw [head, prior]

open SignerCommitment.Projection (Key account binds ed)

/-- Disclosure and identity of the very delivery that supplies the
    authorization witness. Resolution and the separately read verification
    key are external observations. Distinct keys require a digest collision. -/
structure WireEvidence {c : SignedCalls.Context} (d : BrowserSubmission.Delivery c) : Prop where
  disclosed : d.wire = BrowserDisclosure.publish c.json (BrowserDisclosure.visible d)
    (BrowserDisclosure.released d)
  publicKey : SignatureEncoding.decode d.wire.headers.publicKey = some c.pk.val
  committed : d.wire.headers.account = AccountHeader.encode c.pk.val
  valid : AccountHeader.ValidV1 d.wire.headers.account
  canonical : ∀ (chain other : UInt16) (p : SignerDiagnostics.Flags) (r : SignerDiagnostics.Run)
    (warnings : List String) (borrowed : Option Key),
    p.publicPlaceholder = false →
    Authority.Projection.readBinding d.input.pub chain p r =
      .ok (some d.input.prep.raw.scope.account, warnings) →
    d.exchange.keyBound =
      binds AccountHeader.blake (I105Readings.Projection.decode other d.exchange.selected) borrowed →
    Authority.Exact d chain other borrowed
  resolved : ∀ (resolve : String → Option SigningFiles.Bytes) (borrowed : Option Key),
    resolve d.input.prep.raw.scope.account = account AccountHeader.blake (ed c.pk) →
    d.exchange.keyBound = binds AccountHeader.blake (resolve d.exchange.selected) borrowed →
    resolve d.exchange.selected = some (AccountHeader.identifier c.pk.val) ∧
    ∃ key, borrowed = some key ∧
      account AccountHeader.blake key = some (AccountHeader.identifier c.pk.val) ∧
      (key = ed c.pk ∨ SignerCommitment.Collision AccountHeader.blake (ed c.pk) key)

theorem wire {c : SignedCalls.Context} (d : BrowserSubmission.Delivery c) : WireEvidence d := by
  obtain ⟨_, evidence⟩ := d.sent.evidence
  have text : d.wire.headers.account = AccountHeader.encode c.pk.val :=
    evidence.headerAccount.trans (RequestSigning.account_digits c.pk.val)
  refine ⟨BrowserDisclosure.reconstruct d, evidence.headerKey, text,
    by rw [text]; exact (AccountHeader.valid _).1,
    fun _ _ _ _ _ _ real loaded verified => Authority.from_loader real loaded verified, ?_⟩
  intro resolve borrowed cli native
  obtain ⟨_, _, _, _, _, selected, _, agreement⟩ :=
    BrowserIdentity.delivered (d := d) cli native
  exact ⟨selected, agreement⟩

/-- A release in this call's own prefix for the credential and exact
    request that selected the permit. Resolve the estimated browser target
    through that same credential's directory entry. -/
def Delivery (users : Directory) (a : List (Step p n)) (root : Entry)
    (k : Nat) (req : CanonicalRequest.Accepted) : Prop :=
  ∃ (d : BrowserSubmission.Delivery (p.context k)) (sig moduleName : String),
    .send k (.browser d) ∈ MultiSigner.events a ∧ req.val = d.sent.req ∧
    BrowserSubmission.Bound d sig ∧ WireEvidence d ∧ d.exchange.selected = (users k).account ∧
    (users k).resolve d.prep.stable.target.address = some moduleName ∧
    root.name = moduleName ++ "." ++ d.prep.stable.target.entrypoint

private theorem delivery {a b : List (Step p n)} {x : Call n} {k : Nat}
    {req : CanonicalRequest.Accepted} (timed : MultiSigner.Timed users xs)
    (cut : xs = a ++ .invoke x :: b) (tag : x.tag = some (k, req))
    (source : SpendAudit.Origin k a req) : Delivery users a x.inv.entry k req := by
  obtain ⟨sig, d, front, back, sent, _, same, bound, _⟩ := source
  obtain ⟨_, _, _, address, moduleName, method, _, actor, target, entry, resolve, name⟩ :=
    timed a x b cut k req tag
  rw [same] at actor target entry
  have account := Option.some.inj (bound.authority.symm.trans actor)
  have contract := Option.some.inj (bound.address.symm.trans target)
  have methodName := Option.some.inj (bound.entry.symm.trans entry)
  refine ⟨d, sig, moduleName, by rw [sent]; simp, same, bound, wire d, bound.selected.trans account, ?_, ?_⟩
  · rw [contract]
    exact resolve
  · rw [methodName]
    exact name

/-- The call containing this event has one permit for its full list of
    operations. Its position is fixed in the input, the nonempty successful
    batches and the native replay. Failed calls contribute no events. -/
def Position (entries : List Entry) (users : Directory) (s : State n) (xs : List (Step p n))
    (allow : Permits n) (m : Layout n) (l f : Iroha.Ledger)
    (pre : List LedgerEvent) (e : LedgerEvent) (post : List LedgerEvent) : Prop :=
  ∃ a x b first o last u v final h j k req,
    xs = a ++ .invoke x :: b ∧
    batches s (inputs xs) = batches s (inputs a) ++ x :: batches final (inputs b) ∧
    x.inv.ops = first ++ o :: last ∧ Attributed entries x.inv.entry o ∧
    x.tag = some (k, req) ∧ allow k req.val = some x.inv.ops ∧
    SpendAudit.Origin k a req ∧ Delivery users a x.inv.entry k req ∧
    (∀ i, ¬ Before (MultiSigner.events xs) i (.key k)) ∧
    Ledger.run x.inv.auth (ledger s a) x.inv.ops = some final ∧
    Ledger.run x.inv.auth (ledger s a) first = some u ∧
    x.inv.auth u o = true ∧ Ledger.allowed u o.asset o.action = true ∧
    Ledger.step x.inv.auth u o = some v ∧ Ledger.run x.inv.auth v last = some final ∧
    pre = events m (AssetHistory.journal s (invocations a)) ++ first.map m.event ∧
    m.event o = e ∧
    post = last.map m.event ++ events m (AssetHistory.journal final (invocations b)) ∧
    Iroha.replay pre l = .ok h ∧ e.apply h = .ok j ∧ Iroha.replay post j = .ok f ∧
    Matches m u h ∧ Matches m v j

theorem position (timed : MultiSigner.Timed users xs)
    (audit : EffectAudit.Verified entries users s xs allow)
    (atEvent : NativeOccurrence.Occurrence entries m s (invocations xs) l f pre e post) :
    Position entries users s xs allow m l f pre e post := by
  obtain ⟨left, root, o, right, u, v, h, j, _, front, event, back, origin, attr, native⟩ := atEvent
  obtain ⟨before, y, after, first, last, final, cut, rfl, ops, earlier, later,
    ran, start, grant, rule, step, done⟩ := origin
  obtain ⟨a, x, b, split, rfl, rfl, rfl⟩ := split_invocations cut
  have active : x.inv.ops ≠ [] := by simp [ops]
  obtain ⟨k, req, tag, permit, source, secret⟩ := audit.origin a x b final split ran active
  refine ⟨a, x, b, first, o, last, u, v, final, h, j, k, req, split, ?_, ops, attr, tag, permit,
    source, delivery timed split tag source, secret, ran, start, grant, rule, step, done,
    ?_, event, ?_, native⟩
  · rw [split, EffectAudit.append]
    change _ ++ batches (ledger s a) (.invoke x :: inputs b) = _
    change Ledger.run x.inv.auth (ledger s a) x.inv.ops = some final at ran
    simp [batches, ran, active]
  · rw [← front, earlier]
    simp [events, List.map_map, Function.comp_def]
  · rw [← back, later]
    simp [events, List.map_map, Function.comp_def]

structure Report (entries : List Entry) (users : Directory) (s : State n)
    (xs : List (Step p n)) (allow : Permits n) (m : Layout n) (l f : Iroha.Ledger) : Prop where
  audit : EffectAudit.Verified entries users s xs allow
  receipt : Receipt entries m s (invocations xs) l f
  authorized : Iroha.replay (events m (EffectAudit.expected allow (batches s (inputs xs)))) l = .ok f
  positions : ∀ pre e post, events m (AssetHistory.journal s (invocations xs)) = pre ++ e :: post →
    Position entries users s xs allow m l f pre e post

/-- A supplied successful native receipt suffices without a static mint budget. -/
theorem of_receipt (approved : AssetAccess.approved entries)
    (mapped : Mapped entries (invocations xs)) (ok : EffectAudit.accept users s xs allow = true)
    (start : Matches m s l) (receipt : Receipt entries m s (invocations xs) l f) :
    Report entries users s xs allow m l f := by
  have audit := EffectAudit.sound approved mapped ok
  have timed : MultiSigner.Timed users xs := by
    unfold EffectAudit.accept EffectAudit.replay at ok
    simp only [Bool.and_eq_true, SignerAudit.replay_eq, SignerAudit.accept_iff] at ok
    exact ok.1.1
  refine ⟨audit, receipt, ?_, fun _ _ _ cut => position timed audit
    (NativeOccurrence.occurrence approved mapped start receipt.replay cut)⟩
  rw [EffectAudit.authorized ok]
  exact receipt.replay

def Checked (entries : List Entry) : Prop :=
  ∀ {n : Nat} {p : Population} (users : Directory) (s : State n) (xs : List (Step p n))
    (allow : Permits n) (m : Layout n) (l : Iroha.Ledger),
    Mapped entries (invocations xs) → EffectAudit.accept users s xs allow = true →
    Matches m s l → LedgerScale.Safe m.scale s →
    LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations xs)) →
    (∀ row ∈ AssetHistory.journal s (invocations xs), Ready m l row.2) →
    ∃ f, Report entries users s xs allow m l f

theorem verified (approved : AssetAccess.approved entries) : Checked entries := by
  intro n p users s xs allow m l mapped ok start safe room ready
  obtain ⟨f, receipt⟩ := NativeScale.verified approved m s (invocations xs) l mapped start safe room ready
  exact ⟨f, of_receipt approved mapped ok start receipt⟩

end SoraSwap.NativePermits

open Lean in
run_elab do
  for name in #[`SoraSwap.NativePermits.wire, `SoraSwap.NativePermits.split_invocations, `SoraSwap.NativePermits.position,
      `SoraSwap.NativePermits.of_receipt, `SoraSwap.NativePermits.verified] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked each native event against its exact invocation, browser request and ordered permit"
