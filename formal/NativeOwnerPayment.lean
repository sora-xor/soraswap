/- SPDX-License-Identifier: Apache-2.0 -/
import NativeOwnership
import NativeFunding
import NativeOwnerDelivery
import NativeOwnerExamples

/-!
Exercise the stronger audit on the very same one-unit cover payment as
NativeFunding, using an I105 controller and a request-specific permit.
Every account in this example is protected. Only the source pays.
-/
namespace SoraSwap.NativeOwnerPayment

open AssetAccess (Entry approved origins)
open NativeOwnerRules (Encoding bigEndian owner restrict)
open NativeScaleExamples (m)
open NativeFunding (payer vault transfer initial)
open PermitFunding (payment people)
open SignedFunding (unit root start)
open SignedExample (pk)
open BrowserExample (context selector)
open BrowserSubmission (Delivery)
open CanonicalRequest (Accepted)

def account := Authority.Projection.authority 369 pk

/-- Reserve the first numeric label for one account without identifying
    any two of the other valid account identifiers. -/
def reserve (enc : Encoding) (chosen : SigningFiles.Bytes) : Encoding where
  name id := if id = chosen then ⟨0⟩ else ⟨(enc.name id).id + 1⟩
  injective := by
    intro a b first second same
    split at same <;> split at same
    · exact Eq.trans (by assumption : a = chosen) (Eq.symm (by assumption))
    · simp at same
    · simp at same
    · apply enc.injective first second
      have eq := Nat.succ.inj (congrArg Iroha.AccountId.id same)
      exact congrArg Iroha.AccountId.mk eq

def vaultId := NativeOwnerExamples.identifier pk 1
def encoding := reserve (reserve bigEndian vaultId) (AccountHeader.identifier pk.val)

theorem payer_id : payer.account = owner encoding pk := by
  simp only [owner, encoding, reserve, ite_true]
  rfl

theorem vault_id : I105.Projection.valid vaultId = true ∧
    vault.account = encoding.name vaultId ∧ vault.account ≠ payer.account := by
  have ne : vaultId ≠ AccountHeader.identifier pk.val := by
    intro eq
    have bad : (12 : UInt8) = 4 := (List.cons.inj eq).1
    contradiction
  refine ⟨rfl, ?_, by decide +kernel⟩
  simp only [encoding, reserve, ite_true, ne, ite_false]
  rfl

def protect (_ : Iroha.AccountId) := true
def users : MultiSigner.Directory := fun _ => ⟨account, SignedFunding.channel.resolve⟩
def accepted (d : Delivery context) : Accepted := ⟨d.sent.req, d.sent.valid⟩

def allow (r : Accepted) : EffectAudit.Permits 2 := fun k q =>
  let x := r.val
  if k = 0 ∧ q.network = x.network ∧ q.method = x.method ∧ q.path = x.path ∧
      q.pairs = x.pairs ∧ q.body = x.body ∧ q.timestamp = x.timestamp ∧ q.nonce = x.nonce
  then some [payment] else none

def request (e : Entry) (r : Accepted) : MultiSigner.Call 2 :=
  ⟨(PermitFunding.request e).inv, some (0, r)⟩

def history (e : Entry) (d : Delivery context) : List (MultiSigner.Step people 2) :=
  [.observe (.send 0 (.browser d)), .invoke (request e (accepted d))]

variable {e : Entry} {d : Delivery context}

theorem routed (name : e.name = root) (actor : d.input.prep.raw.scope.account = account)
    (target : d.prep.stable.target = selector) :
    SignerAudit.accept users (history e d) = true := by
  apply (SignerAudit.accept_iff ..).mpr
  intro a x b split k r tag
  simp [history, List.cons_eq_append_iff] at split
  rcases split with ⟨_, rfl, rfl, rfl, rfl⟩
  cases tag
  obtain ⟨sig, bound⟩ := BrowserSubmission.submitted d
  refine ⟨bound.evidence.route.2.1, (SignerTimeline.request _ 0 (accepted d)).mpr
    (.inr ⟨.browser d, List.mem_cons_self, rfl⟩), sig, SignedExample.address,
    "cover.policy_manager", SignedExample.method, bound.evidence.signature,
    bound.authority.trans (congrArg some actor), ?_, ?_, rfl, name⟩
  · exact bound.address.trans (congrArg (fun t => some t.address) target)
  · exact bound.entry.trans (congrArg (fun t => some t.entrypoint) target)

theorem permitted {r : Accepted} (authority : people.fields 0 r.val.body "authority" = some account) :
    restrict people 369 encoding protect m (allow r) 0 r.val = some [payment] := by
  rw [NativeOwnerRules.restrict_iff]
  refine ⟨by simp [allow], authority, ?_⟩
  intro o mem
  obtain rfl := List.mem_singleton.mp mem
  rw [← NativeOwnerRules.controls_iff]
  change decide (0 < unit → protect payer.account = true → payer.account = owner encoding pk) = true
  exact decide_eq_true (fun _ _ => payer_id)

/-- Factor out the request to avoid reducing the full digest when proving
    that the release and permit refer to identical bytes. -/
theorem batch (e : Entry) (r : Accepted) (permits : EffectAudit.Permits 2)
    (ok : permits 0 r.val = some [payment]) :
    let xs := [SignerAudit.Input.release 0 r.val true, .invoke (request e r)]
    ((EffectAudit.batches start xs).map (EffectAudit.message people.sha)).Nodup ∧
    (EffectAudit.batches start xs).all (EffectAudit.permitted people.sha xs permits) = true := by
  let xs := [SignerAudit.Input.release 0 r.val true, .invoke (request e r)]
  have eq : xs.all (SpendAudit.consistent people.sha 0 r.val) = true := by
    simp only [xs, List.all_cons, List.all_nil, Bool.and_true, SpendAudit.consistent,
      and_self, ite_true, Bool.true_and]
    change decide (r.val.network = r.val.network ∧ r.val.method = r.val.method ∧
      r.val.path = r.val.path ∧ r.val.pairs = r.val.pairs ∧ r.val.body = r.val.body ∧
      r.val.timestamp = r.val.timestamp ∧ r.val.nonce = r.val.nonce) = true
    simp
  change [_].Nodup ∧ [request e r].all (EffectAudit.permitted people.sha xs permits) = true
  refine ⟨by simp, ?_⟩
  change (true && xs.all (SpendAudit.consistent people.sha 0 r.val) &&
    decide (permits 0 r.val = some [payment]) && true) = true
  simp [eq, ok]

theorem pass (name : e.name = root) (actor : d.input.prep.raw.scope.account = account)
    (target : d.prep.stable.target = selector) :
    EffectAudit.accept users start (history e d)
      (restrict people 369 encoding protect m (allow (accepted d))) = true := by
  obtain ⟨_, bound⟩ := BrowserSubmission.submitted d
  have permit := permitted (r := accepted d) (bound.authority.trans (congrArg some actor))
  rw [EffectAudit.accept, EffectAudit.replay, SignerAudit.replay_eq, routed name actor target]
  have result := batch e (accepted d) _ permit
  exact Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨rfl, decide_eq_true result.1⟩, result.2⟩

theorem admitted_iff (name : e.name = root) (actor : d.input.prep.raw.scope.account = account)
    (target : d.prep.stable.target = selector) (chain : UInt16) :
    EffectAudit.accept users start (history e d)
      (restrict people chain encoding protect m (allow (accepted d))) = true ↔ chain = 369 := by
  constructor
  · intro ok
    obtain ⟨k, r, tag, permit, _⟩ := EffectAudit.atCall (p := people) ok
      (l := [.observe (.send 0 (.browser d))]) (x := request e (accepted d)) (r := [])
      (t := SignedFunding.output) rfl rfl (by intro h; cases h)
    cases tag
    obtain ⟨_, found, _⟩ := NativeOwnerRules.restrict_iff.mp permit
    obtain ⟨_, bound⟩ := BrowserSubmission.submitted d
    have text : people.fields 0 (accepted d).val.body "authority" = some account :=
      bound.authority.trans (congrArg some actor)
    exact (Authority.agree (Option.some.inj (found.symm.trans text))).1
  · rintro rfl
    exact pass name actor target

def Paid (entries : List Entry) (e : Entry) (d : Delivery context) : Prop :=
  (∀ chain, EffectAudit.accept users start (history e d)
    (restrict people chain encoding protect m (allow (accepted d))) = true ↔ chain = 369) ∧
  payer.account = owner encoding pk ∧
  I105.Projection.valid vaultId = true ∧ vault.account = encoding.name vaultId ∧
  vault.account ≠ payer.account ∧
  NativeWallet.paid payer transfer = unit ∧
  NativeScale.events m (AssetHistory.journal start (MultiSigner.invocations (history e d))) =
    [transfer] ∧
  ∃ v, NativeOwnership.Report entries users start (history e d) (allow (accepted d)) 369
    encoding protect m initial v ∧
    NativeOwnership.Source users start (history e d) (allow (accepted d)) 369 encoding m
      [] transfer [] payer ∧
    Iroha.replay [transfer] initial = .ok v ∧ v.bal payer = none ∧
    v.bal vault = some unit ∧ v.supply (m.id 7) = unit

theorem paid {entries : List Entry} (ok : approved entries)
    (mem : e ∈ entries) (name : e.name = root) (reachable : AssetAccess.Reach e.plan .transfer)
    (actor : d.input.prep.raw.scope.account = account) (target : d.prep.stable.target = selector) :
    Paid entries e d := by
  have mapped : AssetTrace.Mapped entries (MultiSigner.invocations (history e d)) :=
    SignedFunding.mapped_payment mem reachable (accepted d)
  have same : MultiSigner.invocations (history e d) =
      MultiSigner.invocations (PermitFunding.history e) := by
    exact Eq.trans (b := [(PermitFunding.request e).inv]) rfl rfl
  obtain ⟨⟨v, report⟩, _⟩ := NativeOwnership.verified ok users start (history e d)
    (allow (accepted d)) 369 encoding protect m initial mapped (pass name actor target)
    NativeFunding.matches_initial NativeFunding.safe (by rw [same]; exact NativeFunding.budget e)
    (by rw [same]; exact NativeFunding.ready e)
  have run : Iroha.replay [transfer] initial = .ok v := report.permits.receipt.replay
  exact ⟨admitted_iff name actor target, payer_id, vault_id.1, vault_id.2.1, vault_id.2.2,
    rfl, rfl, v, report,
    report.debit [] transfer [] rfl payer rfl (show 0 < unit by decide +kernel), run,
    NativeFunding.final_balances run⟩

open NativeOwnerDelivery (delivery loader)
open SignerCommitment.Projection (ed)

/-- The same synthetic delivery supplies the loader observation, native
    check and exact permit, with all three interpreted on one account. -/
def Settled (entries : List Entry) : Prop :=
  Authority.Projection.readBinding delivery.input.pub 369 loader (.finished 0 [account] "") =
    .ok (some delivery.input.prep.raw.scope.account, []) ∧
  Authority.Exact delivery 369 369 (some (ed pk)) ∧
  ∃ e ∈ entries, e.name = root ∧ Paid entries e delivery

theorem settled {entries : List Entry} (ok : approved entries)
    (included : root ∈ origins entries .transfer) : Settled entries := by
  obtain ⟨e, mem, name, reachable⟩ := (AssetAccess.origins_iff _).mp included
  exact ⟨NativeOwnerDelivery.loaded, NativeOwnerDelivery.exact_authority,
    e, mem, name, paid ok mem name reachable NativeOwnerDelivery.account_eq NativeOwnerDelivery.target⟩

end SoraSwap.NativeOwnerPayment

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeOwnerPayment.payer_id, `SoraSwap.NativeOwnerPayment.vault_id,
      `SoraSwap.NativeOwnerPayment.routed,
      `SoraSwap.NativeOwnerPayment.permitted, `SoraSwap.NativeOwnerPayment.batch,
      `SoraSwap.NativeOwnerPayment.pass, `SoraSwap.NativeOwnerPayment.admitted_iff,
      `SoraSwap.NativeOwnerPayment.paid, `SoraSwap.NativeOwnerPayment.settled] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked canonical owner, signed payment, chain separation and native reserve balances"
