/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BrowserExample
import SoraSwap.BrowserKnowledge
import SoraSwap.SignedFunding

/-!
A synthetic estimated browser request funds the checked cover root.
Interpret account "alice" as wallet 0 and the argument as one whole unit.
Use the same admitted packet and the same signed request for the replay
control. This models host association and permission, not live admission,
real credentials, fee collection or a replay policy.
-/
namespace SoraSwap.BrowserFunding

open AssetAccess AssetTrace
open SignedHistory (Channel Routed Tagged Collision Call)
open BrowserHistory (FromBrowser Elsewhere)
open BrowserExample (delivery context quoted readFee writeFee)
open SignedExample (account address method key)
open SignedFunding (packet config allow unit start output)
open CoverExecution.Projection (initial)

abbrev root := SignedFunding.root

def accepted : CanonicalRequest.Accepted := ⟨delivery.sent.req, delivery.sent.valid⟩

def events : List (BrowserSubmission.Event context) := [.browser delivery]

/-- Reclassify that exact signed call as an earlier use of the key. -/
def replay : List (BrowserSubmission.Event context) := [.other (.call delivery.sent)]

def world : SignerIsolation.World (DetachedSigning.Projection.digest context.blake) where
  history i := if i = key then BrowserSubmission.history events [] else ⟨[], []⟩
  exposedKey i := i = 1
  exposedPassword _ := False

def channel : Channel context :=
  ⟨world, key, account, SignedFunding.channel.resolve, events.map BrowserSubmission.Event.project,
    [], rfl⟩

theorem same_history : channel.events = replay.map BrowserSubmission.Event.project := rfl

theorem safe : ¬ channel.world.exposedKey channel.key := SignedExample.safe

theorem no_collision : ¬ Collision channel accepted := by
  rintro ⟨event, seen, ne, _⟩
  have eq : event = .call delivery.sent := List.mem_singleton.mp seen
  exact ne (by rw [eq]; rfl)

theorem only_browser : ¬ Elsewhere events accepted := by
  rintro ⟨sent, seen, _⟩
  cases List.mem_singleton.mp seen

def funding (e : Entry) := packet e accepted config allow 0 unit

theorem routed {e : Entry} (name : e.name = root) : Routed channel e accepted := by
  obtain ⟨sig, evidence⟩ := delivery.sent.evidence
  have known := BrowserSubmission.released (world := world) (key := key)
    (events := events) (extra := []) (d := delivery) rfl List.mem_cons_self
  exact ⟨evidence.route.2.1, known.1, sig, address, "cover.policy_manager", method,
    evidence.signature, evidence.authority,
    BrowserSubmission.unchanged delivery "contract_address" (by decide),
    BrowserSubmission.unchanged delivery "entrypoint" (by decide), rfl, name⟩

def StrictLoss (e : Entry) :=
  (execute start ([funding e].map Call.inv)).balance 7 0 +
    SignedHistory.amount false true 7 0 (SignedHistory.log start [funding e]) < start.balance 7 0

theorem debit (e : Entry) : StrictLoss e := by
  change output.balance 7 0 + 0 < start.balance 7 0
  decide

variable {entries : List Entry} {e : Entry}

/-- Read the explanation of the only debit from the loss theorem, for
    either classification of the same projected signing history. -/
theorem from_loss {es : List (BrowserSubmission.Event context)}
    (loss : BrowserHistory.Loss entries channel es start [funding e]) :
    Attributed entries e ⟨7, .transfer (0 : Fin 2) 1 unit⟩ ∧
    (Elsewhere es accepted ∨ FromBrowser channel es e accepted) := by
  obtain ⟨row, mem, r, tag, _, _, attr, why⟩ := loss 7 0 (debit e)
  have eq : row = ⟨some accepted, e, ⟨7, .transfer 0 1 unit⟩⟩ := List.mem_singleton.mp mem
  subst row
  change some accepted = some r at tag
  obtain rfl := Option.some.inj tag
  exact ⟨attr, (why.resolve_left safe).resolve_left no_collision⟩

/-- Recover the precise target, application payload and quoted fee from the
    browser witness returned for the debit. -/
structure Details (e : Entry) : Prop where
  source : FromBrowser channel events e accepted
  authorization : ∃ sig, BrowserSubmission.Bound delivery sig
  entry : e.name = "cover.policy_manager.fund_reserve"
  authority : context.fields accepted.val.body "authority" = some "alice"
  address : context.fields accepted.val.body "contract_address" = some "fixture-cover"
  method : context.fields accepted.val.body "entrypoint" = some "fund_reserve"
  argument : context.fields accepted.val.body "payload" = some "{\"amount\":\"1\"}"
  fee : context.fields accepted.val.body "fee_payment" = some (writeFee quoted)
  quote : (context.fields accepted.val.body "fee_payment").bind readFee = some quoted

theorem details (source : FromBrowser channel events e accepted) : Details e := by
  have recovered := source
  obtain ⟨d, seen, same, _, args, sig, moduleName, bound, lookup, name⟩ := source
  have eq : d = delivery := BrowserSubmission.Event.browser.inj (List.mem_singleton.mp seen)
  subst d
  have moduleEq : "cover.policy_manager" = moduleName := Option.some.inj lookup
  subst moduleName
  refine ⟨recovered, ⟨sig, bound⟩, name, ?_, ?_, ?_, args, ?_, ?_⟩
  · rw [same]; exact bound.authority
  · rw [same]; exact bound.address
  · rw [same]; exact bound.entry
  · rw [same]; exact bound.fee
  · rw [same]; exact bound.decodedFee

def blocked : BrowserSubmission.Input context :=
  BrowserExample.make
    (SignedExample.tool BrowserExample.httpMessage BrowserExample.outer) (fun _ => none)

/-- This second classification has the same known signature and debit.
    Every current attempt is disabled, but a previous release accounts
    for the signature. No second signing or second debit is required. -/
structure ReplayControl (entries : List Entry) (e : Entry) : Prop where
  sameHistory : channel.events = replay.map BrowserSubmission.Event.project
  sameRequest : blocked.call = delivery.input.call
  stopped : blocked.send = none
  covered : ∀ d, .browser d ∈ replay → d.input ∈ [blocked]
  off : ∀ i ∈ [blocked], BrowserSignatures.enabled i.attempt = false
  loss : BrowserHistory.Loss entries channel replay start [funding e]
  strict : StrictLoss e
  outside : Elsewhere replay accepted
  absent : ¬ FromBrowser channel replay e accepted

theorem replay_control (loss : BrowserHistory.Loss entries channel replay start [funding e]) :
    ReplayControl entries e := by
  have covered : ∀ d, .browser d ∈ replay → d.input ∈ [blocked] := by
    intro d mem
    cases List.mem_singleton.mp mem
  have off : ∀ i ∈ [blocked], BrowserSignatures.enabled i.attempt = false := by
    intro i mem
    obtain rfl := List.mem_singleton.mp mem
    rfl
  have absent : ¬ FromBrowser channel replay e accepted := by
    rintro ⟨d, seen, _⟩
    have ok := d.success
    rw [BrowserSubmission.disabled (off _ (covered _ seen))] at ok
    contradiction
  exact ⟨same_history, rfl, BrowserExample.disabled, covered, off, loss, debit e,
    (from_loss loss).2.resolve_right absent, absent⟩

def Settled (entries : List Entry) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ Mapped entries [(funding e).inv] ∧
    Tagged channel [funding e] ∧
    BrowserHistory.Loss entries channel events start [funding e] ∧ StrictLoss e ∧
    Attributed entries e ⟨7, .transfer (0 : Fin 2) 1 unit⟩ ∧ Details e ∧
    BrowserSubmission.checks delivery BrowserExample.expected BrowserExample.response ∧
    (∀ k, CoverExecution.Projection.execute config k allow (initial start) 0 3 (.fund unit) =
      some { initial start with ledger := output }) ∧
    execute start [(funding e).inv] = output ∧
    output.balance 7 0 = 0 ∧ output.balance 7 1 = unit ∧ Ledger.Backed output ∧
    SignedHistory.amount true true 7 0 (SignedHistory.log start [funding e]) = unit ∧
    ¬ SignerIsolation.Known channel.world (.key channel.key) ∧
    ¬ Collision channel accepted ∧ ¬ Elsewhere events accepted ∧ ReplayControl entries e

/-- Instantiate the audited bundle twice, changing only the classification
    of a signing event. The concrete history rules out collisions without
    any global injectivity assumption. -/
theorem settled (pass : approved entries)
    (included : root ∈ origins entries .transfer) : Settled entries := by
  obtain ⟨e, mem, name, reachable⟩ := (origins_iff _).mp included
  have mapped := SignedFunding.mapped_payment mem reachable accepted
  have tags := SignedFunding.labels (routed name)
  have check := BrowserHistory.checked pass (n := 2) channel
  have loss := (check events start [funding e] rfl mapped tags).1
  have older := (check replay start [funding e] same_history mapped tags).1
  obtain ⟨attr, why⟩ := from_loss loss
  exact ⟨e, mem, name, mapped, tags, loss, debit e, attr,
    details (why.resolve_left only_browser), BrowserExample.admitted, SignedFunding.funded,
    rfl, rfl, rfl, Ledger.batch_preserves allow [⟨7, .transfer 0 1 unit⟩] SignedFunding.backed,
    rfl, fun exposed => safe (SignerIsolation.key_iff.mp exposed), no_collision, only_browser,
    replay_control older⟩

/-- The other user's exposed key and both released signatures can be
    combined. Projecting the resulting observations still gives neither
    the funding key nor any password. The replay has the same preimage. -/
def profiles (i : Nat) :=
  BrowserKnowledge.profile (if i = key then events else []) []

theorem descriptions (i : Nat) : BrowserKnowledge.Describes (world.history i) (profiles i) := by
  by_cases same : i = key
  · simp only [world,profiles,ite_eq_left same]
    exact .record events []
  · simp only [world,profiles,ite_eq_right same]
    exact .record ([] : List (BrowserSubmission.Event context)) []

def observations : SignerIsolation.Item :=
  .pair (.key 1) (.pair
    (.signature key (CanonicalRequest.signed context.sha accepted.val))
    (.signature key (DetachedSigning.Projection.digest context.blake delivery.exchange.localPayload)))

theorem mixed (password : Nat) :
    BrowserKnowledge.observable world.exposedKey world.exposedPassword profiles observations ∧
    ¬ SignerIsolation.Known world (.pair observations (.key key)) ∧
    ¬ SignerIsolation.Known world (.pair observations (.password password)) ∧
    BrowserKnowledge.Matches events accepted ∧ BrowserKnowledge.Matches replay accepted := by
  have complete : world.history key = BrowserSubmission.history events [] := rfl
  obtain ⟨http,transaction⟩ := BrowserSubmission.released complete (d := delivery) List.mem_cons_self
  have seen : SignerIsolation.Known world observations :=
    .pair (.leakKey 1 rfl) (.pair http transaction)
  exact ⟨(BrowserKnowledge.pooled descriptions _).mp seen,
    fun h => safe (SignerIsolation.key_iff.mp (.right h)),
    fun h => SignerIsolation.password_iff.mp (.right h),
    ((BrowserKnowledge.request (ch := channel) (events := events) rfl accepted).mp http).resolve_left safe,
    ((BrowserKnowledge.request same_history accepted).mp http).resolve_left safe⟩

end SoraSwap.BrowserFunding
