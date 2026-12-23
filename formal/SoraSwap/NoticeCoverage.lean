/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsPeak
import SoraSwap.NoticePrefix

/-!
Specialize the combined receipt, principal and privacy proof to a given
writer inventory. The source checker instantiates Checked with the current
public entrypoints, routes and function bindings. Options histories add
checks for the same calls and balances at the product layer.
-/
namespace SoraSwap.NoticeCoverage
open NoticeTrace (Entry steps notices consistent)
open MultiSigner (events ledger invocations)
open PrincipalCheckpoint (Checkpoint)
open SignerTimeline (Population)
open WireList (Capture)
open RequestSigning.Projection (Network)

variable {n : Nat} {p : Population} {chain : UInt16} {net : Network}
  {env : SourceBatch.Inputs n} {ins : PrincipalAudit.Inputs p} {guard : SettlementPrivacy.Policy}
  {start last : Checkpoint n} {xs l r : List (Entry p n)} {vs : List Capture}

structure Result (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (ins : PrincipalAudit.Inputs p) (guard : SettlementPrivacy.Policy)
    (start last : Checkpoint n) (xs : List (Entry p n)) (vs : List Capture) : Prop where
  audit : NoticeAudit.Passed chain net env ins guard start last xs vs
  effects : EffectAudit.Verified env.model.entries env.users start.native.balances
    (steps xs) (SourceBatch.predict env)
  source : SourceCertificate.Result env start.native.balances (steps xs)
  order : SourceAudit.reconstruct env (SourceAudit.keys (notices xs)) = some (notices xs)
  replay : SourceReplay.replay env start.native.balances (SourceAudit.keys (notices xs)) =
    some last.native.balances
  ledgerSafe : Ledger.Backed start.native.balances → Ledger.Backed last.native.balances
  journal : ∀ asset, AssetHistory.Reconciled asset start.native.balances last.native.balances
    (AssetHistory.journal start.native.balances (invocations (steps xs)))
  limits : ∀ bucket, TicketLedger.spent bucket (notices xs) + TicketLedger.cap bucket last.tickets ≤
    TicketLedger.cap bucket start.tickets
  captures : last.native.used = start.native.used ++ vs.map (TransactionOnce.stamp PayloadHash.digest) ∧
    last.native.used.Nodup ∧ vs.length = (notices xs).length
  privateKeys : CredentialGuard.Secure CredentialGuard.allUsers (events (steps xs))
  fields : ∀ e ∈ events (steps xs), ∀ b ∈ PrincipalPrivacy.outputs ins e,
    PrincipalPrivacy.Protected guard.toSelection (events (steps xs)) b
  calls : ∀ l x r, xs = l ++ .invoke x true :: r →
    ∃ out, Ledger.run x.inv.auth (ledger start.native.balances (steps l)) x.inv.ops = some out ∧
      NoticeSecurity.Linked chain net env ins guard start last xs l r vs x out
  rejected : ∀ l x r, xs = l ++ .invoke x false :: r →
    NoticeAudit.review chain net env ins guard start (l ++ r) vs = some last
  options : ∀ {m count} (sc : Ledger.Asset → Nat) book
    (s z : OptionsStream.Frame n m count) (stream : List (OptionsStream.Event p n count)),
    OptionsStream.trace stream = xs → OptionsStream.At sc s s start.native.balances →
    OptionsStream.run sc (OptionsPrivacy.policy env book) s stream = some z →
    OptionsStream.Result chain net env ins guard start last stream vs sc book s z

theorem sound (approved : AssetAccess.approved env.model.entries = true)
    (valid : SourceValidity.Checked env.model.entries env.model.table env.model.functions)
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (mapped : AssetTrace.Mapped env.model.entries (invocations (steps xs)))
    (pass : NoticeAudit.Passed chain net env ins guard start last xs vs) :
    Result chain net env ins guard start last xs vs := by
  have effects := NoticeEffects.verified pass approved mapped
  obtain ⟨keys,data⟩ := NoticeSecurity.protectedUsers pass
  refine ⟨pass,effects,NoticeEffects.source pass,NoticeEffects.ordered pass,NoticeEffects.replay pass,
    ?_,?_,fun bucket => (NoticeAudit.totals pass bucket).1,?_,keys,data,
    fun _ _ _ => NoticeSecurity.linked pass valid codec,
    fun _ _ _ loc => NoticeAudit.accepted.mpr (NoticeEffects.omitted pass loc),?_⟩
  · rw [pass.balances]; exact effects.backing
  · rw [pass.balances]
    exact (AssetReplay.reconciles (AssetReplay.reconstruct _ _)).2
  · obtain ⟨wire,_,once⟩ := TransactionReceipt.accepted.mp pass.reserved
    obtain ⟨saved,fresh⟩ := TransactionOnce.accepted.mp once
    exact ⟨saved,fresh,(WireList.length wire).symm⟩
  · intro m count sc book s z stream same h run
    apply OptionsStream.verified valid codec h
    rw [OptionsStream.passes,same]
    exact ⟨pass,run⟩

def Checked (entries : List AssetAccess.Entry) (table : List AssetPath.Rule)
    (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (ins : PrincipalAudit.Inputs p) (guard : SettlementPrivacy.Policy) (start last : Checkpoint n)
    (xs : List (Entry p n)) (vs : List Capture),
    env.model.entries = entries → env.model.table = table → env.model.functions = fs →
    (∀ k, p.fields k = BodyCodec.decode) → AssetTrace.Mapped entries (invocations (steps xs)) →
    NoticeAudit.review chain net env ins guard start xs vs = some last →
    Result chain net env ins guard start last xs vs ∧
    ∀ l r, xs = l ++ r →
      let count := (notices l).length
      ∃ mid, Result chain net env ins guard start mid l (vs.take count) ∧
        consistent mid.native.balances r = true ∧
        last.native.balances = ledger mid.native.balances (steps r) ∧
        TransactionReceipt.admitReceipts chain net (WireList.project p) mid.native.used
          (notices r) (vs.drop count) = some last.native.used ∧
        PrincipalLimits.run p.verification mid.tickets (notices r) = some last.tickets

theorem verified {entries : List AssetAccess.Entry} {table : List AssetPath.Rule}
    {fs : List AssetBinding.Function} (approved : AssetAccess.approved entries = true)
    (valid : SourceValidity.Checked entries table fs) : Checked entries table fs := by
  intro n p chain net env ins guard start last xs vs entriesEq tableEq fsEq codec mapped ok
  subst entries table fs
  have pass := NoticeAudit.accepted.mp ok
  refine ⟨sound approved valid codec mapped pass,?_⟩
  intro l r loc
  obtain ⟨mid,pre,wire,limits⟩ := NoticePrefix.cut pass loc
  obtain ⟨status,balances⟩ := NoticePrefix.suffix pass loc pre
  refine ⟨mid,sound approved valid codec ?_ pre,status,balances,wire,limits⟩
  intro x hit
  apply mapped x
  rw [loc,show steps (l ++ r) = steps l ++ steps r from List.map_append,
    invocations,List.filterMap_append]
  exact List.mem_append_left _ hit

end SoraSwap.NoticeCoverage
