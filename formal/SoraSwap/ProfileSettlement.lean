/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrincipalSettlement

/-! Preserve the source, booking and native checks on one and the same
history. Each nonempty committed call gets an earlier browser send and a
captured native payment whose exact body passed every profile's guard. -/
namespace SoraSwap.ProfileSettlement

open ProfileGuard (Registry Field Safe)
open PrincipalCheckpoint (Checkpoint Payment)
open PrincipalPrivacy (Selection)
open SettlementPrivacy (server)
open PrincipalAudit (Inputs)
open SignerTimeline (Population Event)
open WireList (Capture)
open MultiSigner (Step Call events ledger invocations)
open RequestSigning.Projection (Network)
open PostedHistory (posted batch)
open SourceBatch (predict)

variable {n : Nat} {p : Population} {s : Ledger.State n} {env : SourceBatch.Inputs n}
    {inputs : Inputs p} {a : Selection} {chain : UInt16} {net : Network} {registry : Registry}
    {start last : Checkpoint n} {xs l r : List (Step p n)} {vs : List Capture} {x : Call n}

def advance (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (inputs : Inputs p) (a : Selection) (registry : Registry) (start : Checkpoint n)
    (xs : List (Step p n)) (vs : List Capture) :=
  PrincipalSettlement.advance chain net env inputs (server a registry) start xs vs

theorem accepted : advance chain net env inputs a registry start xs vs = some last ↔
    PrincipalSettlement.advance chain net env inputs (server a registry) start xs vs = some last ∧
    ProfileHistory.audit registry inputs (events xs) = true := by
  exact ⟨fun h => ⟨h,(SettlementPrivacy.server_exact.mp
    (PrincipalSettlement.accepted.mp h).2.1).2.2⟩,And.left⟩

theorem cut (ok : advance chain net env inputs a registry start (l ++ r) vs = some last) :
    let count := (posted start.native.balances l).length
    ∃ mid, advance chain net env inputs a registry start l (vs.take count) = some mid ∧
      PrincipalCheckpoint.advance chain net mid r (vs.drop count) = some last := by
  obtain ⟨pass,all⟩ := accepted.mp ok
  rw [events,List.filterMap_append,ProfileHistory.append,Bool.and_eq_true] at all
  obtain ⟨mid,pre,post⟩ := PrincipalSettlement.cut pass
  exact ⟨mid,accepted.mpr ⟨pre,all.1⟩,post⟩

def Mapped (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (inputs : Inputs p) (a : Selection) (registry : Registry) (start last : Checkpoint n)
    (xs l r : List (Step p n)) (vs : List Capture) (x : Call n) (s : Ledger.State n) :=
  ∃ k q ticket rule v limit d sig,
    PrincipalAudit.Receipt xs l r x start.native.balances s k q (predict env) inputs
      start.tickets last.tickets ∧
    SourceValidity.Result env k q.val x.inv.ops ticket rule ∧
    SourceAudit.calculate env (k,q.val) = some (batch x) ∧
    Payment chain net p start last vs (posted start.native.balances l).length (batch x) k v limit ∧
    limit.request = q.val ∧
    PrincipalFrame.Released l inputs k q v d sig ∧
    CredentialBinding.Confirmed a.derive d.sent sig ∧
    PrincipalPrivacy.Protected a (events xs) v.body ∧
    SharedSafety.Secure xs l r s k q ∧
    SettlementPrivacy.UniqueLogin registry inputs k d ∧
    ProfileHistory.Protected registry (inputs k) d.sent ∧
    v.body = d.sent.wire.body ∧
    ∀ other b, (other,b) ∈ registry → Safe (inputs k).codecs b (.json v.body)

theorem atCall (result : PrincipalSettlement.Result chain net env inputs (server a registry) start last xs vs)
    (audit : ProfileHistory.audit registry inputs (events xs) = true)
    (loc : xs = l ++ .invoke x :: r)
    (ran : Ledger.run x.inv.auth (ledger start.native.balances l) x.inv.ops = some s)
    (active : x.inv.ops ≠ []) :
    Mapped chain net env inputs a registry start last xs l r vs x s := by
  obtain ⟨k,q,ticket,rule,v,limit,d,sig,h,valid,price,paid,eq,seen,cred,secret,secure⟩ :=
    result.calls l x r s loc ran active
  have prior : Event.send k (.browser d) ∈ events xs := by
    rw [loc,events,List.filterMap_append]
    exact List.mem_append_left _ seen.prior
  have same : v.body = d.sent.wire.body := by
    rw [← paid.body,eq,seen.request]; rfl
  refine ⟨k,q,ticket,rule,v,limit,d,sig,h,valid,price,paid,eq,seen,cred,secret,secure,
    SettlementPrivacy.uniqueLogin result.localChecks prior,ProfileHistory.browser audit prior,same,?_⟩
  rw [same]
  exact fun _ _ m => ProfileHistory.sent_bytes audit prior m

structure Result (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (inputs : Inputs p) (a : Selection) (registry : Registry) (start last : Checkpoint n)
    (xs : List (Step p n)) (vs : List Capture) : Prop where
  principal : PrincipalSettlement.Result chain net env inputs (server a registry) start last xs vs
  profiles : ProfileHistory.audit registry inputs (events xs) = true
  privateInputs : ∀ e ∈ events xs, ∀ raw, PrincipalPrivacy.basic inputs e = some raw →
    SettlementPrivacy.Authorized registry inputs e raw ∧
    ∀ part, List.IsInfix part raw → ∀ view, CurlRelease.Reading part view →
      ∀ i, CredentialBinding.Uses (events xs) i ∨ i ∈ a.idle → PrincipalPrivacy.Hidden (p.secret i) view
  calls : ∀ l x r t, xs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger start.native.balances l) x.inv.ops = some t → x.inv.ops ≠ [] →
    Mapped chain net env inputs a registry start last xs l r vs x t

theorem sound (approved : AssetAccess.approved env.model.entries = true)
    (valid : SourceValidity.Checked env.model.entries env.model.table env.model.functions)
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (mapped : AssetTrace.Mapped env.model.entries (invocations xs))
    (pass : advance chain net env inputs a registry start xs vs = some last) :
    Result chain net env inputs a registry start last xs vs := by
  obtain ⟨ok,audit⟩ := accepted.mp pass
  have result := PrincipalSettlement.sound approved valid codec mapped ok
  exact ⟨result,audit,fun _ seen _ field =>
    SettlementPrivacy.confidential result.localChecks seen field,fun _ _ _ _ => atCall result audit⟩

def Checked (entries : List AssetAccess.Entry) (table : List AssetPath.Rule)
    (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (inputs : Inputs p) (a : Selection) (registry : Registry) (start last : Checkpoint n)
    (xs : List (Step p n)) (vs : List Capture),
    env.model.entries = entries → env.model.table = table → env.model.functions = fs →
    (∀ k, p.fields k = BodyCodec.decode) → AssetTrace.Mapped entries (invocations xs) →
    advance chain net env inputs a registry start xs vs = some last →
    Result chain net env inputs a registry start last xs vs ∧
    ∀ l r, xs = l ++ r →
      let count := (posted start.native.balances l).length
      ∃ mid, Result chain net env inputs a registry start mid l (vs.take count) ∧
        PrincipalCheckpoint.advance chain net mid r (vs.drop count) = some last

theorem verified {entries : List AssetAccess.Entry} {table : List AssetPath.Rule}
    {fs : List AssetBinding.Function} (pass : AssetAccess.approved entries = true)
    (valid : SourceValidity.Checked entries table fs) : Checked entries table fs := by
  intro n p chain net env inputs a registry start last xs vs entriesEq tableEq fsEq codec mapped ok
  subst entries table fs
  refine ⟨sound pass valid codec mapped ok,?_⟩
  intro l r loc
  subst xs
  obtain ⟨mid,left,right⟩ := cut ok
  refine ⟨mid,sound pass valid codec ?_ left,right⟩
  intro x hit
  apply mapped x
  rw [invocations,List.filterMap_append]
  exact List.mem_append_left _ hit

end SoraSwap.ProfileSettlement
