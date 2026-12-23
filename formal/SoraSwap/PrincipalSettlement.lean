/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrincipalFrame
import SoraSwap.SettlementPrivacy

/-! An offline audit for a complete interval. The native journal and
remaining tickets move together. Revalidate the full history when
extending the audit, since later disclosures affect earlier requests. -/
namespace SoraSwap.PrincipalSettlement
open PrincipalCheckpoint (Checkpoint Payment)
open PrincipalPrivacy (Protected)
open SettlementPrivacy (Policy)
open PrincipalAudit (Inputs)
open SignerTimeline (Population)
open WireList (Capture)
open MultiSigner (Step Call events ledger invocations)
open RequestSigning.Projection (Network)
open PostedHistory (posted batch)
open SourceBatch (predict)
open SourceReplay (requests)

variable {n : Nat} {p : Population} {s : Ledger.State n} {env : SourceBatch.Inputs n}
    {inputs : Inputs p} {a : Policy} {chain : UInt16} {net : Network}
    {start last : Checkpoint n} {xs l r : List (Step p n)} {vs : List Capture}

def advance (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (inputs : Inputs p) (a : Policy) (start : Checkpoint n)
    (xs : List (Step p n)) (vs : List Capture) :=
  if decide (env.network = net.bytes) && SettlementPrivacy.accept a inputs (events xs) &&
      SharedSafety.accept env.users start.native.balances xs (predict env) &&
      (events xs).all (PrincipalAudit.clean inputs) then
    PrincipalCheckpoint.advance chain net start xs vs
  else none

theorem accepted : advance chain net env inputs a start xs vs = some last ↔
    env.network = net.bytes ∧ SettlementPrivacy.accept a inputs (events xs) = true ∧
    PrincipalSource.accept env start.native.balances xs inputs start.tickets = true ∧
    PrincipalCheckpoint.advance chain net start xs vs = some last := by
  unfold advance PrincipalSource.accept PrincipalAudit.accept
  split
  · rename_i ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨network,credentials⟩,policy⟩,fields⟩ := ok
    refine ⟨fun pass => ⟨network,credentials,?_,pass⟩,fun h => h.2.2.2⟩
    simp only [policy,fields,(PrincipalCheckpoint.accepted.mp pass).2,Option.isSome_some,
      Bool.true_and]
  · rename_i no
    simp only [Bool.and_eq_true,decide_eq_true_eq] at no ⊢
    exact ⟨fun h => (nomatch h),fun ⟨network,privacy,⟨⟨policy,clean⟩,_⟩,_⟩ =>
      (no ⟨⟨⟨network,privacy⟩,policy⟩,clean⟩).elim⟩

theorem cut (pass : advance chain net env inputs a start (l ++ r) vs = some last) :
    let count := (posted start.native.balances l).length
    ∃ mid, advance chain net env inputs a start l (vs.take count) = some mid ∧
      PrincipalCheckpoint.advance chain net mid r (vs.drop count) = some last := by
  obtain ⟨network,privacy,ok,paid⟩ := accepted.mp pass
  obtain ⟨mid,left,right⟩ := PrincipalCheckpoint.cut paid
  rw [events,List.filterMap_append,SettlementPrivacy.append] at privacy
  exact ⟨mid,accepted.mpr ⟨network,(Bool.and_eq_true_iff.mp privacy).1,PrincipalAudit.before ok,
    left⟩,right⟩

def Linked (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (inputs : Inputs p) (a : Policy) (start last : Checkpoint n)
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
    Protected a.toSelection (events xs) v.body ∧
    SharedSafety.Secure xs l r s k q

theorem linked (codec : ∀ k, p.fields k = BodyCodec.decode)
    (source : PrincipalSource.Result env start.native.balances xs inputs start.tickets last.tickets)
    (pass : advance chain net env inputs a start xs vs = some last)
    {x : Call n} (loc : xs = l ++ .invoke x :: r)
    (ran : Ledger.run x.inv.auth (ledger start.native.balances l) x.inv.ops = some s)
    (active : x.inv.ops ≠ []) : Linked chain net env inputs a start last xs l r vs x s := by
  obtain ⟨_,privacy,_,native⟩ := accepted.mp pass
  obtain ⟨k,q,ticket,rule,h,valid,made⟩ := source.calls l x r s loc ran active
  obtain ⟨i,v,limit,payment⟩ := PrincipalCheckpoint.atCall native loc ran active
  obtain ⟨rfl,eq,d,sig,delivery⟩ :=
    PrincipalFrame.payment (codec k) h.tagged h.source payment
  have seen : SignerTimeline.Event.send i (.browser d) ∈ events xs := by
    rw [loc,events,List.filterMap_append]
    exact List.mem_append_left _ delivery.prior
  have guard := SettlementPrivacy.credentials privacy
  have same : v.body = d.sent.wire.body := by
    rw [← payment.body,eq,delivery.request]; rfl
  exact ⟨i,q,ticket,rule,v,limit,d,sig,h,valid,made,payment,eq,delivery,
    CredentialBinding.browser guard seen delivery.authorized,
    PrincipalPrivacy.browser (SettlementPrivacy.screened privacy) seen _ (by rw [same]; simp [PrincipalPrivacy.visible]),
    (h.aliases (CredentialBinding.coherent guard)).1⟩

structure Result (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (inputs : Inputs p) (a : Policy) (start last : Checkpoint n)
    (xs : List (Step p n)) (vs : List Capture) : Prop where
  network : env.network = net.bytes
  state : PrincipalCheckpoint.advance chain net start xs vs = some last
  replay : PrincipalReplay.replay env p.verification start.native.balances start.tickets
    (requests start.native.balances xs) = some (last.native.balances,last.tickets)
  source : PrincipalSource.Result env start.native.balances xs inputs start.tickets last.tickets
  localChecks : SettlementPrivacy.accept a inputs (events xs) = true
  protectedUsers : CredentialGuard.Secure CredentialGuard.allUsers (events xs)
  allFields : ∀ e ∈ events xs, ∀ b ∈ PrincipalPrivacy.outputs inputs e, Protected a.toSelection (events xs) b
  calls : ∀ l x r t, xs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger start.native.balances l) x.inv.ops = some t → x.inv.ops ≠ [] →
    Linked chain net env inputs a start last xs l r vs x t

theorem sound (approved : AssetAccess.approved env.model.entries = true)
    (valid : SourceValidity.Checked env.model.entries env.model.table env.model.functions)
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (mapped : AssetTrace.Mapped env.model.entries (invocations xs))
    (pass : advance chain net env inputs a start xs vs = some last) :
    Result chain net env inputs a start last xs vs := by
  obtain ⟨network,privacy,ok,native⟩ := accepted.mp pass
  have src := PrincipalSource.sound approved valid codec mapped ok
    (PrincipalCheckpoint.accepted.mp native).2
  exact ⟨network,native,by rw [PrincipalCheckpoint.balances native]; exact src.replay,src,privacy,
    (CredentialBinding.accept_iff.mp (SettlementPrivacy.credentials privacy)).1,
    fun _ seen _ => SettlementPrivacy.publicData privacy seen,
    fun _ _ _ _ => linked codec src pass⟩

def Checked (entries : List AssetAccess.Entry) (table : List AssetPath.Rule)
    (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (inputs : Inputs p) (a : Policy) (start last : Checkpoint n)
    (xs : List (Step p n)) (vs : List Capture),
    env.model.entries = entries → env.model.table = table → env.model.functions = fs →
    (∀ k, p.fields k = BodyCodec.decode) → AssetTrace.Mapped entries (invocations xs) →
    advance chain net env inputs a start xs vs = some last →
    Result chain net env inputs a start last xs vs ∧
    ∀ l r, xs = l ++ r →
      let count := (posted start.native.balances l).length
      ∃ mid, Result chain net env inputs a start mid l (vs.take count) ∧
        PrincipalCheckpoint.advance chain net mid r (vs.drop count) = some last

theorem verified {entries : List AssetAccess.Entry} {table : List AssetPath.Rule}
    {fs : List AssetBinding.Function} (pass : AssetAccess.approved entries = true)
    (valid : SourceValidity.Checked entries table fs) : Checked entries table fs := by
  intro n p chain net env inputs a start last xs vs entriesEq tableEq fsEq codec mapped ok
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

end SoraSwap.PrincipalSettlement
