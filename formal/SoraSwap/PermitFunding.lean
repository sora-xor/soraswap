/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BrowserFunding
import SoraSwap.EffectAudit

/-!
A nonempty instance of the exact effect audit. Reuse the browser funding
fixture, its transfer amount and the cover execution model. Only index
zero is used. The permit below is supplied separately from the call.
-/
namespace SoraSwap.PermitFunding

open AssetAccess (Entry approved origins)
open SignedFunding (root unit start output)
open BrowserFunding (accepted funding)
open MultiSigner (Directory Step Call invocations ledger)
open BrowserExample (delivery)
open EffectAudit (accept Verified)

def people : SignerTimeline.Population :=
  ⟨SignedExample.blake,fun _ => SignedExample.sk,fun _ => SignedExample.pk,
    fun _ => SignedExample.sha,fun _ => BodyCodec.encode,fun _ => BodyCodec.decode⟩

def users : Directory := fun _ => ⟨SignedExample.account,SignedFunding.channel.resolve⟩
def payment : Ledger.Op 2 := ⟨7,.transfer 0 1 unit⟩

def permit : EffectAudit.Permits 2 := fun k r =>
  let q := accepted.val
  if k = 0 ∧ r.network = q.network ∧ r.method = q.method ∧ r.path = q.path ∧
      r.pairs = q.pairs ∧ r.body = q.body ∧ r.timestamp = q.timestamp ∧ r.nonce = q.nonce
  then some [payment] else none

def request (e : Entry) : Call 2 := ⟨(funding e).inv,some (0,accepted)⟩
def history (e : Entry) : List (Step people 2) :=
  [.observe (.send 0 (.browser delivery)),.invoke (request e)]

theorem pass {e : Entry} (name : e.name = root) : accept users start (history e) permit = true := by
  have route : SignerAudit.accept users (history e) = true := by
    apply (SignerAudit.accept_iff ..).mpr
    intro l x r split k q tag
    simp [history,List.cons_eq_append_iff] at split
    rcases split with ⟨_,rfl,rfl,rfl,rfl⟩
    cases tag
    have signed := BrowserFunding.routed name
    exact ⟨signed.1,(SignerTimeline.request _ 0 accepted).mpr
      (.inr ⟨.browser delivery,List.mem_cons_self,rfl⟩),signed.2.2⟩
  rw [accept,EffectAudit.replay,SignerAudit.replay_eq,route]
  -- The remaining comparisons depend only on the tag and operations.
  -- Replacing the entry in this part of the check is definitional.
  let probe : Entry := ⟨root,true,.assetOps,.write .transfer⟩
  suffices h : (true && decide ((EffectAudit.batches start (SignerAudit.inputs (history probe))).map
      (EffectAudit.message people.sha)).Nodup &&
      (EffectAudit.batches start (SignerAudit.inputs (history probe))).all
        (EffectAudit.permitted people.sha (SignerAudit.inputs (history probe)) permit)) = true by
    exact h
  dsimp only [probe]
  decide +kernel

def Settled (entries : List Entry) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ accept users start (history e) permit = true ∧
    Verified entries users start (history e) permit ∧
    EffectAudit.expected permit (EffectAudit.batches start (SignerAudit.inputs (history e))) =
      [(e,payment)] ∧ ledger start (history e) = output ∧
    ∀ k, CoverExecution.Projection.execute SignedFunding.config k SignedFunding.allow
      (CoverExecution.Projection.initial start) 0 3 (.fund unit) =
      some { CoverExecution.Projection.initial start with ledger := output }

theorem settled {entries : List Entry} (ok : approved entries)
    (included : root ∈ origins entries .transfer) : Settled entries := by
  obtain ⟨e,mem,name,reachable⟩ := (AssetAccess.origins_iff _).mp included
  have mapped : AssetTrace.Mapped entries (invocations (history e)) :=
    SignedFunding.mapped_payment mem reachable accepted
  have valid := pass name
  refine ⟨e,mem,name,valid,EffectAudit.sound ok mapped valid,?_,rfl,SignedFunding.funded⟩
  rw [EffectAudit.authorized valid]
  rfl

end SoraSwap.PermitFunding
