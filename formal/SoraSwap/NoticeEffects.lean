/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.NoticeSecurity

/-!
Project a reviewed notice stream to the principal effects journal. Removing
committed zero payments from that projection preserves order and message
uniqueness. Signer checks still use the full history, including failed calls.
-/
namespace SoraSwap.NoticeEffects

open NoticeAudit (Passed allowed)
open NoticeTrace (Entry steps notices consistent)
open MultiSigner (Call events ledger invocations)
open PostedHistory (Batch batch posted scan)
open PrincipalCheckpoint (Checkpoint)
open WireList (Capture project)
open RequestSigning.Projection (Network)
open SignerTimeline (Population)
open SignerAudit (inputs)
open EffectAudit (batches)
open SourceBatch (predict)

variable {n : Nat} {p : Population} {env : SourceBatch.Inputs n}
  {ins : PrincipalAudit.Inputs p} {guard : SettlementPrivacy.Policy}
  {start last : Checkpoint n} {chain : UInt16} {net : Network}
  {xs l r : List (Entry p n)} {vs : List Capture} {x : Call n}

theorem positive (h : Passed chain net env ins guard start last xs vs) :
    (posted start.native.balances (steps xs)).Sublist (notices xs) := by
  rw [← NoticeTrace.positive h.status]
  exact List.filter_sublist

theorem shared (h : Passed chain net env ins guard start last xs vs) :
    SharedCheck.accepted start.native.balances (steps xs) = true := by
  exact SharedCheck.check_iff.mpr (h.shared.slice (fun _ mem => mem) (positive h))

/-- Uniqueness by verification key implies uniqueness by signer index.
    Several indices may have the same verification key. -/
theorem unique (h : Passed chain net env ins guard start last xs vs) :
    ((batches start.native.balances (inputs (steps xs))).map (EffectAudit.message p.sha)).Nodup := by
  let alias := Option.map fun pair : Nat × CanonicalRequest.Bytes =>
    (p.verification pair.1,pair.2)
  have nd := ((positive h).map (SharedCheck.message p.verification p.sha)).nodup h.shared.messages
  have aligned : (posted start.native.balances (steps xs)).map
      (SharedCheck.message p.verification p.sha) =
      ((batches start.native.balances (inputs (steps xs))).map (EffectAudit.message p.sha)).map alias := by
    simp only [posted,List.map_map]
    apply List.map_congr_left
    intro y _
    cases tag : y.tag <;> simp [SharedCheck.message,batch,EffectAudit.message,tag,alias]
  rw [aligned] at nd
  exact List.Pairwise.of_map alias (fun _ _ ne eq => ne (congrArg alias eq)) nd

theorem accepted (h : Passed chain net env ins guard start last xs vs) :
    EffectAudit.accept env.users start.native.balances (steps xs) (predict env) = true := by
  simp only [EffectAudit.accept,EffectAudit.replay,Bool.and_eq_true,SignerAudit.replay_eq,
    SignerAudit.accept_iff,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨h.timed,unique h⟩,?_⟩
  intro y mem
  have one := h.approvals (batch y) ((positive h).subset (List.mem_map_of_mem mem))
  cases tag : y.tag with
  | none => simp [allowed,batch,tag] at one
  | some pair =>
    obtain ⟨k,q⟩ := pair
    simp only [allowed,batch,tag,Option.map_some,Option.any_some,Bool.and_eq_true] at one
    simp only [EffectAudit.permitted,tag,SpendAudit.unexposed_eq,SpendAudit.consistent_eq,
      Bool.and_eq_true]
    exact one.1

theorem verified (h : Passed chain net env ins guard start last xs vs)
    (approved : AssetAccess.approved env.model.entries = true)
    (mapped : AssetTrace.Mapped env.model.entries (invocations (steps xs))) :
    EffectAudit.Verified env.model.entries env.users start.native.balances (steps xs) (predict env) := by
  exact EffectAudit.sound approved mapped (accepted h)

/-- Even a committed call with no transfer has an independently computed
    entry name and operation list. -/
theorem agrees (h : Passed chain net env ins guard start last xs vs)
    (b : Batch n) (mem : b ∈ notices xs) : SourceAudit.Agrees env b := by
  have one := h.approvals b mem
  obtain ⟨name,tag,ops⟩ := b
  cases tag with
  | none => simp [allowed] at one
  | some pair =>
    obtain ⟨k,q⟩ := pair
    simp only [allowed,Option.any_some,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at one
    obtain ⟨⟨_,price⟩,t,restored,root⟩ := one
    exact ⟨k,q,rfl,price,by simp [SourceAudit.calculate,restored,price,root]⟩

theorem ordered (h : Passed chain net env ins guard start last xs vs) :
    SourceAudit.reconstruct env (SourceAudit.keys (notices xs)) = some (notices xs) := by
  exact SourceAudit.ordered (agrees h)

/-- The principal journal can be reconstructed from the projected requests
    alone, with the same balances and per-account totals. -/
theorem source (h : Passed chain net env ins guard start last xs vs) :
    SourceCertificate.Result env start.native.balances (steps xs) := by
  have each := fun b mem => agrees h b ((positive h).subset mem)
  have exactBatches := SourceAudit.ordered each
  have observed := PostedBook.observed (accepted h) (fun _ => true)
  have all : (posted start.native.balances (steps xs)).filter (fun _ => true) =
      posted start.native.balances (steps xs) := List.filter_eq_self.mpr (fun _ _ => rfl)
  simp only [PostedBook.used,all] at observed
  have rebuilt : SourceReplay.Rebuilt env start.native.balances (steps xs) := by
    refine ⟨exactBatches,?_,accepted h,observed.1,observed.2⟩
    simp only [SourceReplay.replay,SourceReplay.requests,exactBatches,Option.bind_eq_bind,
      Option.bind_some,SourceReplay.projection]
    exact AssetReplay.reconstruct _ _
  exact ⟨rebuilt,each,SourceBudget.balances rebuilt,SourceBudget.exact rebuilt,SourceBudget.split rebuilt⟩

theorem projection (h : Passed chain net env ins guard start last xs vs) :
    (notices xs).flatMap Batch.ops =
      (AssetHistory.journal start.native.balances (invocations (steps xs))).map Prod.snd := by
  rw [← SourceReplay.projection,← NoticeTrace.positive h.status]
  generalize notices xs = bs
  induction bs with
  | nil => rfl
  | cons b bs ih => cases eq : b.ops <;> simp [eq,ih]

/-- The full ordered request list replays to the closing checkpoint.
    Zero-effect notices participate in reconstruction and contribute no operations. -/
theorem replay (h : Passed chain net env ins guard start last xs vs) :
    SourceReplay.replay env start.native.balances (SourceAudit.keys (notices xs)) =
      some last.native.balances := by
  simp only [SourceReplay.replay,ordered h,Option.bind_eq_bind,Option.bind_some,projection h,h.balances]
  exact AssetReplay.reconstruct _ _

/-- Dropping an invocation leaves every remaining call's signer events
    at its own cutoff unchanged. -/
theorem timed {users : MultiSigner.Directory} {left right : List (MultiSigner.Step p n)}
    (h : MultiSigner.Timed users (left ++ .invoke x :: right)) :
    MultiSigner.Timed users (left ++ right) := by
  intro a y b loc k q tag
  rcases List.append_eq_append_iff.mp loc with ⟨t,rfl,rfl⟩ | ⟨t,rfl,split⟩
  · have later := h (left ++ .invoke x :: t) y b (by simp) k q tag
    simpa [events] using later
  · cases t with
    | nil =>
      rw [List.nil_append] at split
      subst right
      have later := h (a ++ [.invoke x]) y b (by simp) k q tag
      simpa [events] using later
    | cons head tail =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj split
      exact h a y (tail ++ .invoke x :: right) (by simp) k q tag

theorem omitted (h : Passed chain net env ins guard start last xs vs)
    (loc : xs = l ++ .invoke x false :: r) :
    Passed chain net env ins guard start last (l ++ r) vs := by
  obtain ⟨_,balance,same⟩ := NoticeTrace.rejected h.status loc
  have observed : events (steps xs) = events (steps (l ++ r)) := by simp [loc,steps,events]
  refine ⟨h.network,?_,?_,?_,?_,?_,?_,h.balances.trans balance,?_,?_⟩
  · have ok := h.status
    rw [loc,NoticeTrace.append,NoticeTrace.consistent,Bool.and_eq_true,Bool.and_eq_true] at ok
    rw [NoticeTrace.append,Bool.and_eq_true]
    exact ⟨ok.1,ok.2.2⟩
  · have all := h.timed
    rw [loc,show steps (l ++ .invoke x false :: r) = steps l ++ .invoke x :: steps r by simp [steps]] at all
    rw [show steps (l ++ r) = steps l ++ steps r from List.map_append]
    exact timed all
  · rw [← observed]; exact h.privacy
  · rw [← observed]; exact h.clean
  · intro b mem
    have yes := h.approvals b (by rwa [same])
    simpa only [allowed,observed] using yes
  · apply h.shared.slice _ (by rw [same]; exact List.Sublist.refl _)
    intro y mem
    simp [loc,steps,inputs,SignerAudit.projectStep] at mem ⊢
    exact mem.imp_right Or.inr
  · rw [← same]; exact h.reserved
  · rw [← same]; exact h.limits

/-- Rejected attempts contribute no journal rows, including after an
    arbitrary prefix and with later payments present. -/
theorem journal (h : Passed chain net env ins guard start last xs vs)
    (loc : xs = l ++ .invoke x false :: r) :
    MultiSigner.journal start.native.balances (steps xs) =
      MultiSigner.journal start.native.balances (steps (l ++ r)) := by
  have failed := (NoticeTrace.rejected h.status loc).1
  have split : steps xs = steps l ++ .invoke x :: steps r := by simp [loc,steps]
  rw [WriterReceipt.flatten,WriterReceipt.flatten,split,
    show steps (l ++ r) = steps l ++ steps r from List.map_append,
    EffectAudit.append,EffectAudit.append]
  have rest : batches (ledger start.native.balances (steps l)) (inputs (.invoke x :: steps r)) =
      batches (ledger start.native.balances (steps l)) (inputs (steps r)) := by
    change batches _ (.invoke x :: inputs (steps r)) = _
    rcases failed with empty | deny
    · simp [batches,empty,Ledger.run]
    · simp [batches,deny]
  rw [rest]

/-- Review checked the rejected tag at its original signer cutoff. Removing
    that attempt from the projection preserves the scan, used transaction
    identifiers, remaining tickets and closing balances. -/
theorem rejected (h : Passed chain net env ins guard start last xs vs)
    (loc : xs = l ++ .invoke x false :: r) :
    (∀ k q, x.tag = some (k,q) →
      SignedHistory.Routed (TimedHistory.channel (MultiSigner.signer env.users k) (events (steps l)))
        x.inv.entry q) ∧
    events (steps xs) = events (steps (l ++ r)) ∧
    (∀ (α : Type) (f : α → Batch n → Option α) (s : α),
      scan f s (notices xs) = scan f s (notices (l ++ r))) ∧
    NoticeAudit.review chain net env ins guard start (l ++ r) vs = some last := by
  have split : steps xs = steps l ++ .invoke x :: steps r := by simp [loc,steps]
  refine ⟨h.timed _ _ _ split,by simp [loc,steps,events],?_,NoticeAudit.accepted.mpr (omitted h loc)⟩
  intro α f s
  rw [(NoticeTrace.rejected h.status loc).2.2]

end SoraSwap.NoticeEffects
