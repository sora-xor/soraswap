/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.NoticeTrace

/-!
An offline signer check for an ordered stream of committed asset calls.
Each success, including a call with no transfer, needs a fresh wire capture
and consumes one matching approval. A rejected attempt retains its signer
cutoff but cannot consume another request's reservation.
-/
namespace SoraSwap.NoticeAudit
open NoticeTrace (Entry steps notices consistent)
open MultiSigner (Call events ledger)
open PostedHistory (Batch batch)
open PrincipalCheckpoint (Checkpoint Payment)
open WireList (Capture project)
open RequestSigning.Projection (Network)
open SignerTimeline (Population)
open CanonicalRequest (Accepted signed)

variable {n : Nat} {p : Population} {env : SourceBatch.Inputs n}
  {ins : PrincipalAudit.Inputs p} {guard : SettlementPrivacy.Policy}
  {start last : Checkpoint n} {chain : UInt16} {net : Network}
  {xs l r : List (Entry p n)} {vs : List Capture} {x : Call n}
  {b : Batch n} {k : Nat} {q : Accepted}

def allowed (env : SourceBatch.Inputs n) (xs : List (Entry p n)) (b : Batch n) :=
  b.tag.any fun (i,req) =>
    (events (steps xs)).all (SpendAudit.protectedKey i) &&
    (events (steps xs)).all (SpendAudit.matchesRequest i req) &&
    decide (SourceBatch.predict env i req = some b.ops) &&
    (WriterBody.restore env.users i req).any fun ticket => decide (ticket.signature.root = b.name)

def review (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (ins : PrincipalAudit.Inputs p) (guard : SettlementPrivacy.Policy)
    (start : Checkpoint n) (xs : List (Entry p n)) (vs : List Capture) : Option (Checkpoint n) := do
  let calls := notices xs
  let all := steps xs
  if decide (env.network = net.bytes) && consistent start.native.balances xs &&
      SignerAudit.accept env.users all && SettlementPrivacy.accept guard ins (events all) &&
      (events all).all (PrincipalAudit.clean ins) && calls.all (allowed env xs) &&
      SharedCheck.check p.verification p.sha (SignerAudit.inputs all) calls then
    let used ← TransactionReceipt.admitReceipts chain net (project p) start.native.used calls vs
    let rest ← PrincipalLimits.run p.verification start.tickets calls
    return ⟨⟨ledger start.native.balances all,used⟩,rest⟩
  else none

structure Passed (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (ins : PrincipalAudit.Inputs p) (guard : SettlementPrivacy.Policy)
    (start last : Checkpoint n) (xs : List (Entry p n)) (vs : List Capture) : Prop where
  network : env.network = net.bytes
  status : consistent start.native.balances xs = true
  timed : MultiSigner.Timed env.users (steps xs)
  privacy : SettlementPrivacy.accept guard ins (events (steps xs)) = true
  clean : ∀ e ∈ events (steps xs), PrincipalAudit.clean ins e = true
  approvals : ∀ b ∈ notices xs, allowed env xs b = true
  shared : SharedCheck.Passed p.verification p.sha (SignerAudit.inputs (steps xs)) (notices xs)
  balances : last.native.balances = ledger start.native.balances (steps xs)
  reserved : TransactionReceipt.admitReceipts chain net (project p) start.native.used
    (notices xs) vs = some last.native.used
  limits : PrincipalLimits.run p.verification start.tickets (notices xs) = some last.tickets

theorem accepted : review chain net env ins guard start xs vs = some last ↔
    Passed chain net env ins guard start last xs vs := by
  simp only [review]
  split
  · rename_i ok
    simp only [Bool.and_eq_true,decide_eq_true_eq,SignerAudit.accept_iff,List.all_eq_true,
      SharedCheck.check_iff] at ok
    obtain ⟨⟨⟨⟨⟨⟨net,status⟩,timed⟩,privacy⟩,clean⟩,approved⟩,shared⟩ := ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
    constructor
    · rintro ⟨used,h,rest,k,rfl⟩
      exact ⟨net,status,timed,privacy,clean,approved,shared,rfl,h,k⟩
    · intro h
      exact ⟨_,h.reserved,_,h.limits,by rw [← h.balances]⟩
  · rename_i fail
    simp only [Bool.and_eq_true,decide_eq_true_eq,SignerAudit.accept_iff,List.all_eq_true,
      SharedCheck.check_iff] at fail
    exact ⟨fun h => (nomatch h),fun ok => (fail ⟨⟨⟨⟨⟨⟨ok.network,ok.status⟩,ok.timed⟩,ok.privacy⟩,
      ok.clean⟩,ok.approvals⟩,ok.shared⟩).elim⟩

theorem totals (h : Passed chain net env ins guard start last xs vs)
    (bucket : PrincipalLimits.Bucket n) :
    TicketLedger.spent bucket (notices xs) + TicketLedger.cap bucket last.tickets ≤
      TicketLedger.cap bucket start.tickets ∧
    last.native.used = start.native.used ++ vs.map (TransactionOnce.stamp PayloadHash.digest) ∧
    last.native.used.Nodup ∧ vs.length = (notices xs).length := by
  obtain ⟨wire,_,once⟩ := TransactionReceipt.accepted.mp h.reserved
  obtain ⟨saved,fresh⟩ := TransactionOnce.accepted.mp once
  exact ⟨TicketLedger.bounded h.limits bucket,saved,fresh,(WireList.length wire).symm⟩

theorem slot (loc : xs = l ++ .invoke x true :: r) :
    (notices xs)[(notices l).length]? = some (batch x) := by
  have eq : notices xs = notices l ++ batch x :: notices r := by simp [loc,notices]
  rw [eq,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem reserve (h : Passed chain net env ins guard start last xs vs)
    {index : Nat} (hit : (notices xs)[index]? = some b) :
    ∃ i v t, Payment chain net p start last vs index b i v t := by
  obtain ⟨wire,digests,once⟩ := TransactionReceipt.accepted.mp h.reserved
  obtain ⟨v,found,item⟩ := WireList.atIndex wire hit
  obtain ⟨i,q,tag,bytes,checked⟩ := WireList.item_iff.mp item
  obtain ⟨lines,account⟩ := TicketLedger.assign h.limits
  have member := List.mem_of_getElem? hit
  have line := member
  rw [← account.1] at line
  obtain ⟨⟨ticket,b'⟩,inLines,eq⟩ := List.mem_map.mp line
  change b' = b at eq
  subst b'
  obtain ⟨matched,bound⟩ := account.2.2 _ inLines
  change SharedCheck.request p.verification b = _ at matched
  rw [SharedCheck.request,tag,Option.map_some] at matched
  obtain ⟨key,request⟩ := Prod.mk.inj (Option.some.inj matched)
  change p.verification i = ticket.key at key
  change q = ticket.request at request
  subst q
  obtain ⟨c,j,req,_,row,mark,_,exactStamp,_⟩ := TransactionReceipt.verified h.reserved found
  cases Option.some.inj (row.symm.trans hit)
  cases Prod.mk.inj (Option.some.inj (mark.symm.trans tag)) |>.1
  have aligned := TransactionReceipt.exactDigest.mp digests v (List.mem_of_getElem? found)
  have stamp : TransactionOnce.stamp PayloadHash.digest v =
      (SignatureEncoding.encode ticket.key.val,DetachedSigning.Projection.digest p.blake v.frame.payload) :=
    by rw [← key]; exact exactStamp.trans (Prod.ext rfl aligned.symm)
  obtain ⟨saved,nd⟩ := TransactionOnce.accepted.mp once
  refine ⟨_,v,ticket,found,tag,key.symm,bytes,?_,?_,?_,?_,bound,?_⟩
  · rw [← key]; exact checked
  · rw [saved,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
      List.getElem?_map,found,Option.map_some,stamp]
  · rw [← stamp]
    rw [saved] at nd
    exact fun bad => (List.nodup_append.mp nd).2.2 _ bad _ (List.mem_map_of_mem
      (f := TransactionOnce.stamp PayloadHash.digest) (List.mem_of_getElem? found)) rfl
  · exact account.2.1.mem_iff.mpr (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) inLines))
  · intro other left same
    apply ((TicketLedger.remaining h.limits).mp left).2 b member
    rw [same,SharedCheck.request,tag,Option.map_some]
    exact matched

theorem sharedClear
    (guard : SharedCheck.Passed p.verification p.sha (SignerAudit.inputs (steps xs)) (notices xs))
    (mem : batch x ∈ notices xs) (tag : x.tag = some (k,q)) :
    SharedCheck.Clear (steps xs) k q := by
  have marked : (batch x).tag = some (k,q.val) := by simp [batch,tag]
  obtain ⟨clean,all⟩ := guard.details mem marked
  refine ⟨fun j eq leak => clean j (SharedCheck.leaked leak) eq,?_⟩
  intro j e seen eq same
  have good := all j _ _ (SharedCheck.released seen) eq same
  cases e with
  | browser d => exact ⟨d,rfl,good.2.symm⟩
  | other e => exact False.elim (Bool.false_ne_true good.1)

theorem cleared (h : Passed chain net env ins guard start last xs vs)
    (mem : batch x ∈ notices xs) (tag : x.tag = some (k,q)) :
    SharedCheck.Clear (steps xs) k q := by
  exact sharedClear h.shared mem tag

theorem sharedUnused
    (guard : SharedCheck.Passed p.verification p.sha (SignerAudit.inputs (steps xs)) (notices xs))
    (loc : xs = l ++ .invoke x true :: r) (tag : x.tag = some (k,q))
    (later : b ∈ notices r) {j : Nat} {req : CanonicalRequest.Request}
    (other : b.tag = some (j,req)) (aliasKey : p.verification j = p.verification k) :
    req ≠ q.val ∧ signed (p.sha j) req ≠ signed (p.sha k) q.val := by
  have requests := guard.requests
  have messages := guard.messages
  have eq : notices xs = notices l ++ batch x :: notices r := by simp [loc,notices]
  rw [eq,List.map_append,List.map_cons] at requests messages
  have first := (List.nodup_cons.mp ((List.sublist_append_right _ _).nodup requests)).1
  have second := (List.nodup_cons.mp ((List.sublist_append_right _ _).nodup messages)).1
  constructor
  · intro same
    exact first (List.mem_map.mpr ⟨b,later,by simp [SharedCheck.request,other,aliasKey,same,batch,tag]⟩)
  · intro same
    exact second (List.mem_map.mpr ⟨b,later,by simp [SharedCheck.message,other,aliasKey,same,batch,tag]⟩)

theorem no_reuse (h : Passed chain net env ins guard start last xs vs)
    (loc : xs = l ++ .invoke x true :: r) (tag : x.tag = some (k,q))
    (later : b ∈ notices r) {j : Nat} {req : CanonicalRequest.Request}
    (other : b.tag = some (j,req)) (aliasKey : p.verification j = p.verification k) :
    req ≠ q.val ∧ signed (p.sha j) req ≠ signed (p.sha k) q.val := by
  exact sharedUnused h.shared loc tag later other aliasKey

end SoraSwap.NoticeAudit
