/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsAuthority
import SoraSwap.NoticeWirePrefix

/-!
Checkpoints for the mixed user and oracle trace. The receipt suffix
continues with the full stamp list, including every oracle publication.
Only user commits consume the spending approvals. Signer evidence may
start before the checkpoint and is kept in the complete history.
-/
namespace SoraSwap.OptionsCheckpoint
open OptionsEnvelope (Event raw product captures payments authorized review)
open OptionsOracle (Input)
open OptionsStream (Frame)
open OptionsPrivacy (policy)
open OptionsJourney (run)
open MultiSigner (Call ledger invocations)
open SignerTimeline (Population)
open NoticeTrace (steps notices)
open AssetIntent (Ticket)
open AssetPermit (Approval)
open WireList (Capture)
open PrincipalCheckpoint (Checkpoint)
open RequestSigning.Projection (Network)

variable {n m p : Nat} {pop : Population} {env : SourceBatch.Inputs n}
  {book : List (Approval n)} {sc : Ledger.Asset → Nat}
  {s u w z : Frame n m p} {chain : UInt16} {net : Network}
  {ins : PrincipalAudit.Inputs pop} {guard : SettlementPrivacy.Policy}
  {start mid last : Checkpoint n} {xs l r : List (Event pop n m p)}
  {t : Ticket} {x : Call n} {a : Input m p} {v : Capture} {grant : Ticket → Bool}

def spending (xs : List (Event pop n m p)) := notices (OptionsJourney.trace (product xs))

theorem positions (xs : List (Event pop n m p)) :
    (spending xs).length = (payments xs).length := by
  induction xs with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | oracle a => cases a <;> exact ih
    | commit => exact congrArg Nat.succ ih
    | _ => exact ih

theorem receiptSplit (loc : xs = l ++ r) :
    (captures xs).take (notices (raw l)).length = captures l ∧
    (captures xs).drop (notices (raw l)).length = captures r ∧
    (payments xs).take (spending l).length = payments l := by
  rw [OptionsEnvelope.length,positions]
  simp [loc,captures,payments]

theorem rawSplit (loc : xs = l ++ r) : raw xs = raw l ++ raw r := by simp [loc,raw]

theorem assetSplit (loc : xs = l ++ r) :
    OptionsJourney.trace (product xs) =
      OptionsJourney.trace (product l) ++ OptionsJourney.trace (product r) := by
  simp [loc,OptionsJourney.trace,product]

structure Suffix (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (mid last : Checkpoint n) (r : List (Event pop n m p)) (sc : Ledger.Asset → Nat)
    (book : List (Approval n)) (u z : Frame n m p) : Prop where
  status : NoticeTrace.consistent mid.native.balances (raw r) = true
  balance : last.native.balances = ledger mid.native.balances (steps (raw r))
  product : run sc (policy env book) u (product r) = some z
  receipts : TransactionReceipt.admitReceipts chain net (WireList.project pop)
    mid.native.used (notices (raw r)) (captures r) = some last.native.used
  tickets : PrincipalLimits.run pop.verification mid.tickets (spending r) = some last.tickets

theorem cut (h : review chain net env ins guard start xs sc book s grant = some (last,z))
    (loc : xs = l ++ r) :
    ∃ mid u, review chain net env ins guard start l sc book s grant = some (mid,u) ∧
      Suffix chain net env mid last r sc book u z := by
  obtain ⟨all,wire,principal,reviewed,same,tickets⟩ := OptionsEnvelope.accepted.mp h
  obtain ⟨paid,ran⟩ := OptionsRecorded.passes.mp reviewed
  have audit := NoticeAudit.accepted.mp paid
  obtain ⟨u,head,tail⟩ := OptionsJourney.cut ran (show product xs = product l ++ product r by
    simp [loc,product])
  obtain ⟨front,back,users⟩ := receiptSplit loc
  obtain ⟨used,first,rest⟩ := NoticeWirePrefix.cut wire (rawSplit loc)
  rw [front] at first
  rw [back] at rest
  obtain ⟨part,pre,_,later⟩ := NoticePrefix.cut audit (assetSplit loc)
  unfold spending at users
  rw [users] at pre
  have allowed : ∀ e ∈ l, authorized env s.manager grant e = true :=
    fun e hit => all e (by rw [loc]; exact List.mem_append_left _ hit)
  have balances := pre.balances.trans (OptionsAuthority.sameLedger _ allowed).symm
  have final := same.symm.trans (audit.balances.trans (OptionsAuthority.sameLedger _ all).symm)
  have status := wire.status
  rw [rawSplit loc,NoticeTrace.append,Bool.and_eq_true,← balances] at status
  rw [rawSplit loc,show steps (raw l ++ raw r) = steps (raw l) ++ steps (raw r)
    from List.map_append,SharedSeries.ledger_append,← balances] at final
  rw [tickets] at later
  refine ⟨⟨⟨part.native.balances,used⟩,part.tickets⟩,u,OptionsEnvelope.accepted.mpr
    ⟨allowed,first,part,OptionsRecorded.passes.mpr ⟨NoticeAudit.accepted.mpr pre,head⟩,rfl,rfl⟩,
    status.2,final,tail,rest,later⟩

theorem Suffix.ledgerSafe (h : Suffix chain net env mid last r sc book u z)
    (backed : Ledger.Backed mid.native.balances) : Ledger.Backed last.native.balances := by
  rw [h.balance]
  exact AssetTrace.backed backed _

theorem Suffix.totals (h : Suffix chain net env mid last r sc book u z) :
    last.native.used = mid.native.used ++ (captures r).map (TransactionOnce.stamp PayloadHash.digest) ∧
    last.native.used.Nodup ∧
    last.tickets = mid.tickets.filter (TicketLedger.available pop.verification (spending r)) ∧
    ∀ bucket, TicketLedger.spent bucket (spending r) + TicketLedger.cap bucket last.tickets ≤
      TicketLedger.cap bucket mid.tickets := by
  obtain ⟨saved,fresh⟩ := TransactionOnce.accepted.mp (TransactionReceipt.accepted.mp h.receipts).2.2
  exact ⟨saved,fresh,TicketLedger.stable h.tickets,TicketLedger.bounded h.tickets⟩

/-- For fixed attempts and product inputs, changing only the capture
    evidence cannot change the checkpoint or the factory state. -/
theorem deterministic {ys : List (Event pop n m p)}
    (first : review chain net env ins guard start xs sc book s grant = some (mid,u))
    (second : review chain net env ins guard start ys sc book s grant = some (last,z))
    (same : raw xs = raw ys) (priced : product xs = product ys) : mid = last ∧ u = z := by
  obtain ⟨_,wire,a,pa,ba,ta⟩ := OptionsEnvelope.accepted.mp first
  obtain ⟨_,other,b,pb,bb,tb⟩ := OptionsEnvelope.accepted.mp second
  obtain ⟨left,run⟩ := OptionsRecorded.passes.mp pa
  obtain ⟨right,finish⟩ := OptionsRecorded.passes.mp pb
  rw [priced] at left run
  have eq := NoticePrefix.deterministic (NoticeAudit.accepted.mp left) (NoticeAudit.accepted.mp right)
  subst b
  have saved := wire.reserved
  rw [same] at saved
  have used := TransactionBatch.deterministic saved other.reserved
  have balances := ba.symm.trans bb
  have tickets := ta.symm.trans tb
  obtain ⟨⟨_,_⟩,_⟩ := mid
  obtain ⟨⟨_,_⟩,_⟩ := last
  exact ⟨by simp only at balances used tickets; rw [balances,used,tickets],
    Option.some.inj (run.symm.trans finish)⟩

theorem Suffix.rejected (h : Suffix chain net env mid last
    ([.reject x] : List (Event pop n m p)) sc book u z) :
    last = mid ∧ z = u := by
  obtain ⟨saved,_,tickets,_⟩ := h.totals
  have used : last.native.used = mid.native.used := by simpa [captures] using saved
  have untouched : last.tickets = mid.tickets := by
    exact tickets.trans (List.filter_eq_self.mpr fun _ _ => rfl)
  have balance : last.native.balances = mid.native.balances :=
    h.balance.trans (NoticeTrace.rejected h.status
      (show raw ([.reject x] : List (Event pop n m p)) = [] ++ .invoke x false :: [] from rfl)).2.1
  have result : some u = some z := h.product
  obtain ⟨⟨_,_⟩,_⟩ := mid
  obtain ⟨⟨_,_⟩,_⟩ := last
  exact ⟨by simp only at balance used untouched; rw [balance,used,untouched],Option.some.inj result.symm⟩

/-- A rejected attempt is still checked at its own signer cutoff.
    Stopping just before it yields the same checkpoint as stopping after it. -/
theorem rollback (h : review chain net env ins guard start xs sc book s grant = some (last,z))
    (loc : xs = l ++ .reject x :: r) :
    review chain net env ins guard start (l ++ [.reject x]) sc book s grant =
      review chain net env ins guard start l sc book s grant := by
  obtain ⟨a,u,pre,_⟩ := cut h (show xs = (l ++ [.reject x]) ++ r by simp [loc])
  obtain ⟨b,w,first,tail⟩ := cut pre (show l ++ [.reject x] = l ++ [.reject x] from rfl)
  obtain ⟨rfl,rfl⟩ := tail.rejected
  rw [pre,first]

theorem Suffix.oracle (h : Suffix chain net env mid last
    ([.oracle a t x v] : List (Event pop n m p)) sc book u z) (empty : x.inv.ops = []) :
    last.native.balances = mid.native.balances ∧ last.tickets = mid.tickets ∧
    last.native.used = mid.native.used ++ [TransactionOnce.stamp PayloadHash.digest v] ∧
    TransactionOnce.stamp PayloadHash.digest v ∉ mid.native.used := by
  obtain ⟨saved,_,tickets,_⟩ := h.totals
  have fresh := (TransactionOnce.seen (TransactionReceipt.accepted.mp h.receipts).2.2).2.2
  have zero : spending ([.oracle a t x v] : List (Event pop n m p)) = [] := by cases a <;> rfl
  rw [zero] at tickets
  refine ⟨h.balance.trans ?_,?_,saved,fresh v List.mem_cons_self⟩
  · change Ledger.commit x.inv.auth mid.native.balances x.inv.ops = mid.native.balances
    rw [empty]; rfl
  · exact tickets.trans (List.filter_eq_self.mpr fun _ _ => rfl)

structure Split (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (ins : PrincipalAudit.Inputs pop) (guard : SettlementPrivacy.Policy)
    (start last : Checkpoint n) (l r : List (Event pop n m p))
    (sc : Ledger.Asset → Nat) (book : List (Approval n)) (s z : Frame n m p)
    (grant : Ticket → Bool) : Prop where
  checkpoint : ∃ mid u, review chain net env ins guard start l sc book s grant = some (mid,u) ∧
    OptionsAuthority.Result chain net env ins guard start mid l sc book s u grant ∧
    Suffix chain net env mid last r sc book u z
  retained : ∀ v ∈ captures l, TransactionOnce.stamp PayloadHash.digest v ∈ last.native.used ∧
    ∀ y ∈ captures r, TransactionOnce.stamp PayloadHash.digest v ≠
      TransactionOnce.stamp PayloadHash.digest y ∧ v.body ≠ y.body
  unique : ∀ b ∈ notices (raw l), ∀ y ∈ notices (raw r),
    SharedCheck.request pop.verification b ≠ SharedCheck.request pop.verification y ∧
    SharedCheck.message pop.verification pop.sha b ≠ SharedCheck.message pop.verification pop.sha y

def Checked (entries : List AssetAccess.Entry) (table : List AssetPath.Rule)
    (fs : List AssetBinding.Function) : Prop :=
  ∀ {n m p : Nat} {pop : Population} (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (ins : PrincipalAudit.Inputs pop) (guard : SettlementPrivacy.Policy) (start last : Checkpoint n)
    (xs : List (Event pop n m p)) (sc : Ledger.Asset → Nat)
    (book : List (Approval n)) (s z : Frame n m p) (grant : Ticket → Bool),
    env.model.entries = entries → env.model.table = table → env.model.functions = fs →
    (∀ k, pop.fields k = BodyCodec.decode) → AssetTrace.Mapped entries (invocations (steps (raw xs))) →
    OptionsStream.At sc s s start.native.balances →
    review chain net env ins guard start xs sc book s grant = some (last,z) →
    OptionsAuthority.Result chain net env ins guard start last xs sc book s z grant ∧
    ∀ l r, xs = l ++ r → Split chain net env ins guard start last l r sc book s z grant

theorem verified {entries : List AssetAccess.Entry} {table : List AssetPath.Rule}
    {fs : List AssetBinding.Function} (coverage : OptionsAuthority.Checked entries table fs) :
    Checked entries table fs := by
  intro n m p pop chain net env ins guard start last xs sc book s z grant ee te fe codec mapped initial pass
  have result := coverage chain net env ins guard start last xs sc book s z grant ee te fe codec mapped initial pass
  refine ⟨result,?_⟩
  intro l r loc
  obtain ⟨mid,u,first,tail⟩ := cut pass loc
  have place := rawSplit loc
  have prior : AssetTrace.Mapped entries (invocations (steps (raw l))) := by
    intro i hit
    apply mapped i
    rw [place,show steps (raw l ++ raw r) = steps (raw l) ++ steps (raw r) from List.map_append,
      invocations,List.filterMap_append]
    exact List.mem_append_left _ hit
  have pre := coverage chain net env ins guard start mid l sc book s u grant ee te fe codec prior initial first
  refine ⟨⟨mid,u,first,pre,tail⟩,?_,fun _ seen => NoticeWirePrefix.apart result.wire place seen⟩
  intro v seen
  obtain ⟨front,back,_⟩ := receiptSplit loc
  rw [← front] at seen
  rw [← back]
  exact NoticeWirePrefix.retained result.wire place seen

end SoraSwap.OptionsCheckpoint
