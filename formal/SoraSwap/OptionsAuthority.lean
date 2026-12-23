/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsEnvelope

/-!
Authenticated oracle publications and asset calls share one ordered
receipt book. The product projection preserves balances at every cut.
The grant policy, external ID resolution and host observations are inputs.
-/
namespace SoraSwap.OptionsAuthority
open OptionsEnvelope (Event raw product captures payments authorized review publish)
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
  {start last : Checkpoint n} {xs l r : List (Event pop n m p)}
  {t : Ticket} {x : Call n} {a : Input m p} {v : Capture} {grant : Ticket → Bool}

theorem sameLedger (balances : Ledger.State n)
    (h : ∀ e ∈ xs, authorized env s.manager grant e = true) :
    ledger balances (steps (raw xs)) =
      ledger balances (steps (OptionsJourney.trace (product xs))) := by
  induction xs generalizing balances with
  | nil => rfl
  | cons e rest ih =>
    have tail := fun b => ih b (fun y mem => h y (List.mem_cons_of_mem _ mem))
    cases e with
    | observe => exact tail balances
    | reject x | commit x => exact tail (Ledger.commit x.inv.auth balances x.inv.ops)
    | oracle a t x v =>
      have one := h _ List.mem_cons_self
      simp only [authorized,Bool.and_eq_true,decide_eq_true_eq] at one
      have empty : Ledger.commit x.inv.auth balances x.inv.ops = balances := by
        rw [one.1.2.2.2.2]; rfl
      cases a <;> exact (congrArg (fun b => ledger b (steps (raw rest))) empty).trans (tail balances)

def changes (u w : Frame n m p) : Input m p → Prop
  | .mark a => ∃ mgr, OptionsMark.update u.manager u.book a = some mgr ∧
      w = ⟨mgr,{u.book with slot := a.now}⟩
  | .publish a => OptionsFinish.update u a = some w

theorem current {prior : Ledger.State n} (h : OptionsJourney.At sc s u prior)
    (valid : OptionsOracle.Valid env.network env.users env.resolve s.manager t a) :
    OptionsOracle.Valid env.network env.users env.resolve u.manager t a := by
  rw [h.fixed]
  cases a <;> exact ⟨valid.ticket,valid.identifier,valid.contract,valid.method,valid.signature,
    valid.address,valid.caller,valid.clock,valid.args⟩

structure Publication (env : SourceBatch.Inputs n) (ins : PrincipalAudit.Inputs pop)
    (guard : SettlementPrivacy.Policy) (start last : Checkpoint n) (xs l r : List (Event pop n m p))
    (sc : Ledger.Asset → Nat) (book : List (Approval n)) (s z : Frame n m p)
    (grant : Ticket → Bool) (a : Input m p) (t : Ticket) (x : Call n) (v : Capture) : Prop where
  authorized : grant t = true
  member : x.inv.entry ∈ env.model.entries
  entry : x.inv.entry.role = .entry ∧ x.inv.entry.mutable = true ∧ x.inv.entry.name = t.signature.root
  empty : x.inv.ops = []
  receipt : ∃ q, x.tag = some (t.key,q) ∧ q.val = t.request ∧
    NoticeWire.Delivery pop ins guard start.native.used last.native.used (raw xs) (raw l) (raw r)
      (captures xs) (ledger start.native.balances (steps (raw l))) t.key q v
  applied : ∃ u w, run sc (policy env book) s (product l) = some u ∧
    OptionsJourney.At sc s u (ledger start.native.balances (steps (raw l))) ∧
    OptionsOracle.Valid env.network env.users env.resolve u.manager t a ∧
    changes u w a ∧ run sc (policy env book) w (product r) = some z

structure Result (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (ins : PrincipalAudit.Inputs pop) (guard : SettlementPrivacy.Policy)
    (start last : Checkpoint n) (xs : List (Event pop n m p))
    (sc : Ledger.Asset → Nat) (book : List (Approval n)) (s z : Frame n m p)
    (grant : Ticket → Bool) : Prop where
  wire : NoticeWire.Passed chain net env ins guard start.native.balances start.native.used last.native.used
    (raw xs) (captures xs)
  saved : last.native.used = start.native.used ++ (captures xs).map (TransactionOnce.stamp PayloadHash.digest)
    ∧ last.native.used.Nodup
  balances : last.native.balances = ledger start.native.balances (steps (raw xs))
  asset : ∃ principal : Checkpoint n, principal.native.balances = last.native.balances ∧ principal.tickets = last.tickets ∧
    OptionsRecorded.Result chain net env ins guard start principal (product xs) (payments xs) sc book s z
  prefixes : ∀ l r, xs = l ++ r → ∃ u, run sc (policy env book) s (product l) = some u ∧
    OptionsJourney.At sc s u (ledger start.native.balances (steps (raw l)))
  publication : ∀ l a t x v r, xs = l ++ .oracle a t x v :: r →
    Publication env ins guard start last xs l r sc book s z grant a t x v
  user : ∀ l x v r, xs = l ++ .commit x v :: r →
    (payments xs)[(payments l).length]? = some v ∧
    ∃ k q out, x.tag = some (k,q) ∧ Ledger.run x.inv.auth (ledger start.native.balances (steps (raw l)))
      x.inv.ops = some out ∧ NoticeWire.Delivery pop ins guard start.native.used last.native.used
        (raw xs) (raw l) (raw r) (captures xs) out k q v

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
    Result chain net env ins guard start last xs sc book s z grant

theorem verified {entries : List AssetAccess.Entry} {table : List AssetPath.Rule}
    {fs : List AssetBinding.Function} (coverage : OptionsRecorded.Checked entries table fs) :
    Checked entries table fs := by
  intro n m p pop chain net env ins guard start last xs sc book s z grant ee te fe codec mapped initial pass
  obtain ⟨all,wire,principal,reviewed,same,tickets⟩ := OptionsEnvelope.accepted.mp pass
  have proof := coverage chain net env ins guard start principal (product xs) (payments xs) sc book s z
    ee te fe codec (OptionsEnvelope.mapped mapped) initial reviewed
  have pre : ∀ l r, xs = l ++ r → ∃ u, run sc (policy env book) s (product l) = some u ∧
      OptionsJourney.At sc s u (ledger start.native.balances (steps (raw l))) := by
    intro l r loc
    obtain ⟨u,mid,run,atU,subset⟩ := proof.prefixes (product l) (product r) (by simp [loc,product])
    have accepted : ∀ e ∈ l, authorized env s.manager grant e = true :=
      fun e hit => all e (by rw [loc]; exact List.mem_append_left _ hit)
    rw [sameLedger _ accepted,← subset.audit.balances]
    exact ⟨u,run,atU⟩
  refine ⟨wire,TransactionOnce.accepted.mp (TransactionReceipt.accepted.mp wire.reserved).2.2,
    same.symm.trans (proof.coverage.audit.balances.trans (sameLedger _ all).symm),
    ⟨principal,same,tickets,proof⟩,pre,?_,?_⟩
  · intro l a t x v r loc
    obtain ⟨permission,valid,role,active,name,empty,receipt⟩ := OptionsEnvelope.caller pass codec loc
    obtain ⟨place,_,split⟩ := OptionsEnvelope.oracleSlot loc
    have member : x.inv.entry ∈ env.model.entries := by
      rw [ee]
      apply (mapped x.inv _).1
      rw [place,show steps (raw l ++ .invoke x true :: raw r) =
        steps (raw l) ++ .invoke x :: steps (raw r) by simp [steps],invocations,List.filterMap_append]
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨u,w,head,one,rest⟩ := OptionsJourney.occurrence proof.product split
    obtain ⟨before,prior,atU⟩ := pre _ _ loc
    cases Option.some.inj (prior.symm.trans head)
    refine ⟨permission,member,⟨role,active,name⟩,empty,receipt,_,w,head,atU,
      current atU valid,?_,rest⟩
    cases a with
    | publish => exact one
    | mark =>
      obtain ⟨mgr,ok,rfl⟩ := Option.map_eq_some_iff.mp one
      exact ⟨mgr,ok,rfl⟩
  intro l x v r loc
  obtain ⟨place,slot,captured⟩ := OptionsEnvelope.userSlot loc
  have one := wire.released _ (List.mem_of_getElem? (NoticeAudit.slot place))
  cases tag : x.tag with
  | none => simp [NoticeWire.bound,PostedHistory.batch,tag] at one
  | some key =>
    obtain ⟨k,q⟩ := key
    obtain ⟨out,paid,sent⟩ := NoticeWire.delivered wire codec place tag slot
    exact ⟨captured,k,q,out,rfl,paid,sent⟩

/-- Recover the signed call at any price input in the product proof,
    including a mark or final selected inside an exercise interval. -/
theorem Result.atPrice (h : Result chain net env ins guard start last xs sc book s z grant)
    {pre post : List (OptionsJourney.Event pop n m p)}
    (loc : product xs = pre ++ publish a :: post) :
    ∃ l t x v r, xs = l ++ .oracle a t x v :: r ∧ product l = pre ∧ product r = post ∧
      Publication env ins guard start last xs l r sc book s z grant a t x v := by
  unfold product at loc
  obtain ⟨l,tail,rfl,left,right⟩ := List.map_eq_append_iff.mp loc
  obtain ⟨e,r,rfl,head,rest⟩ := List.map_eq_cons_iff.mp right
  cases e with
  | oracle b t x v =>
    have eq : b = a := by
      cases b <;> cases a <;> simp [publish] at head <;> rw [head]
    subst b
    exact ⟨l,t,x,v,r,rfl,left,rest,h.publication _ _ _ _ _ _ rfl⟩
  | _ => cases a <;> simp [publish] at head

/-- Only the combined checkpoint may serve as the predecessor here. -/
theorem Result.later {next : Checkpoint n} {ys : List (Event pop n m p)}
    {other : WireList.Capture} (h : Result chain net env ins guard start last xs sc book s u grant)
    (later : Result chain net env ins guard last next ys sc book u z grant)
    (first : v ∈ captures xs) (second : other ∈ captures ys) :
    TransactionOnce.stamp PayloadHash.digest v ≠ TransactionOnce.stamp PayloadHash.digest other := by
  obtain ⟨saved,_⟩ := h.saved
  have fresh := (TransactionOnce.seen (TransactionReceipt.accepted.mp later.wire.reserved).2.2).2.2
  intro eq
  apply fresh other second
  rw [saved,← eq]
  exact List.mem_append_right _ (List.mem_map_of_mem first)

end SoraSwap.OptionsAuthority
