/- SPDX-License-Identifier: Apache-2.0 -/
import C10WriterChannels
import SoraSwap.CodeC10VaultPrivacy

/-! Compose the authenticated vault step with the principal journal
and the original per-invocation approval, memory policy and codec. -/
namespace VaultHistory
open SoraSwap
open NativeC10WriterHistory (Linked Published)
open NativeC10WriterStream (Secured)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store)
open NativePosting (Tagged)
open MultiSigner (Step events ledger)
open PostedHistory (Batch)
open CodeC10Privacy (Packet Channel)
open SignerTimeline (Population)
open SigningFiles (Bytes)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open WriterCredentials (outputs Confidential)
set_option Elab.async false
open VaultBatch (Registry Notice Ready)
open CodeC10VaultBook (Names)
open CodeC10VaultAudit (Frame Evidence Entry trusted)
open CodeVaultDirectory (Directory Later)
open NativeC10Stream (Receipt)
open NativeC10ReceiptOutput (Released)
open MultiSigner (Call)
open PostedHistory (batch)

variable {n : Nat} {enc : Encoding} {chain : UInt16} {layout : Layout n} {protect : Users}
  {strict : Bool} {network : Bytes} {p : Population} {w endStore : Store} {steps : List (Step p n)}
  {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet} {rows : List Row}
  {forms : Codecs} {secrets : Credentials} {raw : Bytes} {idle : List Nat}
  {texts : List String} {order : List (Option Channel)}
variable {m v : Nat} {names : Names n v} {c : Registry n m v}
    {s t z : Directory n m v} {db : StatePoint.Store} {fs : List Frame}
    {rs : List (Notice n m v)} {r : Notice n m v}
    {root : StateRoot.Word} {es : List Evidence}

def read (names : Names n v) (c : Registry n m v) (s : Directory n m v)
    (b : Batch n) (a : Row) (root : StateRoot.Word) (e : Evidence) := do
  let d ← NativeC10DlmmRead.policy n a
  guard (a.call.1.source.name = b.name ∧ a.call.1.image.file.owner = CodeC10VaultBook.owner)
  CodeC10VaultAudit.inspect names c s a.codec d b root e

def replay (names : Names n v) (c : Registry n m v) (s : Directory n m v)
    (root : StateRoot.Word) :
    List (Batch n) → List Row → List Evidence →
    Option (Directory n m v × List (Notice n m v))
  | [],[],[] => some (s,[])
  | b :: bs,a :: rows,e :: es => do
    let (t,r) ← read names c s b a root e
    let (z,rs) ← replay names c t e.root bs rows es
    return (z,r :: rs)
  | _,_,_ => none

structure Match (names : Names n v) (c : Registry n m v) (s t : Directory n m v)
    (db : StatePoint.Store) (b : Batch n) (a : Row) (f : Frame) (r : Notice n m v) : Prop where
  root : a.call.1.source.name = r.ticket.signature.root
  owner : a.call.1.image.file.owner = CodeC10VaultBook.owner
  active : b.ops ≠ []
  receipt : ∃ tr, Receipt a tr r.ticket
  settled : ∃ d x, NativeC10DlmmRead.policy n a = some d ∧ b = batch x ∧
    Entry names c s t db f a.codec d x r

inductive Audit (names : Names n v) (c : Registry n m v) :
    Directory n m v → StatePoint.Store → List (Batch n) → List Row → List Frame →
    List (Notice n m v) → Directory n m v → Prop where
  | nil {s : Directory n m v} {db : StatePoint.Store} (ready : Ready c s) :
      Audit names c s db [] [] [] [] s
  | cons {s t z : Directory n m v} {db : StatePoint.Store} {b : Batch n} {a : Row}
      {f : Frame} {r : Notice n m v} {bs : List (Batch n)} {rows : List Row} {fs : List Frame}
      {rs : List (Notice n m v)}
      (first : Match names c s t db b a f r) (rest : Audit names c t f.db bs rows fs rs z) :
      Audit names c s db (b :: bs) (a :: rows) (f :: fs) (r :: rs) z

theorem audited {initial : Ledger.State n}
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain layout protect
      strict network p initial w endStore steps ts bs ps rows)
    (ready : Ready c s) (start : s.ledger = initial) (trust : trusted db fs)
    (ok : replay names c s (StatePoint.commitment db) bs rows (fs.map Frame.data) = some (z,rs)) :
    Audit names c s db bs rows fs rs z ∧ z.ledger = ledger initial steps := by
  induction history generalizing s db fs rs with
  | nil =>
    cases fs with
    | nil =>
      simp only [List.map_nil,replay,Option.some.injEq,Prod.mk.injEq] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨.nil ready,start⟩
    | cons => contradiction
  | @cons ctx hist states i limit d w v last run xs tr caps ids lit cs rows' log call a req
      tail rest bs ps rows profile pair plan hub raw fuel record net released state more ih =>
    cases fs with
    | nil => contradiction
    | cons f fs =>
      simp only [List.map_cons,replay,bind,Option.bind_eq_some_iff,Prod.exists,pure,
        Option.some.injEq,Prod.mk.injEq] at ok
      obtain ⟨u,r,first,_,_,continuation,rfl,rfl⟩ := ok
      simp only [read,bind,Option.bind_eq_some_iff,guard,pure,ite_eq_left_iff,
        show (failure : Option Unit) = none from rfl,reduceCtorEq,imp_false,Decidable.not_not] at first
      obtain ⟨policy,matched,_,⟨root,owner⟩,check⟩ := first
      have same : run.d = policy := by simpa [NativeC10DlmmRead.policy] using matched
      subst policy
      have evidence := record.receipt.browser
      have ran := evidence.executed
      rw [← start] at ran
      obtain ⟨entry,closed⟩ := CodeC10VaultAudit.accepted ready trust.1 ran check
      rw [start] at closed
      obtain ⟨audit,close⟩ := ih entry.paid.after closed trust.2 continuation
      obtain ⟨approval,found,ticket,_⟩ := entry.paid.assigned
      cases Option.some.inj (found.symm.trans evidence.approved)
      have wit : Released profile chain pair run tr plan r.ticket raw := ticket ▸ released
      have active : call.inv.ops ≠ [] := evidence.operations ▸ evidence.nonempty
      rw [SharedSeries.ledger_append]
      exact ⟨.cons ⟨root.trans entry.paid.approved.2.1.symm,owner,active,⟨tr,wit⟩,
        run.d,call,matched,rfl,entry⟩ audit,close⟩

theorem counts (ok : replay names c s root bs rows es = some (z,rs)) :
    bs.length = rs.length ∧ rows.length = rs.length ∧ es.length = rs.length := by
  induction bs generalizing s root rows es rs with
  | nil =>
    cases rows <;> cases es <;> try contradiction
    cases Option.some.inj ok
    exact ⟨rfl,rfl,rfl⟩
  | cons b bs ih =>
    cases rows <;> cases es <;> try contradiction
    simp only [replay,bind,Option.bind_eq_some_iff,Prod.exists,pure,
      Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨_,_,_,_,_,rest,rfl,rfl⟩ := ok
    obtain ⟨one,two,three⟩ := ih rest
    simp [one,two,three]

theorem later (ok : Audit names c s db bs rows fs rs z) :
    Ready c s ∧ Ready c z ∧ Later c.cfg s z ∧
    FundingJournal.Journal s.ledger z.ledger (bs.flatMap Batch.ops) := by
  suffices aux : Ready c s ∧ Ready c z ∧ (∀ start, Later c.cfg start s → Later c.cfg start z) ∧
      FundingJournal.Journal s.ledger z.ledger (bs.flatMap Batch.ops) from
    ⟨aux.1,aux.2.1,aux.2.2.1 s (.refl s),aux.2.2.2⟩
  induction ok with
  | nil ready => exact ⟨ready,ready,fun _ prior => prior,FundingJournal.empty _⟩
  | cons head tail ih =>
    obtain ⟨_,_,_,rfl,entry⟩ := head.settled
    exact ⟨entry.paid.prior,ih.2.1,fun start h => ih.2.2.1 start (entry.paid.later h),
      FundingJournal.append (FundingJournal.executed entry.paid.ledger) ih.2.2.2⟩

theorem indexed (ok : Audit names c s db bs rows fs rs z)
    {i : Nat} (hit : rs[i]? = some r) :
    ∃ t u w b a f, bs[i]? = some b ∧ rows[i]? = some a ∧ fs[i]? = some f ∧
      (db :: fs.map Frame.db)[i]? = some w ∧
      Audit names c s db (bs.take i) (rows.take i) (fs.take i) (rs.take i) t ∧
      Match names c t u w b a f r ∧
      Audit names c u f.db (bs.drop (i+1)) (rows.drop (i+1)) (fs.drop (i+1)) (rs.drop (i+1)) z := by
  induction ok generalizing i with
  | nil => simp at hit
  | @cons s t z db b a f x bs rows fs rs first rest ih =>
    cases i with
    | zero =>
      cases Option.some.inj hit
      exact ⟨s,t,db,b,a,f,rfl,rfl,rfl,rfl,.nil (later (.cons first rest)).1,first,rest⟩
    | succ j =>
      obtain ⟨y,v,w,g,ar,e,atBatch,atRow,atFrame,atRoot,pre,there,post⟩ := ih hit
      exact ⟨y,v,w,g,ar,e,atBatch,atRow,atFrame,atRoot,.cons first pre,there,post⟩

/-- No later claim or request can reuse a paid name, even after
switching to another vault, policy or signer. -/
def retired (c : Registry n m v) (s : Directory n m v) (i : Fin m) :=
  ∀ u, Later c.cfg s u → ∀ grant j who q,
    CodeVaultDirectory.execute c.cfg grant u j who (.claim i) = none ∧
    CodeVaultDirectory.execute c.cfg grant u j who (.request i q) = none

theorem noReuse {i : Fin m} (ok : Audit names c s db bs rows fs rs z)
    (closed : retired c s i) (member : r ∈ rs) :
    r.op ≠ .claim i ∧ ∀ q, r.op ≠ .request i q := by
  suffices aux : ∀ y, Later c.cfg y s → retired c y i →
      r.op ≠ .claim i ∧ ∀ q, r.op ≠ .request i q from aux s (.refl s) closed
  clear closed
  induction ok with
  | nil => contradiction
  | @cons s t z db b a f first bs rows fs rs head tail ih =>
    intro y prior deny
    obtain ⟨d,x,_,_,entry⟩ := head.settled
    rcases List.mem_cons.mp member with rfl | more
    · have blocked := deny _ (prior.advance r.height entry.paid.height.1)
        x.inv.auth r.vault r.actor
      have run := entry.paid.run
      constructor
      · intro same
        rw [same,(blocked 0).1] at run
        contradiction
      · intro q same
        rw [same,(blocked q).2] at run
        contradiction
    · exact ih more y (entry.paid.later prior) deny

theorem finality {i : Fin m} {j : Nat} (ok : Audit names c s db bs rows fs rs z)
    (atClaim : rs[j]? = some r) (claim : r.op = .claim i) :
    ∀ next ∈ rs.drop (j+1), next.op ≠ .claim i ∧ ∀ q, next.op ≠ .request i q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,head,tail⟩ := indexed ok atClaim
  obtain ⟨_,_,_,_,entry⟩ := head.settled
  exact fun _ mem => noReuse tail (fun _ later => entry.paid.final claim later) mem

/-- A request at a unique batch position for this ID. The projected
three-writer history preserves each vault's configured delay. -/
def Burn (c : Registry n m v) (s : Directory n m v) (bs : List (Batch n))
    (rs : List (Notice n m v)) (i : Fin m) (vault : Fin v) (actor : Fin n)
    (q due k : Nat) : Prop :=
  ∃ w b, rs[k]? = some w ∧ bs[k]? = some b ∧
    w.op = .request i q ∧ w.vault = vault ∧ w.actor = actor ∧
    w.ticket.args.lookup "request_id" = some (c.request i) ∧
    w.height + (s.totals vault).delay = due ∧
    b.ops = [⟨(c.cfg vault).share,.burn actor q⟩] ∧
    ∀ j u amount, rs[j]? = some u → u.op = .request i amount → j = k

private theorem unchanged {b : Batch n} {a : Row} {f : Frame} {i : Fin m}
    (head : Match names c s t db b a f r) (other : ∀ q, r.op ≠ .request i q) :
    t.rows i = s.rows i := by
  obtain ⟨_,_,_,_,entry⟩ := head.settled
  obtain ⟨_,record,_,_,installed⟩ := CodeVaultDirectory.correspondence.mp entry.paid.run
  rw [installed]
  generalize r.op = op at record other
  generalize r.event = e at record ⊢
  cases record with
  | deposit => rfl
  | claim => rfl
  | request j q =>
    have diff : i ≠ j := fun eq => other q (by rw [eq])
    exact ite_eq_right diff

private theorem stable {b : Batch n} {a : Row} {f : Frame}
    (head : Match names c s t db b a f r) (vault : Fin v) :
    (t.totals vault).delay = (s.totals vault).delay := by
  obtain ⟨_,_,_,_,entry⟩ := head.settled
  by_cases same : vault = r.vault
  · subst vault; exact entry.economics.delay
  · exact congrArg Vault.State.delay (entry.paid.other vault same)

/-- Every occupied row at the end was either present throughout,
or created by exactly one burn in the audited sequence. -/
theorem rowSource {i : Fin m} {vault : Fin v} {actor : Fin n} {q due : Nat}
    (ok : Audit names c s db bs rows fs rs z)
    (found : z.rows i = some (vault,⟨actor,q,due⟩)) :
    (s.rows i = some (vault,⟨actor,q,due⟩) ∧ ∀ u ∈ rs, ∀ amount, u.op ≠ .request i amount) ∨
    (s.rows i = none ∧ ∃ k, Burn c s bs rs i vault actor q due k) := by
  induction ok with
  | nil => exact .inl ⟨found,by simp⟩
  | @cons s t z db b a f first bs rows fs rs head tail ih =>
    obtain ⟨_,x,_,rfl,entry⟩ := head.settled
    rcases ih found with ⟨now,others⟩ | ⟨unused,k,w,h,hit,posted,burn,owner,who,id,dueAt,paid,only⟩
    · by_cases opened : ∃ p, first.op = .request i p
      · obtain ⟨p,op⟩ := opened
        obtain ⟨vacant,written,_,_,_,debit,_⟩ := CodeC10VaultAudit.request entry op
        have same := Option.some.inj (written.symm.trans now)
        simp only [Prod.mk.injEq,Vault.Request.mk.injEq] at same
        obtain ⟨rfl,rfl,rfl,rfl⟩ := same
        refine .inr ⟨vacant,0,first,PostedHistory.batch x,rfl,rfl,op,rfl,rfl,?_,?_,debit,?_⟩
        · have fields := entry.paid.approved.2.2.2.2
          rw [op] at fields
          generalize first.route = route at fields
          cases route <;> simp only [VaultPosted.Fields] at fields
          exact fields.2.1.1
        · rw [entry.time]
        · rintro (_|j) u amount atRow call
          · rfl
          · exact (others u (List.mem_of_getElem? (List.getElem?_cons_succ ▸ atRow)) amount call).elim
      · have notHere : ∀ p, first.op ≠ .request i p := fun p op => opened ⟨p,op⟩
        exact .inl ⟨(unchanged head notHere).symm.trans now,
          fun u h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ notHere) (others u)⟩
    · have notHere : ∀ p, first.op ≠ .request i p := by
        intro p op
        have now := (CodeC10VaultAudit.request entry op).2.1
        rw [unused] at now
        contradiction
      refine .inr ⟨(unchanged head notHere).symm.trans unused,k+1,w,h,hit,posted,burn,owner,who,id,
        by rw [← stable head vault]; exact dueAt,paid,?_⟩
      rintro (_|j) u amount atRow call
      · cases Option.some.inj atRow
        exact (notHere amount call).elim
      · exact congrArg Nat.succ (only j u amount atRow call)

private theorem preserved {i : Fin m} {vault : Fin v} {req : Vault.Request n}
    (ok : Audit names c s db bs rows fs rs z)
    (row : s.rows i = some (vault,req)) :
    z.rows i = some (vault,req) ∧ (s.status i = .paid → z.status i = .paid) := by
  obtain ⟨ready,_,steps,_⟩ := later ok
  obtain ⟨_,atIndex,_⟩ := (CodeVaultDirectory.unique ready.1
    (CodeVaultDirectory.located.mpr row)).1
  exact (steps.saved ready.1 row atIndex).2.2

/-- Each payout spends either an unpaid opening request or the unique
earlier burn for the same signed name, vault, beneficiary and quantity.
The recorded deadline applies even if a later policy differs. -/
theorem provenance {i : Fin m} {j : Nat} (ok : Audit names c s db bs rows fs rs z)
    (atClaim : rs[j]? = some r) (claim : r.op = .claim i) :
    ∃ q due b, 0 < q ∧ due ≤ r.height ∧ r.ticket.args.lookup "request_id" = some (c.request i) ∧
      bs[j]? = some b ∧
      b.ops = [⟨(c.cfg r.vault).underlying,.transfer (c.cfg r.vault).custody r.actor q⟩] ∧
      z.rows i = some (r.vault,⟨r.actor,q,due⟩) ∧ z.status i = .paid ∧
      ((s.rows i = some (r.vault,⟨r.actor,q,due⟩) ∧ s.status i ≠ .paid ∧
        ∀ u ∈ rs, ∀ amount, u.op ≠ .request i amount) ∨
       (s.rows i = none ∧ ∃ k < j, Burn c s bs rs i r.vault r.actor q due k)) := by
  obtain ⟨t,u,_,b,_,_,atBatch,_,_,_,prior,head,rest⟩ := indexed ok atClaim
  obtain ⟨_,x,_,rfl,entry⟩ := head.settled
  obtain ⟨q,due,pos,time,old,same,openReq,paid,_,_,ops,_⟩ := CodeC10VaultAudit.claim entry claim
  obtain ⟨row,closed⟩ := preserved rest (same.trans old)
  refine ⟨q,due,_,pos,by rw [entry.time]; exact time,?_,atBatch,ops,row,closed paid,?_⟩
  · have fields := entry.paid.approved.2.2.2.2
    rw [claim] at fields
    generalize r.route = route at fields
    cases route <;> simp only [VaultPosted.Fields] at fields
    exact fields.1
  rcases rowSource ok row with ⟨opening,never⟩ | ⟨vacant,k,burn⟩
  · exact .inl ⟨opening,fun h => openReq ((preserved prior opening).2 h),never⟩
  · refine .inr ⟨vacant,k,?_,burn⟩
    obtain ⟨w,_,hit,_,request,_⟩ := burn
    rcases Nat.lt_trichotomy k j with before | same | after
    · exact before
    · subst k
      cases Option.some.inj (hit.symm.trans atClaim)
      rw [claim] at request
      contradiction
    · have late : (rs.drop (j+1))[k-(j+1)]? = some w := by
        rw [List.getElem?_drop,Nat.add_sub_of_le after]
        exact hit
      exact ((finality ok atClaim claim w (List.mem_of_getElem? late)).2 q request).elim

/-- A fresh directory needs no assumption about pre-existing debts. It
suffices that just the claimed name was empty when this audit began. -/
theorem fundedClaim {i : Fin m} {j : Nat} (ok : Audit names c s db bs rows fs rs z)
    (vacant : s.rows i = none) (atClaim : rs[j]? = some r) (claim : r.op = .claim i) :
    ∃ q due b, 0 < q ∧ due ≤ r.height ∧ r.ticket.args.lookup "request_id" = some (c.request i) ∧
      bs[j]? = some b ∧
      b.ops = [⟨(c.cfg r.vault).underlying,.transfer (c.cfg r.vault).custody r.actor q⟩] ∧
      ∃ k < j, Burn c s bs rs i r.vault r.actor q due k := by
  obtain ⟨q,due,b,pos,time,id,hit,ops,_,_,source⟩ := provenance ok atClaim claim
  rcases source with ⟨existing,_⟩ | ⟨_,burn⟩
  · rw [vacant] at existing
    contradiction
  · exact ⟨q,due,b,pos,time,id,hit,ops,burn⟩

def vaultSite (route : VaultPosted.Route) (card : CodeCatalog.Card) : Prop :=
  match route,card.op with
  | .deposit,.transfer => card.pc = 875 ∧ card.ordinal = 0
  | .deposit,.mint => card.pc = 891 ∧ card.ordinal = 1
  | .request,.burn => card.pc = 2300 ∧ card.ordinal = 0
  | .claim,.transfer => card.pc = 390 ∧ card.ordinal = 0
  | _,_ => False

/-- All three vault writers issue their asset operations directly. The
program counters are syscall word indices in the retained C10 catalog. -/
theorem directCard {f : AssetBinding.Function} {index : Nat} {kind : AssetAccess.Op}
    {labels : List String} {calls : List AssetBinding.Call} {write : AssetBinding.Write}
    {card : CodeCatalog.Card} {route : VaultPosted.Route}
    (fn : f ∈ AssetBindings.all) (root : f.name = route.name)
    (chain : AssetBinding.Chain AssetBindings.all index kind f labels calls write)
    (member : card ∈ CodeC10Catalog.book) (actual : card.name = AssetOperands.writer route.name calls) :
    card.name = route.name ∧ card.owner = "vaults.manager" ∧ vaultSite route card := by
  have direct : AssetBindings.all.all (fun g => decide (g.name = route.name → g.calls = [])) =
      true := by cases route <;> decide +kernel
  have empty := (of_decide_eq_true (List.all_eq_true.mp direct f fn)) root
  have none : calls = [] := by
    cases chain with
    | direct => rfl
    | step hit _ _ _ _ => rw [empty] at hit; contradiction
  rw [none] at actual
  have name : card.name = route.name := actual
  letI check (r : VaultPosted.Route) (a : CodeCatalog.Card) : Decidable (vaultSite r a) := by
    unfold vaultSite
    cases r <;> cases a.op <;> infer_instance
  have sites : CodeC10Catalog.book.all (fun a => decide (a.name = route.name →
      a.owner = "vaults.manager" ∧ vaultSite route a)) = true := by
    cases route <;> decide +kernel
  exact ⟨name,(of_decide_eq_true (List.all_eq_true.mp sites card member)) name⟩


variable {i j : Nat} {op : Ledger.Op n}

theorem physical
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain layout protect
      strict network p s.ledger w endStore steps ts bs ps rows)
    (audit : Audit names c s db bs rows fs rs z) (hit : rs[i]? = some r)
    (leg : (VaultJournal.postings (c.cfg r.vault) r.event)[j]? = some op) :
    ∃ a b d e, rows[i]? = some a ∧ bs[i]? = some b ∧
      WriterChannels.Traced b a d r.ticket ∧ b.ops[j]? = some op ∧
      a.run.calls[j]? = some e ∧ WriterChannels.Located d r.ticket e op ∧
      e.card.name = r.route.name ∧ e.card.owner = "vaults.manager" ∧
      e.image.file.owner = "vaults.manager" ∧ vaultSite r.route e.card := by
  obtain ⟨_,_,_,_,_,_,batchAt,rowAt,_,_,_,head,_⟩ := indexed audit hit
  obtain ⟨d,x,policy,rfl,entry⟩ := head.settled
  obtain ⟨d',ticket,tr⟩ := WriterChannels.traced history batchAt rowAt
  cases Option.some.inj (tr.policy.symm.trans policy)
  obtain ⟨a,approved,same,_⟩ := entry.paid.assigned
  obtain ⟨ap,found,label⟩ := tr.approved
  cases Option.some.inj (found.symm.trans approved)
  cases label.symm.trans same
  rw [← entry.paid.exactOps] at leg
  obtain ⟨e,live,loc⟩ := tr.location j op leg
  obtain ⟨f,mem,ls,cs,write,name,path,writer⟩ := loc.origin
  have root : r.ticket.signature.root = r.route.name := by
    rw [entry.paid.approved.1]; rfl
  rw [root] at name writer
  obtain ⟨method,owner,whereAt⟩ := directCard mem name path loc.site writer
  have image := (CodeC10Entry.member.mp loc.valid.record).2
  exact ⟨_,_,_,_,rowAt,batchAt,tr,leg,live,loc,method,owner,image.symm.trans owner,whereAt⟩

def mark (e : CodeC10Events.Event CodeC10HostFrame.Word String) :=
  (e.card.pc,CodePolicy.number e.card.op)

def address (route : VaultPosted.Route) (kind : AssetAccess.Op) :=
  match route,kind with
  | .deposit,.transfer => 875
  | .deposit,.mint => 891
  | .request,.burn => 2300
  | .claim,.transfer => 390
  | _,_ => 0

def schedule : VaultPosted.Route → List (Nat × Nat)
  | .deposit => [(875,0x2c),(891,0x22)]
  | .request => [(2300,0x23)]
  | .claim => [(390,0x2c)]

theorem addressOf {route : VaultPosted.Route} {card : CodeCatalog.Card}
    (h : vaultSite route card) : card.pc = address route card.op := by
  cases route <;> cases op : card.op <;> simp [vaultSite,op,address] at h ⊢ <;> exact h.1

/-- The list is exhaustive for the captured asset services of this batch. -/
theorem scheduled {a : Row}
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain layout protect
      strict network p s.ledger w endStore steps ts bs ps rows)
    (audit : Audit names c s db bs rows fs rs z) (hit : rs[i]? = some r) (atRow : rows[i]? = some a) :
    a.run.calls.map mark = schedule r.route := by
  obtain ⟨_,_,_,b,_,_,batchAt,rowAt,_,_,_,head,_⟩ := indexed audit hit
  obtain ⟨d,x,_,rfl,entry⟩ := head.settled
  obtain ⟨_,_,measured⟩ := WriterChannels.traced history batchAt atRow
  let label (op : Ledger.Op n) :=
    (address r.route (AssetTrace.kind op.action),CodePolicy.number (AssetTrace.kind op.action))
  have size : a.run.calls.length = (VaultJournal.postings (c.cfg r.vault) r.event).length :=
    measured.count.trans (congrArg List.length entry.paid.exactOps)
  refine Eq.trans (b := (VaultJournal.postings (c.cfg r.vault) r.event).map label) ?_ ?_
  · apply List.ext_getElem?
    intro k
    by_cases lt : k < (VaultJournal.postings (c.cfg r.vault) r.event).length
    · have leg := List.getElem?_eq_some_iff.mpr ⟨lt,rfl⟩
      obtain ⟨_,_,_,e,same,_,_,_,seen,loc,_,_,_,site⟩ := physical history audit hit leg
      cases Option.some.inj (same.symm.trans atRow)
      rw [List.getElem?_map,List.getElem?_map,seen,leg]
      simp only [Option.map_some,mark,addressOf site,loc.kind,label]
    · have bound := Nat.le_of_not_gt lt
      rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_none (size ▸ bound :
          a.run.calls.length ≤ k),List.getElem?_eq_none bound]
      rfl
  · have args := entry.paid.approved.2.2.2.2
    rw [entry.economics.payment]
    cases rt : r.route <;> cases act : r.op <;>
      simp only [rt,act,VaultPosted.Fields] at args <;> try contradiction
    all_goals unfold label; rw [rt]; rfl

open Lean in
run_elab do
  for name in #[`VaultHistory.audited,
      `VaultHistory.counts,
      `VaultHistory.later,
      `VaultHistory.indexed,
      `VaultHistory.noReuse,
      `VaultHistory.finality,
      `VaultHistory.rowSource,
      `VaultHistory.provenance,
      `VaultHistory.fundedClaim,
      `VaultHistory.directCard,
      `VaultHistory.physical,
      `VaultHistory.addressOf,
      `VaultHistory.scheduled] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end VaultHistory
