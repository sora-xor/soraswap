/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DlmmRelease
import SoraSwap.EdHistory
import SoraSwap.SourceAudit
import SoraSwap.WriterAudit

/-!
Derive the signer events from the reviewed effect history. For a market
selected from a larger journal, preserve the order of its batches.
Use the same approval policy as the writer audit. No supplied list of
key identifiers or prior-send witnesses is needed for posted calls.
-/
namespace SoraSwap.CodeC10DlmmOrigin
open SignerTimeline (Population Before)
open AssetIntent (Ticket)
open MultiSigner (Step events ledger)
open PostedHistory (Policy Batch batch posted)
open CodeC10DlmmSequence (Entry Audited Bundle)
open CodeC10DlmmLayout (Names)
open CodeC10DlmmWitness (Frame project)
open CodeC10DlmmReplay (Replayed)
open CodeC10DlmmRelease (check Certified Request)
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open StatePoint (Store commitment)
open StateCell (Codec)
open LiquidityPosted (Manager State)
open DlmmVerify (Observation)
open DlmmReturn (Notice)
open SourceAudit (Reviewed)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open SigningFiles (Bytes)

variable {n : Nat} {p : Population} {xs : List (Step p n)}
    {start : Ledger.State n} {d : Policy n} {model : WriterAmounts.Model n}
    {ticks : Ticket → Option (SourceBatch.Tick n)} {b : Batch n} {t : Ticket}

/-- A concrete preceding release of the exact request that authorized
    the committed batch. -/
def Signed (d : Policy n) (start : Ledger.State n) (xs : List (Step p n))
    (b : Batch n) (t : Ticket) :=
  CredentialBinding.Uses (events xs) t.key ∧
  (∀ j, ¬ Before (events xs) j (.key t.key)) ∧
  ∃ l x r after req, xs = l ++ .invoke x :: r ∧ b = batch x ∧
    Ledger.run x.inv.auth (ledger start l) x.inv.ops = some after ∧ x.inv.ops ≠ [] ∧
    x.tag = some (t.key,req) ∧ t.request = req.val ∧ t.signature.root = x.inv.entry.name ∧
    WriterBody.Released d.users l t.key req (WriterBody.input t)

/-- Applies to any writer with a nonempty committed batch. -/
theorem signed (audit : Reviewed d model ticks start xs) (mem : b ∈ posted start xs) :
    ∃ a, PostedHistory.lookup d b = some a ∧ Signed d start xs b a.ticket := by
  obtain ⟨l,x,r,after,split,rfl,ran,active⟩ := EdHistory.occurrence mem
  obtain ⟨a,req,approval,tag,body,entry,_,release,hidden⟩ :=
    WriterAudit.released (d := d) audit.audit audit.codec split ran active
  refine ⟨a,PostedHistory.lookup_iff.mpr approval,?_,hidden,
    l,x,r,after,req,split,rfl,ran,active,tag,body,entry,release⟩
  obtain ⟨delivery,_,sent,_⟩ := release
  left
  refine ⟨.browser delivery,?_⟩
  rw [split]
  simpa [events] using Or.inl
    (b := SignerTimeline.Event.send a.ticket.key (.browser delivery) ∈ events r) sent

variable {names : Names} {manager : Manager n} {s z : State n} {db : Store}
    {fs : List Frame} {bs : List Bundle} {ks : List Codec} {os : List (Observation n)}
    {rs : List (Notice n)}

structure Source (d : Policy n) (start : Ledger.State n) (xs : List (Step p n))
    (os : List (Observation n)) : Prop where
  audit : ∃ model ticks, Reviewed d model ticks start xs
  ordered : List.Sublist (os.map Observation.posted) (posted start xs)
  policy : ∀ o ∈ os, o.policy = d

theorem origin (source : Source d start xs os) :
    ∀ b ∈ os.map Observation.posted, ∃ x, b = batch x := by
  intro b seen
  obtain ⟨_,x,_,_,_,eq,_⟩ := EdHistory.occurrence (source.ordered.subset seen)
  exact ⟨x,eq⟩

theorem signer (source : Source d start xs os)
    (run : Audited names manager s z db fs bs ks os rs) :
    ∀ (i : Nat) row, rs[i]? = some row → ∃ o, os[i]? = some o ∧ Signed d start xs o.posted row.ticket := by
  intro i row hit
  obtain ⟨_,_,_,_,_,_,o,_,_,_,_,_,ohit,entry⟩ := run.indexed i row hit
  obtain ⟨model,ticks,audit⟩ := source.audit
  have obs := List.mem_of_getElem? ohit
  obtain ⟨approval,lookup,safe⟩ := signed audit
    (source.ordered.subset (List.mem_map_of_mem obs))
  obtain ⟨a,prior,eq⟩ := entry.paid.assigned
  rw [source.policy o obs,← entry.source,lookup] at prior
  cases Option.some.inj prior
  exact ⟨o,ohit,eq ▸ safe⟩

/-- Protection for every posted writer in the enclosing reviewed
    history, including those outside the DLMM observation subsequence. -/
def Guarded (d : Policy n) (start : Ledger.State n) (xs : List (Step p n))
    (c : Codecs) (keys : Credentials) (raw : Bytes) :=
  ∀ b ∈ posted start xs, ∃ a, PostedHistory.lookup d b = some a ∧
    Signed d start xs b a.ticket ∧
    PrivateCoverage.includes c keys (p.secret a.ticket.key) = true ∧
    ∀ cut, List.IsInfix cut raw → PrivateCoverage.Protected (p.secret a.ticket.key) cut

theorem guarded {c : Codecs} {keys : Credentials} {raw : Bytes}
    {idle : List Nat} {texts : List String} {positions : List CodeC10DlmmWitness.Evidence}
    (ok : Reviewed d model ticks start xs)
    (safe : CodeC10DlmmDisclosure.Protected bs positions c keys (events xs) idle texts raw) :
    Guarded d start xs c keys raw := by
  intro b mem
  obtain ⟨a,found,record⟩ := signed ok mem
  exact ⟨a,found,record,PrivateCoverage.includes_iff.mpr
    (safe.credentials.covered.2.1 _ (.inl record.1)),
    fun _ part => ((CodeC10Intervals.safe safe.intervals part).1 _ (.inl record.1)).1⟩

/-- The pool used in program replay must be the actual loaded guest
    record. The chain certificate excludes duplicate qualified entries. -/
theorem samePool {files : List Loaded} {roles : List AssetAccess.Entry} {table : Table}
    (chain : CodeC10Chain.Verified files roles table)
    (secure : CodeC10PoolKeys.Secured files roles)
    {req : Request} (mem : req.ctx.image ∈ files) (name : req.ctx.image.file.owner = CodePoolABI.owner)
    {pool : Loaded} (inside : pool ∈ files) (ok : CodeC10Pool.Checked pool) :
    pool = req.ctx.image := by
  let root := CodePoolBundle.root .execution
  have member (ctx : CodeC10Guest.Context) (h : ctx.image ∈ files)
      (owner : ctx.image.file.owner = CodePoolABI.owner) :
      (ctx.image,root) ∈ CodeC10Chain.inventory files :=
    List.mem_flatMap.mpr ⟨_,h,List.mem_map.mpr ⟨_,(secure ctx h owner .execution).2.1,rfl⟩⟩
  have first : (pool,root) ∈ CodeC10Chain.inventory files :=
    member {req.ctx with image := pool} inside ok.name
  have eq : CodeC10Chain.qualified (pool,root) = CodeC10Chain.qualified (req.ctx.image,root) := by
    simp only [CodeC10Chain.qualified,ok.name,name]
  exact (Prod.mk.inj (ImageCatalog.unique chain.unique first (member _ mem name) eq)).1

def Traced (files : List Loaded) (table : Table) :=
  ∀ {n} {p : Population} {xs : List (Step p n)} {start : Ledger.State n} {d : Policy n}
    {names : Names} {manager : Manager n} {s : State n} {db : Store} {fs : List Frame}
    {bs : List Bundle} {ks : List Codec} {os : List (Observation n)} {c : Codecs}
    {keys : Credentials} {idle : List Nat} {texts : List String} {req : Request}
    {m : CodeC10Region.Memory} {raw : Bytes},
    Source d start xs os → LiquidityPosted.Ready manager s → CodeC10DlmmWitness.trusted db fs →
    CodeC10DlmmSequence.assumeRoots db fs bs →
    req.ctx.image ∈ files → req.ctx.image.file.owner = CodePoolABI.owner →
    check names manager s (commitment db) (fs.map project) bs ks os c keys (events xs)
      idle texts req m = some raw →
    Guarded d start xs c keys raw ∧
    ∃ z rs, DlmmVerify.scan manager s os = some (z,rs) ∧
      Audited names manager s z db fs bs ks os rs ∧
      (∀ (i : Nat) row, rs[i]? = some row →
        ∃ o, os[i]? = some o ∧ Signed d start xs o.posted row.ticket) ∧
      ∃ row a l o x, rs[req.index]? = some row ∧ os[req.index]? = some o ∧
        o.posted = batch x ∧ DlmmVerify.agrees o row ∧
        (∃ side amount minimum full, row.terms = .swap side amount minimum full) ∧
        Replayed files table manager d a l x row ∧
        ∃ router ∈ files, ∃ path q,
          let v := manager.pool.snapshot row.ticket
          SwapIntent.price v path d.users d.resolve row.ticket = some q ∧
          ∀ ctx, CodeC10DlmmReplay.proposal router req.ctx.image v path q
            (SwapHistory.turn v.base a.now.inventory) ctx = some x.inv.ops

theorem traced {files : List Loaded} {table : Table} {roles : List AssetAccess.Entry}
    (chain : CodeC10Chain.Verified files roles table)
    (secure : CodeC10PoolKeys.Secured files roles) (proof : Certified files table) :
    Traced files table := by
  intro n p xs start d names manager s db fs bs ks os c keys idle texts req m raw
    source ready trust roots mem owner pass
  obtain ⟨z,rs,row,seen,hit,run,side,amount,minimum,full,shape,a,l,_,_,_,_,o,x,
    _,_,_,_,ohit,entry,agrees,replay,_,safe,_⟩ :=
      proof ready trust roots (origin source) mem owner pass
  obtain ⟨_,_,audit⟩ := source.audit
  rw [source.policy o (List.mem_of_getElem? ohit)] at replay
  obtain ⟨path,q,_,_,direction,_,priced,_,_,_,_,_,router,rmem,_,pool,inside,ok,_,steps⟩ :=
    replay side amount minimum full shape
  have eq := samePool chain secure mem owner inside ok
  exact ⟨guarded audit (safe raw (by simp)),z,rs,seen,run,signer source run,
    row,a,l,o,x,hit,ohit,entry.source,agrees,⟨side,amount,minimum,full,shape⟩,replay,
    router,rmem,path,q,priced,fun ctx => by rw [← eq,direction]; exact (steps ctx).1⟩


end SoraSwap.CodeC10DlmmOrigin
