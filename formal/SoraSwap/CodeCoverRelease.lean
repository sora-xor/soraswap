/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeCoverHistory
import SoraSwap.CodeCoverOrigins

/-! For any split of the checked journal recover the precise compiled
pre-state, the invocation with its original ledger admission and the
remaining scan. The browser request fixes the call but does not grant
AssetOps or sign the independent execution height. -/
namespace SoraSwap.CodeCoverRelease
open CoverPosted (Manager Applied Route At)
open CoverExecution (State Call Sound History)
open AssetPermit (Approval)
open MultiSigner (Step Row events journal)
open PostedHistory (Policy scan posted batch)
open SignerTimeline (Population Event)
open CanonicalRequest (Accepted signed)
open CodeCoverInputs (Definition Accurate)
open CodeCoverOrigins (Source Protected)
open CodeCoverGate (Permit)
open CodeCoverHistory (Coherent)
open CodePolicy (Loaded)
open CoverScan (Table Dense Indexed)
open SharedObserver (Before)

variable {n : Nat} {p : Population} {d : Policy n} {c : Manager n}
  {s v start finish : State n} {x : MultiSigner.Call n} {a : Approval n}
  {r : Route} {actor : Fin n} {i : Call n} {req : Accepted}
  {xs l tail : List (Step p n)} {before after : List (Row n)} {row : Row n}
  {t : Ledger.State n} {image : Loaded} {g : Definition} {first last : Table}
  {entries : List AssetAccess.Entry} {files : List Loaded}

def dispatch (file : CodeImage.File) (entries : List AssetAccess.Entry)
    (permit : Permit n) (g : Definition) (d : Policy n) (c : Manager n)
    (s : State n) (b : Table) (auth : Ledger.Admit n) (k : Nat) (req : Accepted) := do
  let (now,who,method,call) ← CodeCoverSigned.restore d.users c d.resolve k req.val
  CodeCoverGate.invoke file entries permit g c auth s b who now method call

abbrev scanImage (file : CodeImage.File) (g : Definition) (d : Policy n) (c : Manager n)
    (u : State n) (b : Table) (batches : List (PostedHistory.Batch n)) :=
  scan (CodeCoverHistory.step file g d c) (u,b) batches

structure Segment (file : CodeImage.File) (g : Definition) (d : Policy n) (c : Manager n)
    (start finish : State n) (first last : Table) (l : List (Step p n)) (x : MultiSigner.Call n)
    (tail : List (Step p n)) (t : Ledger.State n) (s v : State n) (b next : Table) : Prop where
  prior : scanImage file g d c start first (posted start.ledger l) = some (s,b)
  here : CodeCoverHistory.step file g d c (s,b) (batch x) = some (v,next)
  later : scanImage file g d c v next (posted t tail) = some (finish,last)
  dense : Dense b
  indexed : Indexed b s
  preserved : Dense next ∧ Indexed next v

variable (h : CodeCoverImage.Checked image) (acc : Accurate g c.config)
include h acc

theorem segment (initial : Coherent (start,first))
    (checked : scanImage image.file g d c start first (posted start.ledger xs) = some (finish,last))
    (receipt : WriterReceipt.Receipt d start.ledger xs before row after l x tail [] [] s.ledger v.ledger t a req)
    (position : CodeCoverSigned.Position d c start s v l x) :
    ∃ b next, Segment image.file g d c start finish first last l x tail t s v b next := by
  obtain ⟨⟨u,b⟩,⟨w,next⟩,prior,here,later⟩ :=
    PostedHistory.atCall checked receipt.history receipt.completed (by simp [receipt.inside])
  obtain ⟨same,keeps⟩ := CodeCoverHistory.replay h acc initial d (posted start.ledger l)
  have ok := keeps _ prior
  rw [prior,Option.map_some] at same
  have eq : u = s := Option.some.inj (same.trans position.1)
  subst u
  obtain ⟨eq,keeps⟩ := CodeCoverHistory.simulate h acc ok d (batch x)
  have afterOk := keeps _ here
  rw [here,Option.map_some] at eq
  have e : w = v := Option.some.inj (eq.trans position.2)
  subst w
  exact ⟨b,next,prior,here,later,ok.1,ok.2,afterOk⟩

theorem replay (bundle : CodeCoverImage.Bundle files entries) {b : Table}
    (dense : Dense b) (indexed : Indexed b s)
    (receipt : WriterReceipt.Receipt d start.ledger xs before row after l x tail [] [] s.ledger v.ledger t a req)
    (app : Applied d c s x v a r actor i)
    (restored : CodeCoverSigned.restore d.users c d.resolve a.ticket.key req.val =
      some (c.now a.ticket,actor,r,i)) (permit : Permit n) :
    dispatch image.file entries permit g d c s b x.inv.auth a.ticket.key req =
      if permit actor r .assetOps then some (CodeCoverCommit.record s b i row.op v) else none := by
  obtain ⟨src,dst,q,ops,transfer,_⟩ := app.payment
  have op := List.cons.inj (ops.symm.trans receipt.inside)
  rw [op.1] at transfer
  simp only [dispatch,restored,Option.bind_eq_bind,Option.bind_some,
    CodeCoverGate.gated bundle h acc dense indexed,CodeCoverGate.fromFields app.fields,
    true_and,CodeCoverCommit.expected,transfer,app.executed,Option.map_some]

theorem sameTable {b next : Table}
    (part : Segment image.file g d c start finish first last l x tail t s v b next)
    (app : Applied d c s x v a r actor i) (read : CoverPosted.read d.resolve a.ticket r = some i) :
    next = CodeCoverLive.update b s i := by
  obtain ⟨src,dst,q,_,transfer,_⟩ := app.payment
  have name : (batch x).name = r.name := app.entry
  have one := part.here
  simp only [CodeCoverHistory.step,PostedHistory.lookup_iff.mpr app.approved,name,
    CoverPosted.named,CodeCoverSigned.account app,read,Option.bind_eq_bind,Option.bind_some,
    CodeCoverCommit.exactCall h acc part.dense part.indexed,CodeCoverCommit.expected,
    transfer,Option.pure_def] at one
  obtain ⟨out,produced,one⟩ := Option.bind_eq_some_iff.mp one
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp produced
  split at one
  · exact (Prod.mk.inj (Option.some.inj one)).2.symm
  · contradiction

theorem atRow (bundle : CodeCoverImage.Bundle files entries)
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : Sound c.config start)
    (table : Coherent (start,first))
    (checked : scanImage image.file g d c start first (posted start.ledger xs) = some (finish,last))
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ l x tail t a req s v r actor i j delivery b,
      WriterReceipt.Receipt d start.ledger xs before row after l x tail [] [] s.ledger v.ledger t a req ∧
      SharedSafety.Secure xs l tail t a.ticket.key req ∧
      Applied d c s x v a r actor i ∧
      At c start s (MultiSigner.ledger start.ledger l) ∧ At c start v t ∧ History c.config v finish ∧
      CodeCoverSigned.Paid c s v finish a.ticket actor row.op r i ∧
      Segment image.file g d c start finish first last l x tail t s v b (CodeCoverLive.update b s i) ∧
      CodeCoverSigned.decode d.users c d.resolve a.ticket.key req.val.body = some (actor,r,i) ∧
      (∀ permit, dispatch image.file entries permit g d c s b x.inv.auth a.ticket.key req =
        if permit actor r .assetOps then some (CodeCoverCommit.record s b i row.op v) else none) ∧
      SharedSafety.Earliest l a.ticket.key req j delivery ∧
      Source (p := p) d c a req actor r i j delivery ∧
      (∀ cut, Before (events xs) cut (.signature a.ticket.key (signed (p.sha a.ticket.key) req.val)) ↔
        ∃ k msg, Event.send k (.browser msg) ∈ (events xs).take cut ∧
          Source (p := p) d c a req actor r i k msg) ∧
      ∀ codecs creds idle texts files,
        PrivateCoverage.scan codecs creds (events xs) idle texts files = true →
        Protected xs a.ticket.key j delivery codecs creds texts idle files := by
  have scanned : scan (CoverPosted.step d c) start (posted start.ledger xs) = some finish := by
    rw [← (CodeCoverHistory.replay h acc table d (posted start.ledger xs)).1]
    exact congrArg (Option.map Prod.fst) checked
  obtain ⟨l,x,tail,t,a,req,s,v,r,actor,i,j,delivery,receipt,secure,app,prior,post,later,paid,
    read,decoded,restored,early,sent,all,position,safe⟩ :=
    CodeCoverOrigins.atRow directory accepted codec initial scanned split
  obtain ⟨b,next,part⟩ := segment h acc table checked receipt position
  have eq := sameTable h acc part app read
  subst next
  exact ⟨l,x,tail,t,a,req,s,v,r,actor,i,j,delivery,b,receipt,secure,app,prior,post,later,paid,
    part,decoded,replay h acc bundle part.dense part.indexed receipt app restored,early,sent,all,safe⟩

end SoraSwap.CodeCoverRelease
