/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSeedSettlement
import SoraSwap.CodeSeedOrigins

/-! Given an accepted request, replay its typed executor call with the
original operation grants and the factory's separate nested grant.
The signed payload alone cannot establish deployment, roles or height. -/
namespace SoraSwap.CodeSeedRelease
open SeedPosted (Manager Applied Route At State Action Ready History)
open AssetPermit (Approval)
open MultiSigner (Step Row events journal)
open PostedHistory (Policy)
open SignerTimeline (Population Event)
open CanonicalRequest (Bytes Accepted signed)
open BrowserSubmission (Delivery)
open CodeSeedSigned (decode prepare)
open SharedObserver (Before)
open CodePolicy (Loaded)
open CodeSeedSettlement (Permit Settled)
open CodeSeedOrigins (Source Protected)
open PostedHistory (scan posted batch)

variable {n : Nat} {p : Population} {d : Policy n} {c : Manager n}
  {s v start finish : State n} {x : MultiSigner.Call n} {a : Approval n}
  {r : Route} {actor : Fin n} {i : Action} {j : Nat} {req : Accepted}
  {xs l tail : List (Step p n)} {before after : List (Row n)} {row : Row n}
  {left right : List (Ledger.Op n)} {u w t : Ledger.State n} {delivery : Delivery (p.context j)}
  {image : Loaded} {files : List Loaded} {entries : List AssetAccess.Entry} {dir : CodeTargets.Directory}

def replayRequest (file : CodeImage.File) (entries : List AssetAccess.Entry)
    (d : Policy n) (c : Manager n) (s : State n) (k : Nat) (req : Accepted)
    (auth : Ledger.Admit n) (permit : Permit n) := do
  let (now,actor,_,i) ← CodeSeedSigned.restore d.users c d.resolve k req.val
  let a ← CodeSeedCommit.extract c s actor now i
  CodeSeedGate.invoke file entries c s a.sender now a.base a.quote a.left a.right auth permit

theorem replayed {call : CodeSeedCommit.Call n} {m : Liquidity.Terms}
    (settled : Settled image.file entries c s v x actor i call m)
    (app : Applied d c s x v a r actor i)
    (read : CodeSeedSigned.restore d.users c d.resolve a.ticket.key req.val =
        some (c.now a.ticket,actor,r,i)) (permit : Permit n) :
    replayRequest image.file entries d c s a.ticket.key req x.inv.auth permit =
      if permit c.factory.account .assetOps then
        some (CodeSeedRuntime.receipt c s v.slot call.base call.quote m,v.ledger)
      else none := by
  rw [← app.clock.2] at read
  simp only [replayRequest,read,Option.bind_eq_bind,Option.bind_some,settled.extracted,
    settled.granted]

structure Segment (file : CodeImage.File) (d : Policy n) (c : Manager n)
    (start s v finish : State n) (l : List (Step p n)) (x : MultiSigner.Call n)
    (tail : List (Step p n)) : Prop where
  prior : scan (CodeSeedHistory.step file d c) start (posted start.ledger l) = some s
  here : CodeSeedHistory.step file d c s (batch x) = some v
  later : scan (CodeSeedHistory.step file d c) v (posted v.ledger tail) = some finish

theorem atRow
    (bundle : CodeSeedLink.Bundle files entries dir)
    (inside : image ∈ files) (name : image.file.owner = CodeSeedBlocks.owner)
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : Ready c start)
    (scanned : PostedHistory.scan (CodeSeedHistory.step image.file d c) start
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ l x tail left right u w t a req s v r actor i j delivery,
      WriterReceipt.Receipt d start.ledger xs before row after l x tail left right u w t a req ∧
      SharedSafety.Secure xs l tail t a.ticket.key req ∧
      Applied d c s x v a r actor i ∧
      At c start s (MultiSigner.ledger start.ledger l) ∧ At c start v t ∧ History c v finish ∧
      CodeSeedSigned.Paid c s v finish actor left row.op right r i ∧
      SeedPosted.read c a.ticket r = some i ∧
      decode d.users c d.resolve a.ticket.key req.val.body = some (actor,r,i) ∧
      CodeSeedSigned.restore d.users c d.resolve a.ticket.key req.val =
        some (c.now a.ticket,actor,r,i) ∧
      SharedSafety.Earliest l a.ticket.key req j delivery ∧
      Source (p := p) d c a req actor r i j delivery ∧
      (∀ cut, Before (events xs) cut (.signature a.ticket.key (signed (p.sha a.ticket.key) req.val)) ↔
        ∃ k msg, Event.send k (.browser msg) ∈ (events xs).take cut ∧
          Source (p := p) d c a req actor r i k msg) ∧
      CodeSeedSigned.Position d c start s v finish l x tail left row.op right u w ∧
      Segment image.file d c start s v finish l x tail ∧
      (∃ y, CodeTargets.Linked files entries CodeDigest.hash dir image y ∧
        y.group.key = "PoolContract" ∧ CodePoolBundle.Checked y.child ∧
        ∀ target, CodeSeedLink.Resolved entries dir image y target) ∧
      (∃ call m, Settled image.file entries c s v x actor i call m ∧
        ∀ permit, replayRequest image.file entries d c s a.ticket.key req x.inv.auth permit =
          if permit c.factory.account .assetOps then
            some (CodeSeedRuntime.receipt c s v.slot call.base call.quote m,v.ledger)
          else none) ∧
      ∀ codecs creds idle texts files,
        PrivateCoverage.scan codecs creds (events xs) idle texts files = true →
        Protected xs a.ticket.key j delivery codecs creds texts idle files := by
  have h := bundle.programs.all image inside name
  rw [CodeSeedHistory.history h] at scanned
  obtain ⟨l,x,tail,left,right,u,w,t,a,req,s,v,r,actor,i,j,delivery,receipt,secure,app,prior,post,
    later,paid,read,decoded,restored,early,sent,available,position,protectedOutput⟩ :=
    CodeSeedOrigins.atRow directory accepted codec initial scanned split
  obtain ⟨call,m,settled⟩ := CodeSeedSettlement.settled bundle.programs h app prior.ready
  have segment : Segment image.file d c start s v finish l x tail :=
    ⟨by rw [CodeSeedHistory.history h]; exact position.prior,
     by rw [CodeSeedHistory.simulate h]; exact position.here,
     by rw [CodeSeedHistory.history h]; exact position.later⟩
  exact ⟨l,x,tail,left,right,u,w,t,a,req,s,v,r,actor,i,j,delivery,receipt,secure,app,prior,post,later,
    paid,read,decoded,restored,early,sent,available,position,segment,bundle.linked image inside name,
    ⟨call,m,settled,replayed settled app restored⟩,protectedOutput⟩

end SoraSwap.CodeSeedRelease
