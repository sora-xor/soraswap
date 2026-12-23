/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBridgeBatch
import SoraSwap.BridgePosted
import SoraSwap.WriterKey

/-!
Replay each nonempty approved journal batch on the loaded bridge
image. Fee exemptions and vault retirements have no journal row.
-/
namespace SoraSwap.CodeBridgeApproval
open CodePolicy (Loaded)
open CodeBridgeSelect (Encoding Registration)
open BridgePosted (Manager Route Action Applied At Ready)
open AssetPermit (Approval)
open MultiSigner (Step Row ledger journal events)
open PostedHistory (Policy)
open SignerTimeline (Population)
open CanonicalRequest (Accepted)

variable {n : Nat} {p : Population} {d : Policy n} {c : Manager n}
  {g : Loaded} {s v start finish : BridgePosted.State n} {x : MultiSigner.Call n}
  {a : Approval n} {r : Route} {actor : Fin n} {op : Action n}

def method : Action n → CodeBridgeBlocks.Action
  | .register .. => .register
  | .relay e => if e.outgoing then .lock else .finalize

def registration (c : Manager n) (actor : Fin n) (key coin : Nat) (home decimals : Int) :
    Registration n :=
  ⟨c.enabled,c.treasury,c.coin,c.fee,actor,key,coin,home,decimals⟩

def Reproduced (g : Loaded) (z : Encoding) (c : Manager n) (auth : Ledger.Admit n)
    (s v : BridgePosted.State n) (actor : Fin n) (ops : List (Ledger.Op n)) : Action n → Prop
  | .register key coin home decimals =>
    let r := registration c actor key coin home decimals
    CodeBridgeListing.execute g.file auth s.book r = some v.book ∧
      ∃ p, CodeBridgeListing.preview g.file s.book r = some p ∧ p.op.toList = ops
  | .relay e =>
    CodeBridgeCommit.run g.file z c.registry c.controls auth s.cash e =
      some (v.cash,CodeBridgePlan.result s.cash e) ∧
    ∃ p, CodeBridgeCommit.preview g.file z c.registry c.controls s.cash e = some p ∧
      p.op.toList = ops

theorem entryName (app : Applied d c s x v a r actor op) :
    x.inv.entry.name = CodeBridgeBlocks.owner ++ "." ++ (method op).name := by
  rw [app.entry]
  have h := app.fields
  cases op with
  | register => cases r <;> first | rfl | contradiction
  | relay e =>
    rcases e with ⟨path,id,q,dir⟩
    cases dir <;> cases r <;> first | rfl | contradiction

theorem reproduced (ok : CodeBridgeImage.Checked g) (app : Applied d c s x v a r actor op)
    (z : Encoding) : Reproduced g z c x.inv.auth s v actor x.inv.ops op := by
  cases op with
  | register key coin home decimals =>
    obtain ⟨_,sep,pos,_,ops,paid,_⟩ := app.registered
    obtain ⟨on,fresh,valid,lo,hi,_⟩ := app.listed
    let q := registration c actor key coin home decimals
    have allow : CodeBridgeListing.allowed s.book q :=
      ⟨on,by simp [BridgePosted.State.book,q,registration,fresh],valid,lo,hi⟩
    refine ⟨(CodeBridgeListing.registered ok).trans paid,CodeBridgePost.listed s.book q
      (CodeBridgeListing.fee q),?_,?_⟩
    · rw [CodeBridgeListing.proposed ok,ite_eq_left allow]
    · simp [CodeBridgePost.listed,CodeBridgeListing.fee,q,registration,sep,pos,ops]
  | relay e =>
    obtain ⟨_,_,_,⟨o,plan,ops⟩,paid⟩ := app.routed
    have exe : CodeBridgeCommit.execute g.file z c.registry c.controls x.inv.auth s.cash e =
        some v.cash := (CodeBridgeCommit.posted ok).trans paid
    obtain ⟨_,pre,_,_,ran⟩ := CodeBridgeCommit.applied ok exe
    exact ⟨ran,_,pre,by simp [CodeBridgePlan.proposal,plan,ops]⟩

variable {xs : List (Step p n)} {before after : List (Row n)} {row : Row n}

theorem atRow (ok : CodeBridgeImage.Checked g)
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : Ready c start)
    (scanned : PostedHistory.scan (BridgePosted.step d c) start
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ l x tail left right u w t a req s v r actor op,
      WriterReceipt.Receipt d start.ledger xs before row after l x tail left right u w t a req ∧
      SharedSafety.Secure xs l tail t a.ticket.key req ∧
      (∃ j delivery, SharedSafety.Earliest l a.ticket.key req j delivery ∧
        WriterKey.Signed (p := p) d.users a.ticket.key req (WriterBody.input a.ticket) j delivery) ∧
      Applied d c s x v a r actor op ∧ At c start s (ledger start.ledger l) ∧
      At c start v t ∧ BridgePosted.History c v finish ∧
      row.entry.name = CodeBridgeBlocks.owner ++ "." ++ (method op).name ∧
      (∀ z, Reproduced g z c x.inv.auth s v actor (left ++ row.op :: right) op) := by
  obtain ⟨l,call,tail,left,right,u,w,t,approval,req,receipt,secure,signed⟩ :=
    WriterKey.atRow directory accepted codec split
  have audit := BridgePosted.verified initial scanned
  obtain ⟨pre,post,other,route,who,input,_,_,_,entry,exit,app,later⟩ :=
    audit.each l call tail t receipt.history receipt.completed (by simp [receipt.inside])
  have same := (PostedHistory.lookup_iff.mpr app.approved).symm.trans
    (PostedHistory.lookup_iff.mpr receipt.approved)
  cases Option.some.inj same
  refine ⟨l,call,tail,left,right,u,w,t,_,req,pre,post,route,who,input,receipt,secure,
    signed,app,entry,exit,later,?_,?_⟩
  · rw [receipt.entry,entryName app]
  · intro z
    rw [← receipt.inside]
    exact reproduced ok app z

end SoraSwap.CodeBridgeApproval
