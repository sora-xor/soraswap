/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochAccounting
import SoraSwap.CodeEpochOrigins

/-! For each approved journal row, recover the helper inputs from the
signed instruction or the order archive. Run the certified transfer
helper on those inputs and the ledger immediately preceding that row.
The caller-to-helper register setup is a separate obligation. -/
namespace SoraSwap.CodeEpochPosting
open AuctionPosted (Manager Applied Route At State Action Ready Retained)
open AssetPermit (Approval)
open MultiSigner (Step Row events journal)
open PostedHistory (Policy)
open SignerTimeline (Population)
open CanonicalRequest (Bytes Accepted)
open BrowserSubmission (Delivery)
open CodeEpochSigned (Single Paid)
open CodeEpochOrigins (Source Protected)
open CodeEpochMachine (Host)
open CodeEpochBlocks (load)
open CodeEpochMove (Answers inspect checked)
open CodeEpochAccounting (Effects execute effects)
open CodeC10Policy (Loaded)
open Ledger (Op)

variable {n : Nat} {p : Population} {d : Policy n} {c : Manager n}
  {s v start finish : State n} {x : MultiSigner.Call n} {a : Approval n}
  {r : Route} {actor : Fin n} {id : Nat} {i : Action}
  {xs : List (Step p n)} {before after : List (Row n)} {row : Row n}
  {left right : List (Op n)} {u w : Ledger.State n} {op : Op n}

def Direction (c : Manager n) (actor : Fin n) (r : Route) (src dst : Fin n) :=
  match r with
  | .submit => src = actor ∧ dst = c.pool.vault
  | .cancel | .settle => src = c.pool.vault ∧ dst = actor

def Selected (c : Manager n) (actor : Fin n) (r : Route) (op : Op n) :=
  ∃ src dst coin q, op = ⟨coin,.transfer src dst q⟩ ∧ 0 < q ∧ src ≠ dst ∧ Direction c actor r src dst

theorem selected {t : AssetIntent.Ticket}
    (paid : Paid c s v finish t actor left op right r id i) : Selected c actor r op := by
  cases i with
  | submit side q limit =>
    obtain ⟨rfl,_,one,_⟩ := paid
    exact ⟨_,_,_,_,one.transfer,one.positive,one.distinct,rfl,rfl⟩
  | cancel =>
    obtain ⟨rfl,_,_,cfg,paused,o,j,_,_,_,_,_,_,_,_,_,_,one⟩ := paid
    exact ⟨_,_,_,_,one.transfer,one.positive,one.distinct,rfl,rfl⟩
  | settle =>
    obtain ⟨rfl,_,_,distinct,archives,b,o,j,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,located⟩ := paid
    obtain ⟨line,_,eq,pos⟩ := located.line
    exact ⟨c.pool.vault,actor,line.coin,line.amount,eq.symm,pos,distinct,rfl,rfl⟩

def entry : Route → CodeEpochBlocks.Action
  | .submit => .submit
  | .cancel => .cancel
  | .settle => .settle

theorem named (r : Route) :
    r.name = CodeEpochBlocks.owner ++ "." ++ (entry r).name ∧ (entry r).mask = 1 := by
  cases r <;> decide +kernel

def Matched (file : CodeImage.File) (auth : Ledger.Admit n) (u w : Ledger.State n)
    (c : Manager n) (actor : Fin n) (r : Route) (op : Op n) :=
  ∃ src dst coin q, op = ⟨coin,.transfer src dst q⟩ ∧ 0 < q ∧ src ≠ dst ∧
    Direction c actor r src dst ∧ Effects auth u w src dst coin q ∧
    (∃ h, Answers h src dst q) ∧
    ∀ h, Answers h src dst q →
      inspect (load file) h src dst coin q = some [op] ∧
      execute file h auth u src dst coin q = some w

theorem matched {file : Loaded} {auth : Ledger.Admit n} (ok : CodeEpochImage.Checked file)
    (choice : Selected c actor r op) (posted : Ledger.step auth u op = some w) :
    Matched file.file auth u w c actor r op := by
  obtain ⟨src,dst,coin,q,rfl,pos,diff,direction⟩ := choice
  have existsHost : ∃ h, Answers h src dst q :=
    ⟨CodeEpochMove.replies true false,by simp [Answers,CodeEpochMove.replies,CodeEpochMove.equal,
      CodeEpochMove.positive,pos,Ne.symm diff]⟩
  have same (h : Host) (a : Answers h src dst q) :
      execute file.file h auth u src dst coin q = some w := by
    rw [CodeEpochAccounting.response ok a,ite_eq_left pos,ite_eq_right diff,posted]
  obtain ⟨host,h⟩ := existsHost
  refine ⟨src,dst,coin,q,rfl,pos,diff,direction,effects ok h (same host h),⟨host,h⟩,
    fun k answers => ⟨?_,same k answers⟩⟩
  simp [checked ok.code answers,AuctionSettlement.Projection.leg,pos,diff]

/-- Match any selected journal row with its earliest browser release,
the current C10 directory and the packet from the checked helper. -/
theorem atRow {file : Loaded} (ok : CodeEpochImage.Checked file)
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : Ready c start)
    (scanned : PostedHistory.scan (AuctionPosted.step d c) start
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ l x tail left right u w t a req s v r actor id i j delivery,
      WriterReceipt.Receipt d start.ledger xs before row after l x tail left right u w t a req ∧
      SharedSafety.Secure xs l tail t a.ticket.key req ∧
      Applied d c s x v a r actor id i ∧
      CodeEpochSigned.Paid c s v finish a.ticket actor left row.op right r id i ∧
      SharedSafety.Earliest l a.ticket.key req j delivery ∧
      Source (p := p) d c a req actor r id i j delivery ∧
      CodeEpochSigned.Position d c start s v finish l x tail left row.op right u w ∧
      x.inv.entry.name = file.file.owner ++ "." ++ (entry r).name ∧
      CodeC10Image.Complete file.file (CodeEpochImage.root (entry r)) ∧
      Matched file.file x.inv.auth u w c actor r row.op ∧
      ∀ codecs creds idle texts files,
        PrivateCoverage.scan codecs creds (events xs) idle texts files = true →
        Protected xs a.ticket.key j delivery codecs creds texts idle files := by
  obtain ⟨l,x,tail,left,right,u,w,t,a,req,s,v,r,actor,id,i,j,delivery,receipt,secure,
    app,_,_,_,paid,_,_,_,early,sent,_,pos,protection⟩ :=
    CodeEpochOrigins.atRow directory accepted codec initial scanned split
  exact ⟨l,x,tail,left,right,u,w,t,a,req,s,v,r,actor,id,i,j,delivery,receipt,secure,
    app,paid,early,sent,pos,by rw [app.entry,ok.registry,(named r).1],
    ok.declared _,matched ok (selected paid) pos.step,protection⟩

end SoraSwap.CodeEpochPosting
