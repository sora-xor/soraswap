/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRouteBinding
import SoraSwap.CodeBasketApproval

/-!
Tie the request recovered from the browser release to the approved
DLMM instructions, staged receipt, indexed fills and settlement. The
same signature and request decoder are used for every asset writer.
-/
namespace SoraSwap.CodeRouteApproval
open CodeRouteBinding (method routed words Payload)
open CodeRouteLedger (prepare plan input settle)
open CodeRouteTable (Checked)
open CodeRouteEval (Answer)
open CodeRoutePrograms (code)
open CodeRoutePool (Child Ready Snapshot)
open CodeRouteRecord (Store Correct)
open CodePolicy (Loaded)
open CodeQuoteEval (Inputs)
open AssetPermit (Approval Issued)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open CanonicalRequest (Bytes Accepted)
open MultiSigner (Directory)
open SwapIntent (Route Venue Quote Priced price instructions Settlement)
open SignerTimeline (Population)
open BrowserSubmission (Delivery)

variable {n : Nat} {users : Directory} {ρ : Resolution n} {network : Bytes}
  {venue : Ticket → Venue n} {v : Venue n} {q : Quote n} {r : Route} {t : Ticket}
  {ops : List (Ledger.Op n)} {x : Loaded} {hash : CodeTargets.Hash} {dir : CodeTargets.Directory}
  {a : Approval n} {book : List (Approval n)} {k j : Nat} {p : Population}
  {req : Accepted} {delivery : Delivery (p.context j)}

def proposal (x : Loaded) (v : Venue n) (r : Route) (q : Quote n)
    (e : Inputs) (child : Answer) (s : Store) (height depth : Nat) :=
  prepare x.file v e child s height depth (method r) q.amount (code v.base) q.minimum

def expected (v : Venue n) (q : Quote n) (s : Store) (height : Nat) :=
  plan v q.trader s height q.amount q.minimum q.paid

def record (v : Venue n) (q : Quote n) (height : Nat) :=
  input v q.trader height q.amount q.minimum q.paid

structure Replay (x : Loaded) (v : Venue n) (r : Route) (q : Quote n)
    (ops : List (Ledger.Op n)) : Prop where
  header : ((method r).name,4*(method r).pc) ∈ CodeHeader.entries (CodeImage.header x.file)
  full : q.used = q.amount
  output : 0 < q.paid ∧ q.minimum ≤ q.paid
  indexed : BinIndex.Valid v.pool.ids v.pool.active v.pool.step →
    SwapExecution.Report v.pool q.amount q.minimum q.amount q.paid true
  ordered : ∀ s height, (expected v q s height).ops = ops
  history : ∀ s height, Correct x.file s (record v q height)
  proposed : ∀ e child address, Snapshot v e q.trader address → Ready v e → Child v address child →
    ∀ s height depth, proposal x v r q e child s height depth = some (expected v q s height)
  completed : ∀ auth l z, Ledger.run auth l ops = some z → Settlement v r q l z

theorem replay (ok : Checked x hash dir) (history : CodeRouteRecord.Checked x.file)
    (via : r.via = true) (priced : price v r users ρ t = some q)
    (ordered : instructions v r q = ops) : Replay x v r q ops := by
  have p := SwapIntent.priced priced
  obtain ⟨write,full,_⟩ := routed via
  have used := p.debit.2.2 full
  have exec := p.executed
  rw [full,used] at exec
  refine ⟨(CodeRouteBinding.entry ok _).1,used,p.credit,
    fun valid => SwapExecution.execution valid exec,?_,fun s h => history.correct s _,?_,?_⟩
  · intro s height
    rw [instructions,ite_eq_left via,used] at ordered
    exact ordered
  · intro e child address snap ready link s height depth
    rw [proposal,CodeRouteLedger.prepared ok.toVerified history snap ready link (words via priced).2
      write,exec]
    rfl
  · intro auth l z ran
    rw [← ordered] at ran
    exact p.settled ran

theorem Replay.execution (h : Replay x v r q ops)
    {e : Inputs} {a : Answer} {address : Nat}
    (snap : Snapshot v e q.trader address) (ready : Ready v e) (link : Child v address a)
    (s : Store) (height depth : Nat) (auth : Ledger.Admit n) (l : Ledger.State n) :
    (proposal x v r q e a s height depth).bind (settle auth l s) =
      (Ledger.run auth l ops).map (fun z =>
        (expected v q s height,z,CodeRouteRecord.commit s (record v q height))) := by
  rw [h.proposed e a _ snap ready link,Option.bind_some,settle,h.ordered]
  cases Ledger.run auth l ops <;> rfl

structure Bound (x : Loaded) (v : Venue n) (r : Route) (q : Quote n) (users : Directory)
    (ρ : Resolution n) (book : List (Approval n)) (k : Nat) (req : Accepted)
    (ops : List (Ledger.Op n)) (a : Approval n) (p : Population) (j : Nat)
    (delivery : Delivery (p.context j)) : Prop extends Replay x v r q ops where
  unique : ∀ b ∈ book, b.ticket.key = k → b.ticket.request = req.val → b = a
  signed : WriterKey.Signed (p := p) users k req (WriterBody.input a.ticket) j delivery
  payload : Payload v r a.ticket q ρ
  priced : Priced v r users ρ a.ticket q

theorem bound (ok : Checked x hash dir) (history : CodeRouteRecord.Checked x.file)
    (reviewed : book.all (SwapIntent.review network users AssetSignatures.all ρ venue) = true)
    (issued : Issued network users AssetSignatures.all ρ book k req.val ops a)
    (owner : a.ticket.contract = x.file.owner) (name : a.ticket.signature.root = r.name)
    (via : r.via = true) (release : SharedSafety.Released p k req j delivery)
    (codec : p.fields j = BodyCodec.decode) :
    ∃ q, Bound x (venue a.ticket) r q users ρ book k req ops a p j delivery := by
  obtain ⟨q,priced,ordered⟩ := SwapIntent.checked reviewed issued name
  exact ⟨q,replay ok history via priced ordered,fun _ mem => issued.unique mem,
    WriterKey.signedBy (CodeBasketApproval.decoded issued) release codec,
    CodeRouteBinding.payload via priced issued.valid (owner.trans ok.router) name,
    SwapIntent.priced priced⟩

end SoraSwap.CodeRouteApproval
