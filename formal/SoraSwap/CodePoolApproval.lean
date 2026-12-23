/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePoolBinding
import SoraSwap.CodeBasketApproval

/-!
Link each pool proposal to the authorized ledger instruction sequence.
For routed swaps, account separately for the trader-to-router debit and
router-to-trader credit. The middle two instructions come from the pool.
-/
namespace SoraSwap.CodePoolApproval
open CodePolicy (Loaded)
open CodePoolBundle (Checked)
open CodePoolBinding (Payload)
open CodeQuoteEval (Inputs)
open CodeBinWalk (Trace)
open CodePoolExecution (Snapshot)
open CodePoolLedger (Plan prepare plan)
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
  {ops : List (Ledger.Op n)} {x : Loaded} {a : Approval n} {book : List (Approval n)}
  {k j : Nat} {p : Population} {req : Accepted} {delivery : Delivery (p.context j)}

def caller (v : Venue n) (r : Route) (q : Quote n) := if r.via then v.router else q.trader

def expected (v : Venue n) (r : Route) (q : Quote n) :=
  plan v (caller v r q) q.amount (q.used,q.paid)

def enclose (v : Venue n) (r : Route) (q : Quote n) (inner : Plan n) :=
  if r.via then
    ⟨v.input,Ledger.Action.transfer q.trader v.router q.amount⟩ ::
      inner.ops ++ [⟨v.output,.transfer v.router q.trader inner.result⟩]
  else inner.ops

def proposal (x : Loaded) (e : Inputs) (v : Venue n) (r : Route) (q : Quote n)
    (handle : Trace → Nat) := prepare x.file e v handle q.amount q.minimum r.full

structure Replay (x : Loaded) (v : Venue n) (r : Route) (q : Quote n)
    (ops : List (Ledger.Op n)) : Prop where
  ordered : enclose v r q (expected v r q) = ops
  proposed : ∀ e handle, Snapshot v e (caller v r q) →
    proposal x e v r q handle = some (expected v r q)
  receipt : ∀ e handle, Snapshot v e (caller v r q) →
    CodePoolExecution.submit x.file e v handle q.amount q.minimum r.full =
      some (CodePoolExecution.receipt v (caller v r q) (handle (CodePoolWalk.trace v.pool q.amount))
        (q.used,q.paid))
  completed : ∀ auth l z, Ledger.run auth l ops = some z → Settlement v r q l z
  output : 0 < q.paid ∧ q.minimum ≤ q.paid

theorem replay (image : Checked x) (priced : Priced v r users ρ t q)
    (ordered : instructions v r q = ops) : Replay x v r q ops := by
  refine ⟨?_,?_,?_,?_,priced.credit⟩
  · rw [← ordered,instructions,enclose,expected,plan,caller]
    by_cases via : r.via = true
    · have full : r.full = true := by cases r <;> first | contradiction | rfl
      simp [via,priced.debit.2.2 full,Flows.route,IndexedSwap.transfers]
    · simp [via]
  · intro e handle snap
    rw [proposal,CodePoolLedger.prepared image snap,priced.executed]
    rfl
  · intro e handle snap
    rw [CodePoolExecution.executed image snap,priced.executed]
    rfl
  · intro auth l z ran
    rw [← ordered] at ran
    exact priced.settled ran

theorem Replay.direct (h : Replay x v r q ops) (via : r.via = false) :
    (expected v r q).ops = ops := by
  simpa [enclose,via] using h.ordered

theorem Replay.committed (h : Replay x v r q ops) (via : r.via = false)
    {e : Inputs} (snap : Snapshot v e (caller v r q)) (handle : Trace → Nat)
    (auth : Ledger.Admit n) (l : Ledger.State n) (writes : List SwapExecution.Write) :
    CodePoolLedger.commit auth l writes (proposal x e v r q handle) =
      ((Ledger.run auth l ops).map fun z =>
        (z,writes ++ SwapExecution.posted v.pool q.amount)).getD (l,writes) := by
  rw [h.proposed e handle snap,CodePoolLedger.atomic,h.direct via]
  rfl

structure Bound (x : Loaded) (v : Venue n) (r : Route) (q : Quote n) (users : Directory)
    (ρ : Resolution n) (book : List (Approval n)) (k : Nat) (req : Accepted)
    (ops : List (Ledger.Op n)) (a : Approval n) (p : Population) (j : Nat)
    (delivery : Delivery (p.context j)) : Prop extends Replay x v r q ops where
  directCall : r.via = false
  unique : ∀ b ∈ book, b.ticket.key = k → b.ticket.request = req.val → b = a
  signed : WriterKey.Signed (p := p) users k req (WriterBody.input a.ticket) j delivery
  payload : Payload v r a.ticket q ρ
  priced : Priced v r users ρ a.ticket q

theorem bound (image : Checked x)
    (reviewed : book.all (SwapIntent.review network users AssetSignatures.all ρ venue) = true)
    (issued : Issued network users AssetSignatures.all ρ book k req.val ops a)
    (owner : a.ticket.contract = x.file.owner) (name : a.ticket.signature.root = r.name)
    (via : r.via = false) (release : SharedSafety.Released p k req j delivery)
    (codec : p.fields j = BodyCodec.decode) :
    ∃ q, Bound x (venue a.ticket) r q users ρ book k req ops a p j delivery := by
  obtain ⟨q,priced,ordered⟩ := SwapIntent.checked reviewed issued name
  have decoded := SwapIntent.priced priced
  exact ⟨q,replay image decoded ordered,via,fun _ mem => issued.unique mem,
    WriterKey.signedBy (CodeBasketApproval.decoded issued) release codec,
    CodePoolBinding.payload via priced issued.valid (owner.trans image.pool) name,decoded⟩

end SoraSwap.CodePoolApproval
