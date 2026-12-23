/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBasketSafety
import SoraSwap.N3xIntent
import SoraSwap.WriterKey

/-!
Bind one reviewed approval to the releasing browser profile and the
extracted image. Shared credentials are allowed. The transaction and HTTP
signature evidence must be for the same submitted request. The supplied
snapshot is the one used by the review.
-/
namespace SoraSwap.CodeBasketApproval
open CanonicalRequest (Bytes Accepted)
open AssetPermit (Approval Issued)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open MultiSigner (Directory)
open SignerTimeline (Population)
open BrowserSubmission (Delivery)
open CodeBasketEval (stage run expected)
open CodeQuoteEval (Table Scales)
open CodeBasketTable (Checked)
open CodePolicy (Loaded)
open N3xExecution.Projection (Input Plan)
open N3xIntent (Snapshot Route Priced Settlement review)

variable {n : Nat} {network : Bytes} {users : Directory} {ρ : Resolution n}
  {venue : Ticket → Snapshot n} {a : Approval n} {book : List (Approval n)}
  {ops : List (Ledger.Op n)} {r : Route} {p : Population} {k j : Nat}
  {req : Accepted} {delivery : Delivery (p.context j)}
  {x : Loaded} {sc : Nat → Option Nat}

theorem decoded (issued : Issued network users AssetSignatures.all ρ book k req.val ops a) :
    WriterBody.decode users k req.val.body = some (WriterBody.input a.ticket) := by
  obtain ⟨_,key,raw⟩ := issued.record
  rw [← key,← raw]
  change WriterBody.parse _ _ (a.ticket.fields _) (a.ticket.fields _) (a.ticket.fields _)
    (a.ticket.fields _) = _
  have valid := issued.valid
  have name := valid.name
  unfold Ticket.root at name
  simp only [WriterBody.parse,valid.authority,ne_eq,not_true_eq_false,ite_false,valid.address,
    valid.entry,Option.bind_eq_bind,Option.bind_some,valid.resolver,← name,
    WriterBody.declared _ valid.declared,valid.read]
  rfl

structure Bound (x : Loaded) (d : Snapshot n) (r : Route) (users : Directory)
    (ρ : Resolution n) (book : List (Approval n)) (k : Nat) (req : Accepted)
    (ops : List (Ledger.Op n)) (a : Approval n) (p : Population) (j : Nat)
    (delivery : Delivery (p.context j)) (sc : Nat → Option Nat) (i : Input n)
    (plan : Plan n) : Prop where
  unique : ∀ b ∈ book, b.ticket.key = k → b.ticket.request = req.val → b = a
  signed : WriterKey.Signed (p := p) users k req (WriterBody.input a.ticket) j delivery
  payload : (a.ticket.args.map Prod.fst).Perm r.signature.keys ∧
    AssetPayload.encode a.ticket.args = a.ticket.fields "payload" ∧
    (a.ticket.fields "authority").bind ρ.account = some d.ctx.actor
  priced : Priced d r users ρ a.ticket i plan
  ordered : plan.ops = ops
  proposed : ∀ t depth, stage x.file d.cfg d.ctx d.state sc t depth i = some (expected i plan)
  ledger : ∀ l t depth, run x.file d.cfg d.ctx d.state l sc t depth i =
    (Ledger.run d.ctx.auth l ops).map (fun m => (expected i plan,m))
  completed : ∀ l m, Ledger.run d.ctx.auth l ops = some m → Settlement d i plan l m

theorem bound (ok : Checked x) (precision : Scales (venue a.ticket).cfg sc)
    (reviewed : book.all (review network users AssetSignatures.all ρ venue) = true)
    (issued : Issued network users AssetSignatures.all ρ book k req.val ops a)
    (name : a.ticket.signature.root = r.name)
    (release : SharedSafety.Released p k req j delivery) (codec : p.fields j = BodyCodec.decode) :
    ∃ i plan, Bound x (venue a.ticket) r users ρ book k req ops a p j delivery sc i plan := by
  obtain ⟨i,plan,priced,ordered⟩ := N3xIntent.checked reviewed issued name
  refine ⟨i,plan,fun _ mem => issued.unique mem,
    WriterKey.signedBy (decoded issued) release codec,priced.payload issued.valid,
    priced,ordered,?_,?_,?_⟩
  · intro t depth
    simp [CodeBasketPrograms.refinement ok precision,priced.prepared]
  · intro l t depth
    rw [run,CodeBasketPrograms.refinement ok precision,priced.prepared,← ordered]
    simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,expected]
    cases Ledger.run (venue a.ticket).ctx.auth l plan.ops <;> rfl
  · intro l m ran
    rw [← ordered] at ran
    exact priced.settled ran

end SoraSwap.CodeBasketApproval
