/- SPDX-License-Identifier: Apache-2.0 -/
import NativeControl

/-!
At a committed payment ordinal, recover the signed ticket and the product
state obtained by processing exactly the preceding posted batches. External
reads elsewhere cannot substitute for the controls of this operation.
-/
namespace SoraSwap.NativeControlLeg
open SignerTimeline (Population)
open NativeSeries (Block steps)
open MultiSigner (ledger)
open NativeContinuity (Window)
open NativeStateEvidence (policy)
open NativeImageIndex (Leg)
open NativeControl (Bound program ticks)
open PaymentControl (Data Row Produced)
open ProductControl (Liquidated Scheduled)
open PostedHistory (Policy Batch posted batch scan)
open AssetIntent (Ticket)

variable {n : Nat} {p : Population} {s : Ledger.State n} {b : Block p n} {rows : List (Row n)}
  {d : Policy n} {w : Window n} {z : Row n} {x : Batch n} {before : List (Batch n)}
  {i : Nat} {op : Ledger.Op n} {leg : Leg p n}

def Explained (d : Policy n) (before : List (Batch n)) (x : Batch n) (z : Row n)
    (i : Nat) (op : Ledger.Op n) : Window n → Prop
  | .perps c u _ _ =>
    (z.data = {} ∧ x.name ≠ PerpsPosted.Route.tick.name ∧ x.name ≠ PerpsPosted.Route.liquidate.name) ∨
    ∃ a actor limit native, scan (PerpsPosted.step d c) u before = some a ∧
      d.resolve.account (d.users z.ticket.key).account = some actor ∧
      Liquidated c a actor z.ticket x limit native z.data i op
  | .twamm c u _ _ =>
    (z.data = {} ∧ x.name ≠ TwammPosted.Route.tick.name) ∨
    ∃ a k, scan (TwammPosted.step d c) u before = some a ∧ Scheduled c a z.ticket x z.data i op ∧
      z.data.picks[i]? = some k ∧ ControlOrder.Bound d.resolve z.ticket c (i - i % 4) k
  | .sales c _ _ _ =>
    z.data = if x.name = SalePosted.Route.claim.name then { height := some (c.now z.ticket) } else {}
  | .escrow c _ _ _ =>
    (z.data = {} ∧ x.name ≠ EscrowPosted.Route.trigger.name) ∨
    (x.name = EscrowPosted.Route.trigger.name ∧
      ∃ id code, c.event z.ticket = some (c.name id,code) ∧ c.identify (c.name id) = some id ∧
        z.data = { trigger := some (c.name id) })
  | _ => z.data = {}

theorem explained (issued : Produced (program d w) (program d w).start before x z)
    (hit : x.ops[i]? = some op) (orders : ControlOrder.Checked d.resolve rows) (mem : z ∈ rows) :
    Explained d before x z i op w := by
  obtain ⟨a,v,approval,prior,_,_,eq,_,built⟩ := issued
  rw [← eq] at built
  cases w <;> simp only [Explained,program] at *
  case perps c u _ _ _ _ =>
    rcases ProductControl.perps_at (d := d) (c := c) (s := a) (b := x)
        (t := z.ticket) (v := z.data) built hit with
      empty | ⟨actor,limit,native,who,reason⟩
    · exact .inl empty
    exact .inr ⟨a,actor,limit,native,prior,who,reason⟩
  case twamm c u _ _ _ _ =>
    rcases ProductControl.scheduled (c := c) (s := a) (b := x)
        (t := z.ticket) (v := z.data) built hit with empty | reason
    · exact .inl empty
    obtain ⟨plan,k,_,_,picks,_,pick,_⟩ := reason.order
    exact .inr ⟨a,k,prior,reason,pick,orders.anchor (x := ⟨c,a⟩) mem reason.witness picks pick⟩
  case escrow c u _ _ _ _ =>
    exact ProductControl.triggered (c := c) (b := x) (t := z.ticket) (v := z.data) built
  all_goals exact Option.some.inj built.symm

structure Payment (s : Ledger.State n) (b : Block p n) (leg : Leg p n)
    (a : AssetPermit.Approval n) (z : Row n) : Prop where
  signed : PostedHistory.lookup (policy s b) (batch leg.call) = some a
  ticket : z.ticket = a.ticket
  size : z.size = leg.call.inv.ops.length
  inBounds : leg.first.length < z.size
  reason : Explained (policy s b) (posted s leg.front) (batch leg.call) z leg.first.length leg.op
    b.scope.window
  observed : ∀ addr label, StateReading.external label = true →
    b.scope.resolve.storage.observed a.ticket addr label leg.first.length =
      if a.ticket.address = addr then z.data.get label leg.first.length else none
  witness : ticks s b a.ticket = z.data.tick

theorem payment (h : Bound s b rows) (paid : leg.paid s b.steps) :
    ∃ a z, Payment s b leg a z := by
  obtain ⟨split,ran,ops⟩ := paid
  have loc := PostedHistory.occurrence split ran (by simp [ops])
  obtain ⟨z,found,pr⟩ := h.certified.each _ _ _ loc
  have mem := ((PaymentControl.find_iff h.certified.unique).mp found).1
  have atOp : (batch leg.call).ops[leg.first.length]? = some leg.op := by
    simp [batch,ops]
  have why := explained pr atOp h.orders mem
  obtain ⟨_,_,a,_,look,_,ticket,size,_⟩ := pr
  rw [NativeControl.approvals] at look
  have lt : leg.first.length < z.size := by rw [size]; simp [batch,ops]
  rw [ticket] at found
  refine ⟨a,z,look,ticket,size,lt,why,?_,?_⟩
  · intro addr label ext
    rw [h.clockAndScan _ _ _ _ ext]
    simp only [PaymentControl.read,found,Option.bind_eq_bind,Option.bind_some,ite_eq_left lt]
  · rw [h.scheduler,PaymentControl.ticks,found]; rfl

theorem approved {k : Nat} {req : CanonicalRequest.Accepted} {a : AssetPermit.Approval n}
    (h : Bound s b rows) (paid : leg.paid s b.steps) (tag : leg.call.tag = some (k,req))
    (issued : AssetPermit.Issued b.scope.network b.scope.users AssetSignatures.all b.scope.resolve
      (NativeSeriesProof.approvals s b) k req.val leg.call.inv.ops a) :
    ∃ z, Payment s b leg a z := by
  obtain ⟨other,z,checked⟩ := payment h paid
  obtain ⟨k',req',matchTag,_,ok⟩ := PostedHistory.lookup_iff.mp checked.signed
  simp only [batch,tag,Option.map_some,Option.some.injEq,Prod.mk.injEq] at matchTag
  obtain ⟨rfl,rfl⟩ := matchTag
  have same : other = a := (List.cons.inj (ok.sole.symm.trans issued.sole)).1
  subst other
  exact ⟨z,checked⟩

end SoraSwap.NativeControlLeg
