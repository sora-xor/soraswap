/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ControlFrame
import SoraSwap.ProductControlExamples

/-!
One synthetic hook writes slot one during scheduling. The next paid
tick reads its encoded order name. A valid state tape alone cannot
certify that the stored order was the order chosen by the scheduler.
-/
namespace SoraSwap.ControlBytes
open TwammPostedExamples (manager funded tick swap fund schedule policy picked)
open StateRecord (Shape)
open StateRoot (Bytes)
open StateReading (Frame)
open PostedHistory (batch)
open ControlOrder.Example (filled)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 512

def codec : StateCell.Codec :=
  ⟨⟨fun s => s.toList.all (fun c => decide (c.toNat < 128)),fun _ => false⟩,369⟩

def label := "TwammOrderBySlot"
def key := StateRecord.pack (Shape.scalar .integer).digest
  [NumericFrame.envelope ⟨.integer,1,0⟩]
def path := StateCell.base manager.address label ++ [47] ++ CanonicalRequest.hex key
def raw (id : String) :=
  StateRecord.pack (Shape.scalar .name).digest [IdentifierFrame.envelope (.name id)]

def frames (stored observed : Bytes) : List Frame :=
  [⟨schedule.approval.ticket,[.payment,.set path stored],[]⟩,
   ⟨tick.approval.ticket,[.get path (some observed),.payment,.payment,.payment,.payment],
     [⟨⟨0,label,some (.integer 1)⟩,0⟩]⟩]

def rows : List (PaymentControl.Row 3) := [⟨schedule.approval.ticket,1,{}⟩,filled]

def resolve (fs : List Frame) :=
  StateReading.resolve codec (PaymentControl.read rows) fs policy.resolve

def tape (fs : List Frame) :=
  StateJournal.accepts (StatePoint.commitment none) [] (StateHistory.journal fs)

def consistent (fs : List Frame) :=
  tape fs && StateHistory.aligned codec policy fs [batch fund,batch swap] &&
    ControlOrder.check (resolve fs) rows

def good := frames (raw "order") (raw "order")
def changed := frames (raw "other") (raw "other")

theorem replay :
    PaymentControl.make (ProductControl.twamm policy manager TwammPostedExamples.start)
      [batch fund,batch swap] = some rows := by
  have diff : schedule.approval.ticket ≠ tick.approval.ticket := by
    intro eq
    exact (by decide : schedule.approval.ticket.method ≠ tick.approval.ticket.method)
      (congrArg AssetIntent.Ticket.method eq)
  refine PaymentControl.make_iff.mpr ⟨?_,by simp [rows,filled,diff]⟩
  simp only [PaymentControl.walk,ProductControl.twamm,picked.1,picked.2.1,TwammPostedExamples.begun,
    TwammPostedExamples.steps.1,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem linked :
    StateCell.path codec manager.address label (some (.integer 1)) = some path ∧
    StateReading.read codec good tick.approval.ticket manager.address
      ⟨0,label,some (.integer 1)⟩ = some (some (.name "order")) ∧
    AmountRead.indexed (resolve good) tick.approval.ticket 0 1 = some (.name "order") := by
  decide +kernel

theorem accepted : consistent good = true := by
  simp only [consistent,good,frames,StateHistory.aligned,StateHistory.pairs,StateHistory.bind,
    picked.1,picked.2.1]
  decide +kernel

theorem refused :
    tape changed = true ∧ ControlOrder.check (resolve changed) rows = false ∧
    tape (frames (raw "order") (raw "other")) = false ∧
    ControlOrder.check (resolve (frames key key)) rows = false := by
  decide +kernel

end SoraSwap.ControlBytes
