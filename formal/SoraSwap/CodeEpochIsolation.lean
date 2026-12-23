/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochFill
import SoraSwap.CodeEpochRefund
import SoraSwap.CodeEpochCapacity

/-! For each checked path, reads and writes of name-indexed order
fields address only the supplied order ID. A distinct symbolic name
cannot affect the public caller's return, publication or operation log
through those lookups. The epoch totals and slot index are shared.
Internal calls have separate local logs. -/
namespace SoraSwap.CodeEpochIsolation
open CodeEpochMachine
open CodeEpochOrder
open CodeEpochBlocks (known load)
open CodeC10Policy (Loaded)
open CodeEpochSettle (Source Skip)
open CodeEpochMove (exposed)

def orderMap (i : Nat) := [8,9,18,20,23,26,32,64,60,65,66].contains i

def localKey : Cell → Bool
  | .key i k => !orderMap i || k == .encoded 7 .id
  | .lit _ => true
  | _ => false

def localEvent : Event → Bool
  | .lookup k | .write k _ => localKey k
  | _ => true

inductive Path where
  | deposit (bid reuse : Bool)
  | cancel (bid : Bool)
  | skipped (src : Source) (bid : Bool) (why : Skip)
  | first (src : Source) (bid : Bool)
  | duplicate (bid : Bool)
  | wrongCancel | wrongSettle | inactive | early | settled
  | underfunded (src : Source) (bid : Bool)
  | owner | epoch | amount | existsOrder

def Path.frame : Path → Frame
  | .deposit .. | .duplicate .. => .root .submit
  | .cancel .. | .wrongCancel | .inactive => .root .cancel
  | .owner => .orderOwner
  | .epoch => .orderEpoch
  | .amount => .amount
  | .existsOrder => .existsOrder
  | _ => .root .settle

def Path.replies : Path → Host
  | .deposit bid reuse => CodeEpochSubmit.replies bid reuse true
  | .cancel bid => CodeEpochCancel.replies bid
  | .skipped src bid why => CodeEpochSettle.replies src bid why
  | .first src bid => CodeEpochFill.answers src bid true
  | .duplicate bid => CodeEpochSubmit.replies bid false false
  | .wrongCancel | .early => fun _ => some false
  | .wrongSettle => fun v => some (v != CodeEpochSettle.holder)
  | .inactive => fun v => some (v != CodeEpochCancel.activeTest)
  | .settled => fun v => some (v != CodeEpochSettle.pending)
  | .underfunded src bid => CodeEpochFill.answers src bid false
  | _ => present

def Path.result : Path → Result
  | .deposit bid reuse => CodeEpochSubmit.submitted bid reuse
  | .cancel bid => CodeEpochCancel.cancelled bid
  | .skipped src bid why => CodeEpochSettle.full src bid why
  | .first src bid => CodeEpochFill.filled src bid
  | .duplicate bid => stopWith 23 (CodeEpochSubmit.checks bid)
  | .wrongCancel => stopWith 25 CodeEpochCancel.holderCheck
  | .wrongSettle => stopWith 25 CodeEpochSettle.ownerCheck
  | .inactive => stopWith 26 CodeEpochCancel.statusCheck
  | .early => stopWith 8 CodeEpochSettle.epochCheck
  | .settled => stopWith 27 CodeEpochSettle.statusCheck
  | .underfunded src bid => stopWith 29 (CodeEpochFill.checkedCost src bid)
  | .owner => ownerLog
  | .epoch => epochLog
  | .amount => amountLog
  | .existsOrder => existsLog

def Path.publications : Path → List Cell
  | .cancel _ => [.out 281,.authority]
  | .skipped .. => [.out 3867,.authority]
  | .first .. => [.out 3867,.authority,.field CodeEpochFill.indexKey,.id]
  | .underfunded .. => [.out 3867,.authority,.field CodeEpochFill.indexKey,.id,.lit 3]
  | .duplicate .. | .early => [.lit 3]
  | .wrongCancel | .inactive => [.out 281,.authority,.lit 3]
  | .wrongSettle | .settled => [.out 3867,.authority,.lit 3]
  | _ => []

theorem kernel (p : Path) : invoke known p.frame p.replies = some p.result := by
  cases p with
  | deposit b r => exact CodeEpochSubmit.calls b r
  | cancel b => exact CodeEpochCancel.calls b
  | skipped s b w => exact CodeEpochSettle.calls s b w
  | first s b => exact CodeEpochFill.calls s b
  | duplicate b => exact CodeEpochSubmit.existsCheck b
  | wrongCancel => exact CodeEpochCancel.wrongOwner
  | wrongSettle => exact CodeEpochSettle.wrongOwner
  | inactive => exact CodeEpochCancel.inactive
  | early => exact CodeEpochSettle.early
  | settled => exact CodeEpochSettle.settled
  | underfunded s b => exact CodeEpochFill.unfunded s b
  | owner => exact CodeEpochOrder.holder
  | epoch => exact CodeEpochOrder.epoch
  | amount => exact CodeEpochOrder.principal
  | existsOrder => exact CodeEpochOrder.existing

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

theorem footprint (p : Path) :
    p.result.log.all localEvent = true ∧ exposed p.result = p.publications := by
  cases p with
  | deposit b r => cases b <;> cases r <;> decide +kernel
  | cancel b | duplicate b => cases b <;> decide +kernel
  | first s b | underfunded s b => cases s <;> cases b <;> decide +kernel
  | skipped s b w => cases s <;> cases b <;> cases w <;> decide +kernel
  | _ => decide +kernel

def Preserves (p : Path) (host : Host) :=
  ∀ v ∈ p.result.log, localEvent v = true → CodeEpochReplay.query v → p.replies v = host v

theorem run {x : Loaded} (ok : CodeEpochImage.Checked x) (p : Path) {host : Host}
    (agrees : Preserves p host) :
    invoke (load x.file) p.frame host = some p.result :=
  actual ok (kernel p) (fun v mem => agrees v mem (List.all_eq_true.mp (footprint p).1 _ mem))

theorem isolate {x : Loaded} (ok : CodeEpochImage.Checked x) (p : Path) {h k : Host}
    (agrees : Agrees h p.replies p.result)
    (same : ∀ v, localEvent v = true → CodeEpochReplay.query v → h v = k v) :
    invoke (load x.file) p.frame h = invoke (load x.file) p.frame k ∧
    (invoke (load x.file) p.frame k).map exposed = some p.publications := by
  have kept := run ok p (host := k)
    (fun v mem localRead query => (agrees v mem query).trans (same v localRead query))
  rw [kept,actual ok (kernel p) agrees,Option.map_some,(footprint p).2]
  exact ⟨rfl,rfl⟩

theorem foreign (i : Nat) (field : orderMap i = true) (other : Cell) (diff : other ≠ .id) :
    localEvent (.lookup (.key i (.encoded 7 other))) = false ∧
    ∀ data, localEvent (.write (.key i (.encoded 7 other)) data) = false := by
  simp [localEvent,localKey,field,beq_eq_false_iff_ne,diff]

end SoraSwap.CodeEpochIsolation
