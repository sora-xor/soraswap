/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeStorageWire

/-! Audit the actual quantity operands, the guard result, the debit
result, and both staged SET requests. StateJournal.Image describes the
proposed overlay, before transaction admission or persistence. -/
namespace SoraSwap.BridgeStorageDelta
open BridgeStorageWire (Scope Field reserve consumed relative address physical points stored)
open BridgeStorageTrace (Window)
open CodeC10ChildCapture (pointer)
open NumericScalar (Scalar units)
open StateJournal (Image Event update)
open StateRoot (Bytes)
open NumericFrame (envelope)

def quantity (port : CodeC10MemoryPort.ReadPort) (w : CodeC10BytePC.Word) :=
  (pointer port w .quantity).map fun x => (units x).toNat

def operands (test sub : Window) (locked amount : Nat) :=
  quantity test.input test.first = some amount ∧
  quantity test.input test.second = some locked ∧ test.result = 1 ∧
  quantity sub.input sub.first = some locked ∧ quantity sub.input sub.second = some amount ∧
  0 < amount ∧ amount ≤ locked

instance (test sub locked amount) : Decidable (operands test sub locked amount) := by
  unfold operands; infer_instance

def record (x : Scalar) :=
  StateRecord.pack (StateRecord.Shape.scalar x.kind.abi).digest [envelope x]

def marker := record ⟨.integer,1,0⟩

structure Patch where
  lockPath : Bytes
  messagePath : Bytes
  remaining : Scalar

def Patch.events (p : Patch) : List Event :=
  [.set p.lockPath (record p.remaining),.set p.messagePath marker]

def Patch.stage (p : Patch) (s : Image) := p.events.foldl StateJournal.apply s

def review (g : Scope) (locked amount : Nat) (test sub lock mark : Window) :
    Option Patch := do
  guard (operands test sub locked amount)
  let result ← pointer sub.output sub.result .quantity
  guard ((units result).toNat = locked - amount)
  let a ← relative g reserve
  let b ← relative g consumed
  guard (physical g a ≠ physical g b)
  guard (points lock a ∧ stored lock (record result) ∧ points mark b ∧ stored mark marker)
  guard (StateCell.decode g.codec reserve.slot (some (record result)) =
    some (some (.quantity (units result).toNat)))
  guard (StateCell.decode g.codec consumed.slot (some marker) = some (some (.integer 1)))
  return ⟨physical g a,physical g b,result⟩

structure Verified (g : Scope) (locked amount : Nat) (test sub lock mark : Window)
    (p : Patch) : Prop where
  inputs : operands test sub locked amount
  output : pointer sub.output sub.result .quantity = some p.remaining
  valid : NumericScalar.Valid p.remaining ∧ p.remaining.kind = .quantity
  decrease : (units p.remaining).toNat + amount = locked
  paths : address g reserve = some p.lockPath ∧ address g consumed = some p.messagePath
  separate : p.lockPath ≠ p.messagePath
  requests : ∃ a b, relative g reserve = some a ∧ relative g consumed = some b ∧
    points lock a ∧ stored lock (record p.remaining) ∧ points mark b ∧ stored mark marker
  quantityValue : StateCell.decode g.codec reserve.slot (some (record p.remaining)) =
    some (some (.quantity (units p.remaining).toNat))
  consumedValue : StateCell.decode g.codec consumed.slot (some marker) = some (some (.integer 1))

variable {g : Scope} {locked amount : Nat} {test sub lock mark : Window} {p : Patch}

theorem checked (ok : review g locked amount test sub lock mark = some p) :
    Verified g locked amount test sub lock mark p := by
  simp only [review,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,args,res,out,_,value,a,la,b,mb,_,different,_,actual,_,qty,_,flag,rfl⟩ := ok
  simp [guard] at args value different actual qty flag
  obtain ⟨valid,kind,_⟩ := CodeC10ChildCapture.captured out
  have enough := args.2.2.2.2.2.2
  exact ⟨args,out,⟨valid,kind⟩,by simp only; omega,by simp [address,la,mb],
    different,⟨a,b,la,mb,actual⟩,qty,flag⟩

theorem overlay (ok : Verified g locked amount test sub lock mark p) (old : Image) :
    p.stage old p.lockPath = some (record p.remaining) ∧
    p.stage old p.messagePath = some marker ∧
    ∀ k, k ≠ p.lockPath → k ≠ p.messagePath → p.stage old k = old k := by
  simp only [Patch.stage,Patch.events,List.foldl_cons,List.foldl_nil,
    StateJournal.apply,Event.write,update]
  exact ⟨by simp [ok.separate],by simp,fun _ a b => by simp [a,b]⟩

theorem closing (ok : Verified g locked amount test sub lock mark p) (old : Image) :
    StateCell.decode g.codec reserve.slot (p.stage old p.lockPath) =
      some (some (.quantity (locked-amount))) ∧
    StateCell.decode g.codec consumed.slot (p.stage old p.messagePath) =
      some (some (.integer 1)) := by
  obtain ⟨lockValue,flag,_⟩ := overlay ok old
  have debit := ok.decrease
  rw [lockValue,flag,ok.quantityValue,ok.consumedValue,show locked-amount = (units p.remaining).toNat by omega]
  exact ⟨rfl,rfl⟩

end SoraSwap.BridgeStorageDelta
