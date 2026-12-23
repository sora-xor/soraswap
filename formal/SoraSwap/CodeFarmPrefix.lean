/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmPayment

/-!
Order of effects up to a helper call. A caller transcript describes its
continuation if each helper returns. On failure only the prefix through
the failed call is relevant. The projection retains all writes, payments,
calls and conversions in order. It omits ordinary reads and comparisons.

A successful slot helper can stage writes before a later credit failure.
A fresh stake also stages its registration. These effects belong to
earlier frames or to the explicit prefix below, before ledger admission.
-/
namespace SoraSwap.CodeFarmPrefix
open CodeFarmMachine (Event Cell Result Frame)
open CodeFarmSpec (auth sync)
open CodeFarmGuards (inspect actual)
open CodeFarmSelect (Input select)
open CodeFarmDecode (decode decoded project shape)
open CodePolicy (Loaded)
open Staking.Farm (Index Farm Position)

variable {x : Loaded} {file : CodeImage.File} {f : Input} {xs : List Event}

def Begins (file : CodeImage.File) (f : Input) (xs : List Event) :=
  ∃ r, inspect file f = some r ∧ (project r).log.take xs.length = xs

def Stops (file : CodeImage.File) (f : Input) (xs : List Event) (code : Nat) :=
  ∃ r, inspect file f = some r ∧ project r = ⟨.aborted 21 code,xs⟩

theorem same {g : Input} {r s : Result} (left : Begins file f xs) (right : Begins file g xs)
    (a : inspect file f = some r) (b : inspect file g = some s) :
    (project r).log.take xs.length = (project s).log.take xs.length := by
  obtain ⟨_,first,head⟩ := left
  obtain ⟨_,second,other⟩ := right
  cases Option.some.inj (first.symm.trans a)
  cases Option.some.inj (second.symm.trans b)
  exact head.trans other.symm

theorem first {plan : CodeFarmDecode.Plan} (read : decode file f = some plan)
    (head : (shape plan).log.take xs.length = xs) : Begins file f xs := by
  obtain ⟨r,hit,parsed⟩ := Option.bind_eq_some_iff.mp read
  exact ⟨r,hit,by rw [← CodeFarmDecode.complete parsed]; exact head⟩

def call (f : Input) (a : CodeFarmBlocks.Action) : Input := {f with method := .root a}

theorem claim (ok : CodeFarmImage.Checked x) (f : Input) :
    Begins x.file (call f .claim) [auth 782,sync 794,.call 804 .accrue [.id]] := by
  refine ⟨_,actual ok _,?_⟩
  have all (b : Option (Bool × Bool)) :
      (project (CodeFarmSpec.claim b)).log.take 3 = [auth 782,sync 794,.call 804 .accrue [.id]] := by
    rcases b with _ | ⟨_,_|_⟩ <;> rfl
  exact all _

theorem syncSlot (ok : CodeFarmImage.Checked x) (f : Input) :
    Begins x.file (call f .sync) [sync 2107] :=
  ⟨_,actual ok _,rfl⟩

theorem unstake (ok : CodeFarmImage.Checked x) (f : Input) :
    Begins x.file (call f .unstake) [auth 2493] ∧
    (0 < f.qty → Begins x.file (call f .unstake) [auth 2493,sync 2514]) ∧
    (0 < f.qty → f.qty ≤ f.position.stake →
      Begins x.file (call f .unstake) [auth 2493,sync 2514,.call 2562 .accrue [.id]]) := by
  refine ⟨⟨_,actual ok _,?_⟩,fun pos => ⟨_,actual ok _,?_⟩,fun pos enough => ⟨_,actual ok _,?_⟩⟩
  · have all (b : Option Bool) : (project (CodeFarmSpec.unstake b)).log.take 1 = [auth 2493] := by
      rcases b with _ | (_|_) <;> rfl
    exact all _
  · simp only [select,call,Nat.ne_of_gt pos,ite_false]
    have all (b : Bool) :
        (project (CodeFarmSpec.unstake (some b))).log.take 2 = [auth 2493,sync 2514] := by
      cases b <;> rfl
    exact all _
  · simp only [select,call,Nat.ne_of_gt pos,ite_false,enough,decide_true]
    rfl

theorem fund (ok : CodeFarmImage.Checked x) (f : Input) (pos : 0 < f.qty) :
    Begins x.file (call f .fund)
      [sync 1199,.call 1223 .move [.authority,.field (.lit 29),.field (.lit 26),.qty]] := by
  refine ⟨_,actual ok _,?_⟩
  simp only [select,call,pos,decide_true]
  rfl

def registration : List Event :=
  [.write (.key 20 (.encoded 0 .id)) (.encoded 22 .authority),
   .write (.key 14 (.encoded 0 .id)) (.encoded 2 (.lit 8)),
   .write (.key 32 (.encoded 0 .id)) (.encoded 2 (.lit 8)),
   .write (.key 5 (.encoded 0 .id)) (.encoded 4 (.field (.lit 3))),
   .write (.key 1 (.encoded 0 .id)) (.encoded 2 (.lit 8))]

theorem stake (ok : CodeFarmImage.Checked x) (f : Input) (pos : 0 < f.qty) :
    Begins x.file (call f .stake)
      ([sync 1824] ++ (if f.owner.isNone then registration else [auth 1846]) ++
        [.call 1852 .accrue [.id],
         .call 1873 .move [.authority,.field (.lit 29),.field (.lit 34),.qty]]) := by
  refine ⟨_,actual ok _,?_⟩
  simp only [select,call,Nat.ne_of_gt pos,ite_false]
  cases f.owner <;> rfl

theorem zero (ok : CodeFarmImage.Checked x) (f : Input) (none : f.qty = 0) :
    Stops x.file (call f .fund) [] 4 ∧ Stops x.file (call f .stake) [] 5 ∧
    Stops x.file (call f .unstake) [auth 2493] 5 := by
  refine ⟨⟨_,actual ok _,?_⟩,⟨_,actual ok _,?_⟩,⟨_,actual ok _,?_⟩⟩
  all_goals simp only [select,call,none]; rfl

theorem short (ok : CodeFarmImage.Checked x) (f : Input) (insufficient : f.position.stake < f.qty) :
    Stops x.file (call f .unstake) [auth 2493,sync 2514] 6 := by
  refine ⟨_,actual ok _,?_⟩
  have pos : f.qty ≠ 0 := by omega
  simp only [select,call,pos,ite_false,Nat.not_le.mpr insufficient,decide_false]
  rfl

theorem ownerFailure (ok : CodeFarmImage.Checked x) (f : Input) (bad : f.owner ≠ some true) :
    Stops x.file {f with method := .owner} [] (if f.owner.isSome then 2 else 1) := by
  refine ⟨_,actual ok _,?_⟩
  simp only [select]
  cases h : f.owner with
  | none => rfl
  | some b => cases b <;> first | rfl | exact False.elim (bad h)

theorem rewind (ok : CodeFarmImage.Checked x) (f : Input) (back : f.height < f.farm.slot) :
    Stops x.file {f with method := .advance} [] 3 := by
  refine ⟨_,actual ok _,?_⟩
  simp only [select,CodeFarmSelect.advance,back,ite_true]
  rfl

theorem conversion (ok : CodeFarmImage.Checked x) :
    Stops x.file {method := .checked,conversion := false} [.convert .amount] 8 :=
  ⟨_,actual ok _,rfl⟩

theorem emissionFailure (ok : CodeFarmImage.Checked x) {s : Farm} {height rate total : Nat}
    (later : s.slot < height) (live : total > 0 ∧ rate > 0 ∧ s.budget > 0) :
    Begins x.file (CodeFarmSlot.input s height rate total)
      [.call 2230 .checked [CodeFarmSpec.rawEmission]] ∧
    CodeFarmSlot.run x.file false s height rate total = none := by
  refine ⟨?_,CodeFarmSlot.refusal ok later live⟩
  have read := CodeFarmSlot.selected ok s height rate total
  simp only [Nat.not_lt.mpr (Nat.le_of_lt later),Nat.ne_of_gt later,live,ite_false] at read
  apply first read
  rfl

theorem creditFailure (ok : CodeFarmImage.Checked x) {i : Index} {total : Nat} {p : Position}
    (stored : Bool) (fractional : p.stake > 0 ∧ (i.remainder > 0 ∨ p.carryDebt > 0))
    (earned : FarmArithmetic.signed i p > 0) :
    Begins x.file (CodeFarmAccrue.input i total p stored)
      [.call 136 .carry [CodeFarmSpec.atKey 1],
       .call 190 .checked [CodeFarmSpec.floor28 (CodeFarmSpec.credit (CodeFarmAccrue.present p stored))]] ∧
    CodeFarmAccrue.run x.file false stored i total p = none := by
  refine ⟨?_,CodeFarmAccrue.refusal ok stored fractional earned⟩
  have read := CodeFarmAccrue.selected ok i total p stored
  simp only [CodeFarmAccrue.branch,fractional,earned,ite_true] at read
  apply first read
  rfl

/-- The only nested helpers available during advancement or accrual
are conversion and carry. Neither can call back or mutate storage.
The owner helper also performs no state change. -/
def helperOnly (frame : Frame) (e : Event) : Bool :=
  match e with
  | .payment .. => false
  | .call _ .checked _ | .call _ .carry _ | .write .. =>
      frame == Frame.advance || frame == Frame.accrue
  | .call .. => false
  | .convert .. => frame == Frame.checked
  | _ => true

def helpers : List Frame := [.owner,.advance,.accrue,.checked,.carry]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem closed : CodeFarmQuestions.paths.all (fun p =>
    !helpers.contains p.frame || (CodeFarmSpec.spec p).log.all (helperOnly p.frame)) = true := by
  decide +kernel

theorem isolated (ok : CodeFarmImage.Checked x) (f : Input) (mem : f.method ∈ helpers) :
    ∃ r, inspect x.file f = some r ∧ ∀ e ∈ r.log, helperOnly f.method e = true := by
  have checked := List.all_eq_true.mp closed (select f) (CodeFarmQuestions.exhaustive _)
  simp only [CodeFarmSelect.frame,List.contains_iff_mem.mpr mem,Bool.not_true,
    Bool.false_or,List.all_eq_true] at checked
  exact ⟨_,actual ok _,checked⟩

end SoraSwap.CodeFarmPrefix
