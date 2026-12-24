/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochOrder

/-! Symbolic traces of the auction's scale, lot and pricing helpers.
The results are expressions over C10 operands. A call to another frame
records its arguments and returns a symbolic word identified by its PC. -/
namespace SoraSwap.CodeEpochSizing
open CodeEpochMachine CodeEpochOrder
open CodeEpochBlocks (Program known load)
open CodeC10Policy (Loaded)
open CodeEpochReplay (query)

def zero := Cell.lit 34
def one := Cell.lit 14
def floorMode := Cell.raw 2
def ceilMode := Cell.raw 3
def decimalOfQuantity (v : Cell) := Cell.unary 0x10142 v

def scaleLog (found explicit : Bool) : Result :=
  let start := [Event.publish .asset,.definition .asset]
  if found then
    doneWith (if explicit then .scale .asset else .lit 12) (start ++ [.explicit .asset])
  else stopWith 35 start

def unitLog := doneWith (.div 0x10147 (.lit 13) one .digits ceilMode) []
def tickLog := doneWith (.binary 0x10125 (.unary 0x10120 .tick) (.lit 74)) [.publish .tick]
def filledLog := doneWith
  (.mulDiv 0x10150 .qty (decimalOfQuantity .matched) (decimalOfQuantity .total) .digits floorMode)
  [.publish .matched,.publish .total]

def size := Cell.div 0x10147 (.out 2778) (.out 2785) .baseScale ceilMode
def small := Event.test 2804 0x1014d size (.out 2800)
def lotLog (smallLot : Bool) := doneWith (if smallLot then zero else size)
  [.call 2778 .unit [.quoteScale],.call 2785 .tickPrice [.tick],.call 2800 .unit [.baseScale],small]

def emptyBase := Event.test 3776 0x1014a .qty zero
def nonpositive := Event.test 3789 0x1010d .tick (.lit 6)
def priceLog (empty invalidTick : Bool) : Result :=
  if empty then doneWith zero [emptyBase]
  else if invalidTick then doneWith zero [emptyBase,nonpositive]
  else doneWith (.mulDiv 0x10150 .qty (.out 3797) one .digits floorMode)
    [emptyBase,nonpositive,.call 3797 .tickPrice [.tick]]

def noLot := Event.test 5983 0x1014a .lot zero
def count := Cell.div 0x10147 .qty (decimalOfQuantity .lot) (.lit 6) floorMode
def wholeLog (disabled : Bool) : Result :=
  if disabled then doneWith .qty [noLot]
  else doneWith (.mulDiv 0x10150 count (decimalOfQuantity .lot) one (.lit 12) floorMode)
    [noLot,.publish .lot]

def scales (found explicit : Bool) : Host
  | .definition .asset => some found
  | .explicit .asset => some explicit
  | _ => none

def prices (empty invalidTick : Bool) : Host := fun e =>
  if e = emptyBase then some empty else if e = nonpositive then some invalidTick else none

def single (q : Event) (v : Bool) : Host := fun e => if e = q then some v else none

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem assetScale (found explicit : Bool) :
    invoke known .assetScale (scales found explicit) = some (scaleLog found explicit) := by
  cases found <;> cases explicit <;> decide +kernel

theorem unit : invoke known .unit (fun _ => none) = some unitLog := by decide +kernel
theorem tickPrice : invoke known .tickPrice (fun _ => none) = some tickLog := by decide +kernel
theorem filled : invoke known .filled (fun _ => none) = some filledLog := by decide +kernel

theorem lot (smallLot : Bool) :
    invoke known .lot (single small smallLot) = some (lotLog smallLot) := by
  cases smallLot <;> decide +kernel

theorem price (empty invalidTick : Bool) :
    invoke known .price (prices empty invalidTick) = some (priceLog empty invalidTick) := by
  cases empty <;> cases invalidTick <;> decide +kernel

theorem whole (disabled : Bool) :
    invoke known .whole (single noLot disabled) = some (wholeLog disabled) := by
  cases disabled <;> decide +kernel

def Answered (h : Host) (log : List Event) : Prop :=
  ∀ e ∈ log, query e → (h e).isSome

variable {h : Host} {s t : State} {w : Nat}

private theorem answeredService (ok : service h s w = some t) (pre : Answered h s.events) :
    Answered h t.events := by
  simp only [service] at ok
  split at ok
  all_goals try simp only [*,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq,
    Option.pure_def,guard] at ok
  all_goals try grind [Answered,query,State.reply,State.put,State.record]
  · obtain ⟨_,_,found,hit,reply⟩ := ok
    cases found <;> simp only [Bool.false_eq_true,ite_false,ite_true,
      Option.bind_eq_some_iff,Option.some.injEq] at reply
    all_goals grind [Answered,query,State.reply,State.put,State.record]
  all_goals
    try obtain ⟨_,_,ok⟩ := ok
    repeat' first | contradiction | split at ok
    all_goals try simp only [Option.bind_eq_some_iff,Option.some.injEq] at ok
    all_goals grind [Answered,query,State.reply,State.put,State.record]

private theorem notQuery {u : Event × Nat} (ok : prepare s w = some u) :
    query u.1 = false := by
  simp only [prepare,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at ok
  obtain ⟨_,_,ok⟩ := ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,ok⟩ := ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,ok⟩ := ok
  split at ok
  all_goals try split at ok
  all_goals simp only [Option.bind_eq_some_iff,Option.some.injEq] at ok
  all_goals grind [query]

private theorem answeredCall (ok : call s w = some t) (pre : Answered h s.events) :
    Answered h t.events := by
  simp only [call,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,_,u,prep,rfl⟩ := ok
  have := notQuery prep
  grind [Answered,State.record]

private theorem answeredStep (ok : step h s w = some t) (pre : Answered h s.events) :
    Answered h t.events := by
  cases read : CodeC10Word.decode w
  · simp [step,read] at ok
  rename_i i
  simp only [step,read,Option.bind_eq_bind,Option.bind_some,execute] at ok
  split at ok
  all_goals try exact answeredService ok pre
  all_goals
    try simp only [store,Option.bind_eq_bind,Option.pure_def] at ok
    iterate 3 (all_goals try split at ok)
    all_goals try simp only [Option.bind_eq_some_iff,Option.some.injEq] at ok
    all_goals try grind [State.put]
    all_goals obtain ⟨_,_,_,_,hit⟩ := ok
    all_goals exact answeredCall hit pre

private theorem answeredRun {p : Program} {a : Frame} {fuel : Nat} {r : Result}
    (ok : run p a h fuel s = some r) (pre : Answered h s.events) : Answered h r.log := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ fuel ih =>
    rw [run] at ok
    cases found : p.fetch s.pc with
    | none => simp [found] at ok
    | some word =>
      simp only [found,Option.bind_eq_bind,Option.bind_some] at ok
      split at ok
      · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
        obtain ⟨_,_,_,_,rfl⟩ := ok
        simpa [Answered] using pre
      · split at ok
        · iterate 2 (all_goals try split at ok)
          all_goals simp only [Option.bind_eq_some_iff] at ok
          all_goals obtain ⟨_,_,last⟩ := ok
          all_goals first | contradiction | cases Option.some.inj last
          all_goals simpa [Answered] using pre
        · simp only [Option.bind_eq_some_iff] at ok
          obtain ⟨u,first,last⟩ := ok
          exact ih last (answeredStep first pre)

/-- Every invocation, including a contract abort, received an answer to
each logged query. Missing host input instead yields no result. -/
theorem answered {p : Program} {a : Frame} {r : Result} (ok : invoke p a h = some r) :
    Answered h r.log :=
  answeredRun ok (by simp [Answered,initial])

inductive Helper where
  | assetScale | unit | tickPrice | filled | lot | price | whole
  deriving DecidableEq, Repr

def Helper.frame : Helper → Frame
  | .assetScale => .assetScale
  | .unit => .unit
  | .tickPrice => .tickPrice
  | .filled => .filled
  | .lot => .lot
  | .price => .price
  | .whole => .whole

def expected (f : Event → Bool) : Helper → Result
  | .assetScale => scaleLog (f (.definition .asset)) (f (.explicit .asset))
  | .unit => unitLog
  | .tickPrice => tickLog
  | .filled => filledLog
  | .lot => lotLog (f small)
  | .price => priceLog (f emptyBase) (f nonpositive)
  | .whole => wholeLog (f noLot)

variable {x : Loaded}

theorem traces (ok : CodeEpochImage.Checked x) (a : Helper) (f : Event → Bool) :
    invoke (load x.file) a.frame (fun e => some (f e)) = some (expected f a) := by
  cases a
  · apply actual ok (assetScale (f (.definition .asset)) (f (.explicit .asset)))
    intro e mem q
    simp only [scaleLog] at mem
    split at mem <;> simp [doneWith,stopWith] at mem
    all_goals grind [scales,query]
  · apply actual ok unit
    simp [Agrees,unitLog,doneWith]
  · apply actual ok tickPrice
    simp [Agrees,tickLog,doneWith,query]
  · apply actual ok filled
    simp [Agrees,filledLog,doneWith]
    grind [query]
  · apply actual ok (lot (f small))
    intro e mem q
    simp [lotLog,doneWith] at mem
    grind [single,query]
  · apply actual ok (price (f emptyBase) (f nonpositive))
    intro e mem q
    simp only [priceLog] at mem
    repeat' split at mem
    all_goals simp [doneWith] at mem
    all_goals grind [prices,emptyBase,nonpositive,query]
  · apply actual ok (whole (f noLot))
    intro e mem q
    simp only [wholeLog] at mem
    split at mem <;> simp [doneWith] at mem
    all_goals grind [single,query]

/-- Fill missing replies only to predict which queries are reached.
The successful branch below checks every reached reply for presence. -/
def prediction (h : Host) := expected (fun e => (h e).getD false)

instance (host : Host) (log : List Event) : Decidable (Answered host log) := by
  unfold Answered
  infer_instance

/-- Complete trace, including short circuits, error 35 for an absent
definition, and the distinction between absence and an unanswered query. -/
theorem complete (ok : CodeEpochImage.Checked x) (a : Helper) (host : Host) :
    invoke (load x.file) a.frame host =
      if Answered host (prediction host a).log then some (prediction host a) else none := by
  let f := fun e => (host e).getD false
  have full := traces ok a f
  have eq : ∀ e, (host e).isSome → some (f e) = host e := by
    intro e
    unfold f
    cases host e <;> simp
  split
  · rename_i ready
    exact (CodeEpochReplay.replay full).2 (fun e mem q => eq e (ready e mem q))
  · rename_i missing
    cases ran : invoke (load x.file) a.frame host with
    | none => rfl
    | some r =>
      have ready := answered ran
      have also := (CodeEpochReplay.replay (k := fun e => some (f e)) ran).2
        (fun e mem q => (eq e (ready e mem q)).symm)
      have same : prediction host a = r := Option.some.inj (full.symm.trans also)
      exact False.elim (missing (same.symm ▸ ready))

/-- The only nested calls in these frames go to the leaf helpers
asset_unit and tick_price. No contract storage or payment service is reached. -/
def allowed (a : Helper) : Event → Bool
  | .write .. | .payment .. | .lookup .. => false
  | .call _ .unit _ => decide (a = .lot)
  | .call _ .tickPrice _ => decide (a = .lot ∨ a = .price)
  | .call .. => false
  | _ => true

/-- Values placed in the host input buffer in this frame, in order. -/
def publications (f : Event → Bool) : Helper → List Cell
  | .assetScale => if f (.definition .asset) then [.asset] else [.asset,.lit 3]
  | .filled => [.matched,.total]
  | .tickPrice => [.tick]
  | .whole => if f noLot then [] else [.lot]
  | .unit | .lot | .price => []

private theorem expectedEffects (a : Helper) (f : Event → Bool) :
    (expected f a).log.all (allowed a) = true ∧
    CodeEpochMove.exposed (expected f a) = publications f a := by
  cases a <;> rw [expected,publications]
  · cases f (.definition .asset) <;> cases f (.explicit .asset) <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · cases f small <;> decide +kernel
  · cases f emptyBase <;> cases f nonpositive <;> decide +kernel
  · cases f noLot <;> decide +kernel

theorem effects {a : Helper} {host : Host} {r : Result} (ok : CodeEpochImage.Checked x)
    (ran : invoke (load x.file) a.frame host = some r) :
    r.log.all (allowed a) = true ∧
    CodeEpochMove.exposed r = publications (fun e => (host e).getD false) a := by
  rw [complete ok a host] at ran
  split at ran
  · cases Option.some.inj ran
    exact expectedEffects _ _
  · contradiction

end SoraSwap.CodeEpochSizing
