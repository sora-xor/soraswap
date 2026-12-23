/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10MovePrivacy
import SoraSwap.CodeMoveRelease

/-!
Resolve the C10 comparison and payment operands before rendering a
helper receipt. The walk ends at the first abort or ledger refusal.
An unavailable observation is a capture failure, distinct from a
captured failure of the transaction.
-/
namespace SoraSwap.CodeC10MoveRelease
open CodeC10Policy (Loaded)
open CodeC10Moves (Bundle common request)
open CodeMoveSpec
open CodeMoveLedger (Reads Agree)
open CodeMoveHistory (Visible)
open CodeMoveReceipt (Item Receipt)
open Ledger (State Admit Asset)
open CodeEpochMachine (Event)

inductive Field (n : Nat) where
  | item (value : Item n)
  | positive (pc quantity zeroSlot : Nat)
  | equal (pc : Nat) (destination source : Fin n)
  deriving DecidableEq

structure Row (n : Nat) where
  kind : Kind
  final : CodeMoveMachine.End
  fields : List (Field n)
  deriving DecidableEq

variable {n : Nat} {c : Call n} {files more : List Loaded} {h g : Host}
  {auth other : Admit n} {s t u : State n} {xs first last : List (Call n)}
  {view : Asset → Fin n → Prop}

/-- Only the two checked calls to the comparison services, publications
    and one exact transfer shape have an interpretation here. The zero
    slot's value and the helper's PC are bound by the image certificate. -/
def resolve (c : Call n) : Event → Option (Field n)
  | .test pc 0x1014e .qty (.lit slot) => some (.positive pc c.quantity slot)
  | .test pc 0x5f .dst .src => some (.equal pc c.destination c.source)
  | .publish .src => some (.item (.account c.source))
  | .publish .dst => some (.item (.account c.destination))
  | .publish .asset => some (.item (.asset c.asset))
  | .publish .qty => some (.item (.quantity c.quantity))
  | .publish (.raw 0) => some (.item (.scope 0))
  | .publish (.lit idx) => some (.item (.table idx))
  | .payment _ 0x2c [.src,.dst,.asset,.qty,.raw 0] =>
    some (.item (.write ⟨c.asset,.transfer c.source c.destination c.quantity⟩))
  | _ => none

def guarded (c : Call n) (r : CodeEpochMachine.Result) : Option (Row n) := do
  let status ← match r.final with
    | .returned [.raw 0] => some CodeMoveMachine.End.returned
    | .aborted tbl code => some (.aborted tbl code)
    | _ => none
  return ⟨c.kind,status,← r.log.mapM (resolve c)⟩

def fromReceipt (r : Receipt n) : Row n := ⟨r.kind,r.final,r.values.map Field.item⟩

def capture (files : List Loaded) (h : Host) (c : Call n) : Option (Row n) := do
  match ← CodeC10MovePrivacy.observe files h c with
  | .inl r => guarded c r
  | .inr r => return fromReceipt r

def ordinary (j : CodeC10Guarded.Kind) (c : Call n) : Row n :=
  let p := CodeC10Guarded.site j
  let qty := Field.positive (n := n) (p.entry + 16) c.quantity p.zero
  let tests := [qty,.item (.account c.source),.item (.account c.destination),
    .equal (p.entry + 23) c.destination c.source]
  if 0 < c.quantity then
    if c.source = c.destination then
      ⟨c.kind,.aborted p.table j.source.error,tests ++ [.item (.table p.table)]⟩
    else
      ⟨c.kind,.returned,tests ++ [.item (.account c.source),.item (.account c.destination),
        .item (.asset c.asset),.item (.quantity c.quantity),.item (.scope 0),
        .item (.write ⟨c.asset,.transfer c.source c.destination c.quantity⟩)]⟩
  else ⟨c.kind,.returned,[qty]⟩

theorem guarded_values (j : CodeC10Guarded.Kind) (c : Call n) :
    guarded c (request j c).result = some (ordinary j c) := by
  by_cases pos : 0 < c.quantity <;> by_cases same : c.source = c.destination <;>
    simp only [request,CodeC10Guarded.Call.result,CodeC10Guarded.expected,ordinary,
      pos,same,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ite_false,ite_true] <;> try rfl
  simp [guarded,CodeC10Guarded.positive,CodeC10Guarded.equal,resolve,same]

def projected (h : Host) (c : Call n) :=
  match common c.kind with
  | some j => ordinary j c
  | none => fromReceipt (CodeC10MovePrivacy.projected h c)

theorem captured (ok : Bundle files) (h : Host) (c : Call n) :
    capture files h c = some (projected h c) := by
  rw [capture,CodeC10MovePrivacy.observed ok,projected]
  cases common c.kind with
  | none => rfl
  | some j => exact guarded_values j c

theorem same_row (ok : Bundle files) (reads : Reads h g c) :
    projected h c = projected g c := by
  apply Option.some.inj
  rw [← captured ok,← captured ok,capture,capture,CodeC10MovePrivacy.one ok reads]

def advance (files : List Loaded) (auth : Admit n) (h : Host) (s : State n) (c : Call n) :=
  (CodeC10Moves.dispatch files h c).bind (Ledger.run auth s)

def walk (files : List Loaded) (auth : Admit n) (h : Host) (s : State n) :
    List (Call n) → Option (List (Row n) × Option (State n))
  | [] => some ([],some s)
  | c :: cs => do
    let row ← capture files h c
    match advance files auth h s c with
    | none => return ([row],none)
    | some u =>
      let (rows,final) ← walk files auth h u cs
      return (row :: rows,final)

def reports (auth : Admit n) (h : Host) (s : State n) : List (Call n) → List (Row n)
  | [] => []
  | c :: cs => projected h c :: match CodeMoveLedger.step auth h s c with
    | none => []
    | some u => reports auth h u cs

theorem advanced (ok : Bundle files) :
    advance files auth h s c = CodeMoveLedger.step auth h s c := by
  rw [advance,CodeC10Moves.dispatched ok,CodeMoveDecode.proposal,CodeMoveLedger.step]
  cases outcome h c with
  | reject | skip => rfl
  | send =>
    simp only [Option.bind_some,Ledger.run]
    cases Ledger.step auth s (op h c) <;> rfl

theorem walked (ok : Bundle files) :
    walk files auth h s xs = some (reports auth h s xs,CodeC10Moves.run files auth h s xs) := by
  rw [CodeC10Moves.realized ok]
  induction xs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [walk,reports,CodeMoveLedger.run,captured ok,advanced ok]
    cases CodeMoveLedger.step auth h s c with
    | none => rfl
    | some u => simp [ih]

/-- The reported prefix includes the call that failed, but none of the
    suffix. Even when a helper returned normally its ledger step can fail. -/
theorem stopped (ok : Bundle files)
    (pre : CodeC10Moves.run files auth h s first = some u)
    (bad : CodeC10Moves.run files auth h u [c] = none) :
    walk files auth h s (first ++ c :: last) =
      some (reports auth h s first ++ [projected h c],none) ∧
    CodeC10Moves.commit files auth h s (first ++ c :: last) = s := by
  have rolled := CodeC10Moves.rollback (last := last) ok pre bad
  rw [walked ok,rolled.1]
  refine ⟨?_,rolled.2⟩
  rw [CodeC10Moves.realized ok] at pre bad
  have fail : CodeMoveLedger.step auth h u c = none := by
    cases step : CodeMoveLedger.step auth h u c
    · rfl
    · simp [CodeMoveLedger.run,step] at bad
  suffices reports auth h s (first ++ c :: last) = reports auth h s first ++ [projected h c] by
    rw [this]
  clear rolled
  induction first generalizing s with
  | nil =>
    simp [CodeMoveLedger.run] at pre
    subst u
    simp [reports,fail]
  | cons d rest ih =>
    rw [CodeMoveLedger.run,Option.bind_eq_some_iff] at pre
    obtain ⟨v,paid,tail⟩ := pre
    simp [reports,paid,ih tail]

theorem same_reports (ok : Bundle files) (initial : Agree view s t)
    (seen : Visible view auth other h g xs) :
    reports auth h s xs = reports other g t xs := by
  induction xs generalizing s t with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨same,grant⟩ := seen c (.head _)
    have next := CodeMoveLedger.private_wallets (h := h) (g := g) (xs := [c])
      (auth := auth) (other := other) initial
      (by simpa using same) (by simpa using fun yes => (grant yes).1)
      (by simpa using fun yes => (grant yes).2)
    rw [reports,reports,same_row ok same]
    simp only [CodeMoveLedger.commit,CodeMoveLedger.run] at next
    cases a : CodeMoveLedger.step auth h s c <;>
      cases b : CodeMoveLedger.step other g t c <;> simp [a,b] at next ⊢
    apply ih next
    exact fun z hit => seen z (.tail _ hit)

theorem private_history (left : Bundle files) (right : Bundle more)
    (initial : Agree view s t) (seen : Visible view auth other h g xs) :
    (walk files auth h s xs).map (fun r => (r.1,r.2.isSome)) =
      (walk more other g t xs).map (fun r => (r.1,r.2.isSome)) ∧
    Agree view (CodeC10Moves.commit files auth h s xs) (CodeC10Moves.commit more other g t xs) := by
  obtain ⟨status,final⟩ := CodeMoveLedger.private_wallets (auth := auth) (other := other)
    (xs := xs) (h := h) (g := g) initial (fun z hit => (seen z hit).1)
    (fun z hit yes => ((seen z hit).2 yes).1) (fun z hit yes => ((seen z hit).2 yes).2)
  rw [walked left,walked right,CodeC10Moves.realized left,CodeC10Moves.realized right,
    CodeC10Moves.exact_commit left,CodeC10Moves.exact_commit right]
  exact ⟨by simp [same_reports left initial seen,status],final⟩

end SoraSwap.CodeC10MoveRelease
