/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DlmmTrace
import SoraSwap.CodeC10DlmmOperands
import SoraSwap.CodeC10GuestLedger

/-!
Read each principal request from its service cut before comparing it
with the reviewed operations. Replay the same windows with the host's
opening queue, pricing and resource limits. Only successful replay
can be used to release the selected swap.
-/
namespace SoraSwap.CodeC10DlmmPosting
open CodeC10DlmmTrace (Endpoints Ordered Permitted schedule ordered permitted)
open CodeC10DlmmOperands (decode Decoded)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestIsolation (Same)
open CodeC10PrincipalTree (Visit Pair)
open CodeC10PrincipalBatch (Policy)
open CodeC10DlmmChild (Dispatch)
open CodeC10HostFrame (Request)
open CodeC10HostQueue (Origin State Pricing change)
open CodeC10Queue (Valid Catalog)
open CodeC10GuestQueue (Settings Aligned replay)
open CodeC10GuestLedger (Sound settle commit)
open CodeC10GuestDirect (global)
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open AssetAccess (Entry)
open AssetInstruction (Resolution)
open StateCell (Codec)
open Ledger (Op Admit)

structure Input (n : Nat) where
  policies : List Policy
  origins : List Origin
  opening : State n
  catalog : Option Catalog
  fees : Pricing n

variable {n : Nat}

def valid (s : State n) : Bool :=
  s.queued.mark ≤ s.queued.items.length &&
    (s.queued.items.drop s.queued.mark).all fun e => (change e).isNone

def stage (codec : Codec) (ρ : Resolution n) (input : Input n) (us : List Visit)
    (ops : List (Op n)) : Option (State n × List Nat) := do
  guard (valid input.opening)
  let (ds,rs) ← decode codec ρ us input.policies input.origins
  guard (rs.map Request.op = ops)
  replay input.catalog input.fees input.opening (us.map Visit.window) ds

def post (codec : Codec) (ρ : Resolution n) (input : Input n)
    (j k : Invocation) (via : Option Dispatch) (ops : List (Op n)) :=
  (schedule j k via).bind fun us => stage codec ρ input us ops

variable {codec : Codec} {ρ : Resolution n} {input : Input n}
    {j k : Invocation} {via : Option Dispatch} {us vs : List Visit}
    {ds : List (Settings n)} {rs : List (Request n)} {ops : List (Op n)}
    {s t : State n} {prices : List Nat}
    {files : List Loaded} {bundle : List Entry} {table : Table}

theorem valid_iff : valid s ↔ Valid change s.queued := by
  simp [valid,Valid]

theorem accepted : stage codec ρ input us ops = some (t,prices) ↔
    Valid change input.opening.queued ∧
    ∃ ds rs, decode codec ρ us input.policies input.origins = some (ds,rs) ∧
      rs.map Request.op = ops ∧
      replay input.catalog input.fees input.opening (us.map Visit.window) ds = some (t,prices) := by
  simp only [stage,bind,Option.bind_eq_some_iff,Prod.exists]
  simp [guard,valid_iff]

theorem mismatch (got : decode codec ρ us input.policies input.origins = some (ds,rs))
    (wrong : rs.map Request.op ≠ ops) : stage codec ρ input us ops = none := by
  cases ok : stage codec ρ input us ops with
  | none => rfl
  | some pair =>
    obtain ⟨t,prices⟩ := pair
    obtain ⟨_,_,_,other,eq,_⟩ := accepted.mp ok
    cases Option.some.inj (other.symm.trans got)
    exact False.elim (wrong eq)

theorem scope (values : Decoded codec ρ us input.policies input.origins ds rs) :
    global rs = true := by
  apply List.all_eq_true.mpr
  intro r mem
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,_,_,_,_,_,_,_,_,transfer⟩ := values.indexed i r hit
  exact Option.isNone_iff_eq_none.mpr transfer.scope.2.1

def finish (input : Input n) (us : List Visit) (ds : List (Settings n))
    (auth : Admit n) (bank : Ledger.State n) :=
  settle input.catalog input.fees auth input.opening bank (us.map Visit.window) ds

structure Verified (files : List Loaded) (bundle : List Entry) (table : Table)
    (codec : Codec) (ρ : Resolution n) (input : Input n) (j k : Invocation)
    (via : Option Dispatch) (ops : List (Op n)) (t : State n) (prices : List Nat)
    (us : List Visit) (ds : List (Settings n)) (rs : List (Request n)) : Prop where
  trace : schedule j k via = some us
  order : Ordered files bundle table j k via us
  permits : Permitted files bundle table j us
  read : Decoded codec ρ us input.policies input.origins ds rs
  same : rs.map Request.op = ops
  payment : ∀ {auth : Admit n} {bank closing : Ledger.State n},
    Ledger.run auth bank ops = some closing →
    finish input us ds auth bank = some ⟨t,prices,rs,closing⟩ ∧
    Sound input.opening bank input.fees (us.map Visit.window) ds ⟨t,prices,rs,closing⟩
  refusal : ∀ {auth : Admit n} {bank : Ledger.State n},
    Ledger.run auth bank ops = none →
    finish input us ds auth bank = none ∧
    commit input.opening bank (finish input us ds auth bank) = (input.opening,bank)

theorem verified (audit : CodeC10ByteAudit.Checked files bundle table)
    (link : Endpoints files bundle table j k via)
    (pass : post codec ρ input j k via ops = some (t,prices)) :
    ∃ us ds rs, Verified files bundle table codec ρ input j k via ops t prices us ds rs := by
  obtain ⟨us,run,ok⟩ := Option.bind_eq_some_iff.mp pass
  have trace := ordered link run
  obtain ⟨initial,ds,rs,got,eq,queued⟩ := accepted.mp ok
  have values := CodeC10DlmmOperands.decoded trace.live trace.transfer got
  refine ⟨us,ds,rs,run,trace,permitted audit trace,values,eq,?_,?_⟩
  · intro auth bank closing sent
    rw [← eq] at sent
    have paid : finish input us ds auth bank = some ⟨t,prices,rs,closing⟩ :=
      CodeC10GuestLedger.accepted.mpr ⟨values.read,scope values,queued,sent⟩
    exact ⟨paid,CodeC10GuestLedger.sound initial paid⟩
  · intro auth bank denied
    have stopped : finish input us ds auth bank = none := by
      simp [finish,settle,values.read,scope values,guard,queued,eq,denied]
    exact ⟨stopped,by rw [stopped]; rfl⟩

theorem paired (h : Aligned Pair us vs) : stage codec ρ input us ops = stage codec ρ input vs ops := by
  have windows : us.map Visit.window = vs.map Visit.window := by
    induction h with
    | nil => rfl
    | cons pair _ tail =>
      simp only [List.map_cons,tail]
      exact congrArg (List.cons · _) (congrArg
        (fun e : CodeC10GuestHistory.Occurrence => CodeC10GuestQueue.Window.mk e.id e.regs) pair.2)
  rw [stage,stage,CodeC10DlmmOperands.unchanged h,windows]

theorem mirrored {j' k' : Invocation} (left : Same j j') (right : Same k k')
    (pass : post codec ρ input j k via ops = some (t,prices)) :
    post codec ρ input j' k' via ops = some (t,prices) := by
  obtain ⟨us,ran,ok⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨vs,more,h⟩ := CodeC10DlmmTrace.mirrored left right ran
  exact Option.bind_eq_some_iff.mpr ⟨_,more,(paired h).symm.trans ok⟩

theorem unchanged {j' k' : Invocation} (left : Same j j') (right : Same k k') :
    post codec ρ input j k via ops = post codec ρ input j' k' via ops := by
  cases pass : post codec ρ input j k via ops with
  | some pair => obtain ⟨_,_⟩ := pair; exact (mirrored left right pass).symm
  | none =>
    cases other : post codec ρ input j' k' via ops with
    | none => rfl
    | some pair =>
      obtain ⟨_,_⟩ := pair
      rw [mirrored left.symm right.symm other] at pass
      contradiction

end SoraSwap.CodeC10DlmmPosting
