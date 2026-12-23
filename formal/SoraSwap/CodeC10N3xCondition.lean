/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xMachine

/-!
Derive the branch condition from register provenance. Arithmetic
expressions are already covered by Agrees. Immediate and negated
conditions have no scalar expression, so a separate, checked schedule
tracks each such register through the machine steps that produced it.
-/
namespace SoraSwap.CodeC10N3xCondition
open CodeC10Image (File text)
open CodeC10Control (instruction)
open CodeC10Memory (Word State Image Models)
open CodeC10N3xABI (read simple prologue)
open CodeC10N3xDynamic (sh)
open CodeC10N3xPath (Node Edge)
open CodeC10N3xMachine (Action Event)
open CodeC10N3xLineage (Agrees quantity valueAt)
open CodeC10N3xEntry (arrived stage)
open CodeC10N3xAmounts (inputsReady)
open CodeC10N3xCompute (step)
open CodeC10N3xControl (Condition)
open CodeQuoteMachine (Step)
open CodeQuoteCalls (Order)
open CodeQuotePlan (Request)
open CodeQuoteEval (Inputs Table Call eval)

variable {f : File} {o : Order} {p u : Node} {s t first : State}
  {e : Inputs} {r : Request} {sub : Call} {b : Word} {decode : Word → Option Nat}
  {z y : Image} {event : Event} {i j op x d n : Nat} {delta : Int} {q : CodeQuoteIR.Expr}

/-- Register zero is architectural. Only Boolean scalar registers require
unboxed bits. Quantity handles may encode zero or one in other ways. -/
structure Canonical (decode : Word → Option Nat) (p : Node) (s : State) : Prop where
  zero : s.reg 0 = 0
  bit : ∀ x < 32, ∀ q, p.state.reg x = .value q → q.boolean = true →
    ∀ n ≤ 1, decode (s.reg x) = some n → s.reg x = BitVec.ofNat 64 n

/-- Hints for tracking boolean constants and negations. The scan checks
the incoming data at every selected point and both arms of every fork.
A missing hint at a branch is allowed only for a direct scalar. -/
def watch : Nat → Option Nat
  | 1992 | 2002 | 2012 => some 6
  | 2084 | 2087 | 2266 | 2341 => some 22
  | 2085 => some 21
  | 2088 | 2089 => some 20
  | 2090 => some 3
  | 2136 => some 2
  | 2267 | 2268 | 2342 => some 19
  | 2269 => some 5
  | 2683 | 2693 | 2703 | 2734 => some 7
  | _ => none

def Holds (e : Inputs) (r : Request) (tab : Table) (s : State) (d : Nat) :
    CodeQuoteIR.Word → Prop
  | .immediate n => n ≤ 1 ∧ s.reg d = BitVec.ofNat 64 n
  | .negated q => s.reg d ≠ 0 ↔ eval e r.args tab q = 0
  | _ => True

def Tracked (e : Inputs) (r : Request) (p : Node) (s : State) :=
  ∀ d, watch p.pc = some d → Holds e r p.table s d (p.state.reg d)

def available (f : File) (i : Nat) (a : CodeQuoteIR.State) :=
  match read f i with
  | some (.branch _ x 0 _) =>
    match a.reg x with
    | .value _ => true
    | _ => decide (watch i = some x)
  | _ => true

def immediate (f : File) (i : Nat) (a : CodeQuoteIR.State) (d n : Nat) :=
  decide (n ≤ 1 ∧ read f i = some (.immediate 0x20 d 0 (.ofNat n))) ||
  decide (CodeC10Authority.changes (CodeFlow.fetch (text f) i) d = false ∧
    watch i = some d ∧ a.reg d = .immediate n) ||
  (watch i).any fun x => decide (
    (read f i = some (.immediate 0x20 d x 0) ∧ a.reg x = .immediate n) ∨
    (read f i = some (.immediate 0x23 d x 1) ∧
      ((n = 0 ∧ a.reg x = .immediate 1) ∨ (n = 1 ∧ a.reg x = .immediate 0))))

def follows (f : File) (i : Nat) (a : CodeQuoteIR.State) (d : Nat) :
    CodeQuoteIR.Word → Bool
  | .immediate n => immediate f i a d n
  | .negated q =>
    match read f i with
    | some (.immediate 0x23 dest x 1) =>
      decide (d = dest ∧ a.reg x = .value q ∧ q.boolean = true)
    | _ => false
  | _ => true

def inspect (f : File) (i : Nat) (a : CodeQuoteIR.State) (st : Step) :=
  available f i a && match st with
  | .next j t => match watch j with
    | none => true
    | some d => follows f i a d (t.reg d)
  | .fork _ j k _ => (watch j).isNone && (watch k).isNone
  | .invoke .. => (watch (i+1)).isNone
  | .stop _ => true

def scan (f : File) (o : Order) : Nat → Nat → CodeQuoteIR.State → Bool
  | 0,_,_ => false
  | fuel+1,i,a =>
    match step f (sh o) i a with
    | none => false
    | some st => inspect f i a st && match st with
      | .next j t => scan f o fuel j t
      | .fork _ j k t => scan f o fuel j t && scan f o fuel k t
      | .invoke _ _ _ t => scan f o fuel (i+1) t
      | .stop _ => true

def audit (f : File) (o : Order) :=
  scan f o 500 (inputsReady o) (stage o (prologue o).length)

def check (f : File) := audit f .burn && audit f .mint

def Visited (f : File) (o : Order) (p : Node) :=
  ∃ fuel, scan f o fuel p.pc p.state = true

theorem begin (ok : audit f o = true) (tab : Table) :
    Visited f o (arrived o tab) := by
  refine ⟨500,?_⟩
  simp only [arrived,CodeC10N3xEntry.node,(CodeC10N3xEntry.shape o).1]
  exact ok

theorem initial (e : Inputs) (r : Request) (tab : Table) (s : State) :
    Tracked e r (arrived r.order tab) s := by
  intro d marked
  rw [CodeC10N3xEntry.first] at marked
  have none : watch (inputsReady r.order) = Option.none := by cases r.order <;> decide +kernel
  rw [none] at marked
  contradiction

theorem inspected (visited : Visited f r.order p)
    (edge : Edge f (sh r.order) e sub r.args p u) :
    available f p.pc p.state = true ∧ Visited f r.order u ∧
    ∀ d, watch u.pc = some d →
      u.table = p.table ∧ follows f p.pc p.state d (u.state.reg d) = true := by
  obtain ⟨fuel,hit⟩ := visited
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    cases edge with
    | next h =>
      simp only [scan,h,inspect,Bool.and_eq_true] at hit
      refine ⟨hit.1.1,⟨fuel,hit.2⟩,fun d marked => ⟨rfl,?_⟩⟩
      simpa only [marked] using hit.1.2
    | branch h =>
      simp only [scan,h,inspect,Bool.and_eq_true,Option.isNone_iff_eq_none] at hit
      refine ⟨hit.1.1,⟨fuel,?_⟩,?_⟩
      · simp only
        split
        · exact hit.2.1
        · exact hit.2.2
      · intro d marked
        simp only at marked
        split at marked
        · rw [hit.1.2.1] at marked
          contradiction
        · rw [hit.1.2.2] at marked
          contradiction
    | invoke h =>
      simp only [scan,h,inspect,Bool.and_eq_true,Option.isNone_iff_eq_none] at hit
      refine ⟨hit.1.1,⟨fuel,hit.2⟩,fun d mark => ?_⟩
      have absent := hit.1.2
      simp only at mark
      rw [absent] at mark
      contradiction

theorem boolean (isBit : q.boolean = true) (e : Inputs) (args : List Nat) (tab : Table) :
    eval e args tab q ≤ 1 := by
  have bound (v : Bool) : CodeQuoteEval.flag v ≤ 1 := by cases v <;> decide
  cases q <;> simp [CodeQuoteIR.Expr.boolean] at isBit
  all_goals exact bound _

theorem rawValue (raw : Canonical decode p s) (prior : Agrees e r b decode p s)
    (bound : x < 32) (source : p.state.reg x = .value q) (isBit : q.boolean = true) :
    (eval e r.args p.table q = 0 ∧ s.reg x = 0) ∨
    (eval e r.args p.table q = 1 ∧ s.reg x = 1) := by
  have key : quantity e r p (.reg x) = some (eval e r.args p.table q) := by
    simp [quantity,valueAt,source,bound,CodeQuoteIR.Word.expr]
  have range := boolean isBit e r.args p.table
  have word := raw.bit x bound q source isBit _ range (prior _ _ key)
  have either : eval e r.args p.table q = 0 ∨ eval e r.args p.table q = 1 := by omega
  rcases either with h | h
  · exact .inl ⟨h,by rw [word,h]; rfl⟩
  · exact .inr ⟨h,by rw [word,h]; rfl⟩

theorem register (code : read f i = some (.branch op x 0 delta)) : x < 32 := by
  unfold CodeC10N3xABI.read CodeC10Word.decode at code
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp code
  obtain ⟨fmt,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  change some _ = some _ at rest
  have eq := Option.some.inj rest
  cases fmt <;> simp [CodeC10Word.unpack,CodeC10Word.rd] at eq
  omega

theorem condition (visited : Visited f r.order p)
    (tracked : Tracked e r p s) (raw : Canonical decode p s)
    (prior : Agrees e r b decode p s) (edge : Edge f (sh r.order) e sub r.args p u)
    (read : CodeC10N3xABI.read f p.pc = some (.branch op x 0 delta))
    (flow : instruction (text f) p.pc = .branch j) :
    Condition e r.args p s x := by
  obtain ⟨_,_,word,test,_⟩ := CodeC10N3xControl.conditional edge flow
  cases Option.some.inj (read.symm.trans word)
  have hint := (inspected visited edge).1
  simp only [available,read] at hint
  simp only [CodeC10N3xCompute.branch,Option.bind_eq_bind,Option.pure_def,
    Option.bind_eq_some_iff] at test
  obtain ⟨_,_,test⟩ := test
  unfold Condition
  split at test <;> first | contradiction | skip
  · rename_i n source
    simp [source] at hint
    have value := tracked x hint
    rw [source,Holds] at value
    rw [source]
    have cases' : n = 0 ∨ n = 1 := by omega
    rcases cases' with rfl | rfl <;> simp [value.2]
  · rename_i term source
    obtain ⟨_,ok,_⟩ := Option.bind_eq_some_iff.mp test
    have yes : term.boolean = true := by simpa [guard] using ok
    rw [source]
    rcases rawValue raw prior (register read) source yes with ⟨bit,v⟩|⟨bit,v⟩ <;>
      simp [bit,v]
  · rename_i term source
    simp [source] at hint
    have value := tracked x hint
    rw [source,Holds] at value
    rw [source]
    exact value

theorem flip (action : Action f e r sub b decode first p u s z event t y)
    (code : read f p.pc = some (.immediate 0x23 d x 1)) :
    t.reg d = s.reg x ^^^ 1 := by
  have normal : instruction (text f) p.pc = .next := by
    unfold CodeC10N3xABI.read at code
    rw [instruction,CodeC10Control.control,code]
    rfl
  cases action with
  | plain h => simp [simple,code] at h
  | negate h =>
    rw [code] at h
    cases h
    simp [CodeC10Memory.setReg]
  | literal h | service h => simp [code] at h
  | branch h | jump h | resume h => rw [normal] at h; contradiction

theorem constant (tracked : Tracked e r p s) (raw : Canonical decode p s)
    (action : Action f e r sub b decode first p u s z event t y)
    (effect : CodeC10N3xBody.Effect f r.order b p.pc s t)
    (ok : immediate f p.pc p.state d n = true) :
    n ≤ 1 ∧ t.reg d = BitVec.ofNat 64 n := by
  have old {x v : Nat} (mark : watch p.pc = some x)
      (eq : p.state.reg x = .immediate v) : v ≤ 1 ∧ s.reg x = BitVec.ofNat 64 v := by
    have known := tracked x mark
    rw [eq] at known
    exact known
  simp only [immediate,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with (⟨limit,code⟩ | ⟨unchanged,mark,eq⟩) | src
  · have next := effect.simpleStep (.add d 0 (.ofNat n)) (by simp [simple,code])
    exact ⟨limit,by simp [next,CodeC10Memory.exec,CodeC10Memory.setReg,raw.zero]⟩
  · rw [effect.regs _ unchanged]
    exact old mark eq
  · cases mark : watch p.pc with
    | none => simp [mark] at src
    | some x =>
      simp only [mark,Option.any_some,decide_eq_true_eq] at src
      rcases src with ⟨code,eq⟩ | ⟨code,either⟩
      · have next := effect.simpleStep (.add d x 0) (by simp [simple,code])
        simpa [next,CodeC10Memory.exec,CodeC10Memory.setReg] using old mark eq
      · rw [flip action code]
        rcases either with ⟨rfl,eq⟩|⟨rfl,eq⟩ <;> rw [(old mark eq).2] <;> decide

theorem advance (visited : Visited f r.order p)
    (tracked : Tracked e r p s) (raw : Canonical decode p s)
    (prior : Agrees e r b decode p s) (edge : Edge f (sh r.order) e sub r.args p u)
    (action : Action f e r sub b decode first p u s z event t y)
    (model : Models s z) (valid : s.valid = true) :
    Visited f r.order u ∧ Tracked e r u t := by
  obtain ⟨_,progress,hints⟩ := inspected visited edge
  refine ⟨progress,fun d mark => ?_⟩
  obtain ⟨same,ok⟩ := hints d mark
  rw [same]
  cases tag : u.state.reg d <;> rw [tag] at ok
  case immediate =>
    exact constant tracked raw action (CodeC10N3xMachine.agrees edge model valid action).1 ok
  case negated q =>
    rw [follows] at ok
    split at ok
    · rename_i dest x code
      obtain ⟨rfl,source,bit⟩ := of_decide_eq_true ok
      have small := (CodeC10N3xOrdinary.registers code).1
      rw [Holds,flip action code]
      rcases rawValue raw prior small source bit with ⟨val,word⟩ | ⟨val,word⟩ <;>
        rw [val,word] <;> decide
    · contradiction
  all_goals trivial

end SoraSwap.CodeC10N3xCondition
