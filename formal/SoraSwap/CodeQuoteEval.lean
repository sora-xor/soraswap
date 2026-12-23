/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeQuoteTable

/-!
Evaluate the extracted program over decoded quantities in units of 10⁻²⁸.
Read-only calls see one consistent state. The model uses exact arithmetic,
the floor semantics of the numeric services and successful structural
reads. It models the explicit rejection branches separately from resource
limits and host errors.
-/
namespace SoraSwap.CodeQuoteEval
open CodeQuoteIR (Expr Program)
open CodeImage (File)
open CodeQuoteTable (program Verified)
open CodeQuoteMachine (extract)
open N3xExecution.Projection (Book Config Context)

structure Inputs where
  field : Nat → Nat
  readable : Nat → Bool
  scale : Nat → Option Nat
  scratch : Nat → Nat → Nat

def tick (scale : Nat) := 10^(28-scale)
def scaleOf (e : Inputs) (asset : Nat) := (e.scale asset).getD 28
def unitOf (e : Inputs) (asset : Nat) := tick (scaleOf e asset)

def flag (value : Bool) := if value then 1 else 0

def equal (a b : Nat) := flag (decide (a = b))
def le (a b : Nat) := flag (decide (a ≤ b))
def lt (a b : Nat) := flag (decide (a < b))

abbrev Table := Nat → Nat → Nat
abbrev Call := Nat → List Nat → Option (List Nat)

def put (t : Table) (pc : Nat) (xs : List Nat) : Table :=
  fun k i => if k = pc then xs[i]?.getD (t k i) else t k i

def eval (e : Inputs) (args : List Nat) (t : Table) : Expr → Nat
  | .num n => n
  | .arg i => args[i]?.getD 0
  | .field k => e.field k
  | .result pc i => t pc i
  | .intAdd x y | .add x y => eval e args t x + eval e args t y
  | .sub x y => eval e args t x - eval e args t y
  | .mul x y => eval e args t x * eval e args t y
  | .dist x y => ((eval e args t x : Int) - (eval e args t y : Int)).natAbs
  | .maximum x y => max (eval e args t x) (eval e args t y)
  | .intEq x y | .eq x y => equal (eval e args t x) (eval e args t y)
  | .intLe x y | .le x y => le (eval e args t x) (eval e args t y)
  | .lt x y => lt (eval e args t x) (eval e args t y)
  | .floor x scale => Pricing.down (eval e args t x) 1 (tick (eval e args t scale))
  | .rounded x m d scale =>
    Pricing.down (eval e args t x * eval e args t m) (eval e args t d) (tick (eval e args t scale))
  | .readable asset => flag (e.readable (eval e args t asset))
  | .hasScale asset => flag (e.scale (eval e args t asset)).isSome
  | .scale asset => scaleOf e (eval e args t asset)

def applyResult (size : Nat) (out : Option (List Nat)) (next : List Nat → Option (List Nat)) :=
  match out with
  | none => none
  | some values => if values.length = size then next values else none

def execute (e : Inputs) (call : Call) (args : List Nat) : Program → Table → Option (List Nat)
  | .abort,_ => none
  | .done xs,t => some (xs.map (eval e args t))
  | .branch test yes no,t =>
    if eval e args t test ≠ 0 then execute e call args yes t else execute e call args no t
  | .invoke pc dst n params next,t =>
    applyResult n (call dst (params.map (eval e args t))) fun values =>
      execute e call args next (put t pc values)

def run (file : File) (e : Inputs) : Nat → Call
  | 0,_,_ => none
  | depth+1,pc,args => do
    let shape ← CodeQuoteIR.shape pc
    guard (args.length = shape.args)
    let body ← extract file pc
    execute e (run file e depth) args body e.scratch

variable {file : File} {pc count : Nat} {e : Inputs} {args : List Nat}

theorem unfoldRun (ok : Verified file) (depth : Nat)
    (arity : (CodeQuoteIR.shape pc).map CodeQuoteIR.Shape.args = some count)
    (size : args.length = count) :
    run file e (depth+1) pc args = execute e (run file e depth) args (program pc) e.scratch := by
  obtain ⟨f,found,eq⟩ := Option.map_eq_some_iff.mp arity
  have body := ok pc (by simp [found])
  simp [run,found,body,size,eq,guard]

theorem flag_test (b : Bool) : (flag b ≠ 0) = (b = true) := by cases b <;> decide

theorem equal_test (a b : Nat) : (equal a b ≠ 0) = (a = b) := by simp [equal,flag_test]
theorem le_test (a b : Nat) : (le a b ≠ 0) = (a ≤ b) := by simp [le,flag_test]
theorem lt_test (a b : Nat) : (lt a b ≠ 0) = (a < b) := by simp [lt,flag_test]

theorem apply_if (n : Nat) (test : Prop) [Decidable test] (values : List Nat)
    (next : List Nat → Option (List Nat)) :
    applyResult n (if test then some values else none) next =
      if test then applyResult n (some values) next else none := by
  split <;> rfl

theorem apply_some (n : Nat) (values : List Nat) (next : List Nat → Option (List Nat))
    (size : values.length = n) : applyResult n (some values) next = next values := by
  simp [applyResult,size]

variable {n : Nat}

def context (c : Config n) (ctx : Context n) (s : Book) (scale : Nat → Option Nat)
    (scratch : Table) : Inputs where
  readable := ctx.readable
  scale := scale
  scratch := scratch
  field
    | 2 => s.basket.total
    | 4 => flag ctx.initialized
    | 22 => c.hub.token
    | 24 => c.hub.a
    | 25 => c.hub.b
    | 26 => c.hub.c
    | 27 => s.basket.a.basket
    | 28 => s.basket.b.basket
    | 29 => s.basket.c.basket
    | 50 => c.mintBps
    | 62 => c.redeemBps
    | 63 => c.target.a
    | 64 => c.target.b
    | 65 => c.target.c
    | 66 => s.tolerance
    | k => scratch 0 k

structure Scales (c : Config n) (scale : Nat → Option Nat) : Prop where
  a : tick ((scale c.hub.a).getD 28) = c.hub.ticks.a
  b : tick ((scale c.hub.b).getD 28) = c.hub.ticks.b
  third : tick ((scale c.hub.c).getD 28) = c.hub.ticks.c
  token : tick ((scale c.hub.token).getD 28) = c.hub.ticks.hub

end SoraSwap.CodeQuoteEval
