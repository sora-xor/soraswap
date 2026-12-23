/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBasketTable

/-!
Interpret the extracted callers. Values are decoded at their public
types. Only the tolerance argument is signed. State and ledger writes
are pending until the entire batch succeeds.
-/
namespace SoraSwap.CodeBasketEval
open CodeBasketMachine (Path Event)
open CodeBasketTable (read)
open CodeBasketFields (Method)
open CodeQuoteIR (Expr)
open CodeQuoteEval (Inputs Table eval put)
open CodeImage (File)
open N3xExecution.Projection (Config Context Book Plan Input)

variable {n : Nat}

structure Receipt (n : Nat) where
  writes : List (Nat × Nat)
  ops : List (Ledger.Op n)
  result : Nat

def method : Input n → Method
  | .deposit .. => .deposit
  | .burn _ => .burn
  | .claimFees _ => .claim
  | .tolerance _ => .tolerance

def arguments : Input n → List Int
  | .deposit x y z => [x,y,z]
  | .burn q => [q]
  | .claimFees a => [a.val]
  | .tolerance bps => [bps]

def extended (e : Inputs) (c : Config n) (ctx : Context n) (s : Book) : Inputs :=
  {e with field := fun
    | 0 => ctx.actor.val
    | 9 => c.hub.vault.val
    | 11 => c.owner.val
    | 30 => s.basket.a.fees
    | 31 => s.basket.b.fees
    | 32 => s.basket.c.fees
    | 33 => s.redeemFees
    | 47 => s.mintFees
    | i => e.field i}

def value (e : Inputs) (args : List Int) (t : Table) :=
  eval e (args.map Int.toNat) t

def signed (e : Inputs) (args : List Int) (t : Table) : Expr → Int
  | .arg i => args[i]?.getD 0
  | a => value e args t a

def test (e : Inputs) (args : List Int) (t : Table) : Expr → Bool
  | .intLe a b => decide (signed e args t a ≤ signed e args t b)
  | cond => decide (value e args t cond ≠ 0)

/-- The account guards have only a comparison followed by a unit return.
    No write or call can be absorbed into either of them. -/
def guardCall (e : Inputs) (args : List Nat) : Path → Option (List Nat)
  | [.require cond,.done (.num 0)] =>
    if eval e args e.scratch cond ≠ 0 then some [0] else none
  | [.forbid cond,.done (.num 0)] =>
    if eval e args e.scratch cond ≠ 0 then none else some [0]
  | _ => none

def dispatch (file : File) (quote e : Inputs) (depth : Nat) (pc : Nat) (args : List Nat) :=
  if pc = 63 ∨ pc = 100 then (read file pc).bind (guardCall e args)
  else CodeQuoteEval.run file quote (depth+3) pc args

def emit (ops : List (Ledger.Op n)) (r : Receipt n) : Receipt n :=
  { r with ops := ops ++ r.ops }

def write (k v : Nat) (r : Receipt n) : Receipt n :=
  { r with writes := (k,v)::r.writes }

def receive (count : Nat) (out : Option (List Nat)) (next : List Nat → Option (Receipt n)) :=
  match out with
  | none => none
  | some xs => if xs.length = count then next xs else none

def account (v : Nat) : Option (Fin n) := if h : v < n then some ⟨v,h⟩ else none

def execute (e : Inputs) (args : List Int) (call : CodeQuoteEval.Call) :
    Path → Table → Option (Receipt n)
  | [.done a],t => some ⟨[],[],value e args t a⟩
  | .require b :: tail,t =>
    if test e args t b then execute e args call tail t else none
  | .forbid b :: tail,t =>
    if test e args t b then none else execute e args call tail t
  | .call i dst count xs :: tail,t =>
    receive count (call dst (xs.map (value e args t))) fun out =>
      execute e args call tail (put t i out)
  | .save _ k a :: tail,t => (execute e args call tail t).map (write k (value e args t a))
  | .mint _ dst k q :: tail,t => do
    let who ← account (value e args t dst)
    let op := Ledger.Op.mk (value e args t k) (.mint who (value e args t q))
    (execute e args call tail t).map (emit [op])
  | .burn _ src k q :: tail,t => do
    let who ← account (value e args t src)
    let op := Ledger.Op.mk (value e args t k) (.burn who (value e args t q))
    (execute e args call tail t).map (emit [op])
  | .send _ src dst k q :: tail,t => do
    let a ← account (value e args t src)
    let b ← account (value e args t dst)
    let ops := N3xLedger.move (value e args t k) a b (value e args t q)
    (execute e args call tail t).map (emit ops)
  | _,_ => none

def stage (file : File) (c : Config n) (ctx : Context n) (s : Book) (sc : Nat → Option Nat)
    (t : Table) (depth : Nat) (k : Input n) : Option (Receipt n) :=
  let base := CodeQuoteEval.context c ctx s sc t
  let e := extended base c ctx s
  if ctx.assetOps then do
    let path ← read file (method k).pc
    execute e (arguments k) (dispatch file base e depth) path t
  else none

def fields (k : Input n) (s : Book) :=
  let b := s.basket
  let fees := [(30,b.a.fees),(31,b.b.fees),(32,b.c.fees)]
  let legs := [(27,b.a.basket),(28,b.b.basket),(29,b.c.basket)]
  match k with
  | .deposit .. => legs ++ fees ++ [(2,b.total),(47,s.mintFees)]
  | .burn _ => legs ++ fees ++ [(33,s.redeemFees),(2,b.total)]
  | .claimFees _ => fees
  | .tolerance _ => [(66,s.tolerance)]

def expected (k : Input n) (p : Plan n) : Receipt n :=
  ⟨fields k p.book,p.ops,p.result.getD 0⟩

def run (file : File) (c : Config n) (ctx : Context n) (s : Book) (l : Ledger.State n)
    (sc : Nat → Option Nat) (t : Table) (depth : Nat) (k : Input n) := do
  let out ← stage file c ctx s sc t depth k
  let m ← Ledger.run ctx.auth l out.ops
  return (out,m)

end SoraSwap.CodeBasketEval
