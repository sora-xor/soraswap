/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeCoverRules
import SoraSwap.CoverPosted

/-! Compose decoded successful frames in call order. A proposed transfer
goes through ledger admission. A later error discards all staged changes
including the next id, the transfer, and changes to reserved payout. -/
namespace SoraSwap.CodeCoverRuntime
open CodeCoverInputs
open CodeCoverDecode (decode)
open CodeImage (File)
open CoverScan (Table)
open CoverExecution (Config Controls Call State Ticket Terms)
open CoverExecution.Projection (lookup nextId)

inductive Value where
  | unit | integer (id : Nat) | quantity (q : Nat)
  deriving DecidableEq, Repr

structure Receipt (n : Nat) where
  after : State n
  table : Table
  payment : Ledger.Op n
  value : Value

variable {n : Nat}

def send (file : File) (c : Config n) (auth : Ledger.Admit n) (s : State n)
    (src dst : Fin n) (q : Nat) : Option (Ledger.State n × Ledger.Op n) := do
  let _ ← decode file .move (self src dst)
  let op : Ledger.Op n := ⟨c.asset,.transfer src dst q⟩
  let out ← Ledger.step auth s.ledger op
  return (out,op)

def fund (file : File) (c : Config n) (auth : Ledger.Admit n) (s : State n)
    (b : Table) (actor : Fin n) (q : Nat) : Option (Receipt n) := do
  let _ ← decode file .fund (amount q)
  let (out,op) ← send file c auth s actor c.vault q
  return ⟨{s with ledger := out},b,op,.unit⟩

def surplus (file : File) (c : Config n) (auth : Ledger.Admit n) (s : State n)
    (b : Table) (actor dst : Fin n) (q : Nat) : Option (Receipt n) := do
  let _ ← decode file .ownerCheck (owner c actor)
  let _ ← decode file .withdraw (withdraw c s q)
  let _ ← decode file .balance constant
  let (out,op) ← send file c auth s c.vault dst q
  return ⟨{s with ledger := out},b,op,.unit⟩

def issue (actor : Fin n) (now : Nat) (a : Terms) : Ticket n :=
  {owner := actor, terms := a, status := 1, opened := now, ready := 0, paid := 0,
   track := {armed := false,start := 0,elapsed := 0,count := 0,last := -1,price := 0,attestation := 0}}

def insert (b : Table) (id : Nat) : Table :=
  let i := b.count + 1
  ⟨i,fun j => if j = i then id else b.slot j,fun key => if key = id then i else b.index key⟩

def buy (file : File) (g : Definition) (c : Config n) (k : Controls n)
    (auth : Ledger.Admit n) (s : State n) (b : Table) (actor : Fin n)
    (now : Nat) (a : Terms) : Option (Receipt n) := do
  let explicit ← decode file .register (sale g c k s a)
  guard (explicit = g.scale.isSome)
  let _ ← decode file .balance constant
  let _ ← decode file .balance constant
  let id := nextId s
  let (out,op) ← send file c auth s actor c.vault a.premium
  let v := {s with
    ledger := out, reserved := s.reserved + a.payout,
    premiums := s.premiums + a.premium, live := s.live + 1, book := s.book ++ [issue actor now a]}
  return ⟨v,insert b id,op,.integer id⟩

def clear (b : Table) (id : Nat) (shift : Bool) : Table :=
  let i := b.index id
  let moved := b.slot b.count
  let slot := if shift then fun j => if j = i then moved else b.slot j else b.slot
  let index := if shift then fun key => if key = moved then i else b.index key else b.index
  ⟨b.count - 1,fun j => if j = b.count then 0 else slot j,fun key => if key = id then 0 else index key⟩

def settle (file : File) (c : Config n) (auth : Ledger.Admit n) (s : State n)
    (b : Table) (id : Nat) (x : Ticket n) : Option (Receipt n) := do
  let _ ← decode file .pay (payout x)
  let q := x.terms.payout
  let (out,op) ← send file c auth s c.vault x.owner q
  let shift ← decode file .close (closure s b id x)
  let y := {x with status := 3,paid := q}
  let v := {s with
    ledger := out,reserved := s.reserved - q,live := s.live - 1,
    book := s.book.set (id - 1) y, settled := s.settled + q}
  return ⟨v,clear b id shift,op,.quantity q⟩

def collect (file : File) (c : Config n) (auth : Ledger.Admit n) (s : State n)
    (b : Table) (actor : Fin n) (now id : Nat) (push : Bool) : Option (Receipt n) := do
  let _ ← decode file .existsCheck (present s id)
  let x ← lookup s id
  let _ ← decode file (if push then .push else .route) (claim c s actor now x)
  unless push do
    let _ ← decode file .balance constant
  settle file c auth s b id x

def run (file : File) (g : Definition) (c : Config n) (k : Controls n)
    (auth : Ledger.Admit n) (s : State n) (b : Table) (actor : Fin n) (now : Nat) :
    Call n → Option (Receipt n)
  | .fund q => fund file c auth s b actor q
  | .withdraw dst q => surplus file c auth s b actor dst q
  | .buy a => buy file g c k auth s b actor now a
  | .claim id push => collect file c auth s b actor now id push
  | .observe .. | .expire .. => none

end SoraSwap.CodeCoverRuntime
