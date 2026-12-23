/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeVaultDecode

/-!
Decode an ordered proposal before touching the ledger. This module
computes the ledger batch and each resulting field from the operands,
independently of VaultExecution.Projection.
-/
namespace SoraSwap.CodeVaultPost
open CodeVaultMachine (Result Path Delay)
open CodeVaultSpec (spec)
open CodeVaultDecode (storage queue writes packets claimed)
open CodeVaultSelect (effective)
open CodeVaultIndex (Book append)
open VaultExecution (Call)
open Vault (Config Event Request)

variable {n m : Nat}

structure Proposal (n m : Nat) where
  event : Event n m
  ops : List (Ledger.Op n)
  book : Book n m

def stage (c : Config n) (b : Book n m) (a : Fin n) (call : Call m) (r : Result) :
    Option (Proposal n m) := do
  guard (r.final = .returned)
  let ops ← queue c b a call r
  let (e,d) ← storage b a call (writes r.log)
  return ⟨e,ops,d⟩

def settle (auth : Ledger.Admit n) (b : Book n m) (p : Proposal n m) :
    Option (Event n m × Book n m) := do
  let out ← Ledger.run auth b.state.ledger p.ops
  return (p.event,⟨{p.book.state with ledger := out},p.book.index⟩)

def deposit (c : Config n) (b : Book n m) (a : Fin n) (q : Nat) : Proposal n m :=
  ⟨.deposit a q,[⟨c.underlying,.transfer a c.custody q⟩,⟨c.share,.mint a q⟩],
   ⟨{b.state with assets := b.state.assets+q, shares := b.state.shares+q},b.index⟩⟩

def request (c : Config n) (b : Book n m) (a : Fin n) (id : Fin m) (q slots : Nat) :
    Proposal n m :=
  let s := {b.state with
    shares := b.state.shares-q, assets := b.state.assets-q, pending := b.state.pending+q
    request := fun i => if i = id then some ⟨a,q,b.state.slot+slots⟩ else b.state.request i
    status := fun i => if i = id then .waiting else b.state.status i}
  ⟨.request a id q,[⟨c.share,.burn a q⟩],⟨s,append b.index id⟩⟩

def claim (c : Config n) (b : Book n m) (a : Fin n) (id : Fin m) (q : Nat) : Proposal n m :=
  let s := {b.state with
    pending := b.state.pending-q
    status := fun i => if i = id then .paid else b.state.status i}
  ⟨.claim a id q,[⟨c.underlying,.transfer c.custody a q⟩],⟨s,b.index⟩⟩

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable (c : Config n) (b : Book n m) (a : Fin n) (id : Fin m) (q : Nat)

theorem credited :
    stage c b a (.deposit q) (spec .deposit) = some (deposit c b a q) := by rfl

theorem registered (scale : Bool) (d : Delay) :
    stage c b a (.request id q) (spec (.request scale d)) =
      some (request c b a id q (effective d b.state.delay)) := by
  cases d <;> rfl

theorem released (ready : Bool) {r : Request n} (found : b.state.request id = some r) :
    stage c b a (.claim id) (spec (.claim ready)) = some (claim c b a id r.amount) := by
  have get : claimed b.state id = some r.amount := by simp [claimed,found]
  have pack : packets (spec (.claim ready)).log =
      [(0x2c,[.field 18,.authority,.field 16,.field 14,.raw 0])] := by cases ready <;> rfl
  have rows : storage b a (.claim id) (writes (spec (.claim ready)).log) =
      CodeVaultDecode.release b a id (.calc 0x10144 (.field 19) (.field 14)) := by
    cases ready <;> rfl
  have ret : (spec (.claim ready)).final = .returned := rfl
  simp [stage,ret,guard,queue,pack,rows,CodeVaultDecode.packet,CodeVaultDecode.account,
    CodeVaultDecode.asset,CodeVaultDecode.release,CodeVaultDecode.value,get,claim]

theorem clean_abort (p : Path) (stop : (spec p).final ≠ .returned) :
    packets (spec p).log = [] ∧ writes (spec p).log = [] := by
  cases p <;> (try cases ‹Bool›) <;> (try cases ‹Delay›) <;>
    first | exact (stop rfl).elim | exact ⟨rfl,rfl⟩

theorem rejected (op : Call m) (r : Result) (stop : r.final ≠ .returned) :
    stage c b a op r = none := by simp [stage,guard,stop]

end SoraSwap.CodeVaultPost
