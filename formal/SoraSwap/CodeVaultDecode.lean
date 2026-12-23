/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeVaultSelect

/-!
Decode actual host packet arguments and storage operands from one trace.
All RHS expressions refer to the values read before their respective
writes. The directory insertion uses the saved index even though the
counter is already incremented at that point.
-/
namespace SoraSwap.CodeVaultDecode
open CodeVaultMachine (Event Cell Result)
open CodeVaultIndex (Book Index)
open VaultExecution (Call)
open Vault (Config State Request)

variable {n m : Nat}

def claimed (s : State n m) (id : Fin m) :=
  (s.request id).map (·.amount)

def value (b : Book n m) (call : Call m) : Cell → Option Nat
  | .qty =>
    match call with
    | .deposit q | .request _ q => some q
    | _ => none
  | .slot => some b.state.slot
  | .field 14 =>
    match call with
    | .claim id => claimed b.state id
    | _ => none
  | .field 19 => some b.state.pending
  | .field 33 => some b.state.assets
  | .field 34 => some b.state.shares
  | .field 35 => some b.index.next
  | .field 41 => some b.state.delay
  | .lit 11 => some 1
  | .lit 20 => some 2
  | .lit 22 => some 0
  | .calc op l r => do
    let u ← value b call l
    let v ← value b call r
    match op with
    | 0x10105 | 0x10143 => return u+v
    | 0x10144 => return u-v
    | _ => none
  | _ => none

def account (c : Config n) (a : Fin n) : Cell → Option (Fin n)
  | .authority => some a
  | .field 18 => some c.custody
  | _ => none

def asset (c : Config n) : Cell → Option Ledger.Asset
  | .field 16 => some c.underlying
  | .field 32 => some c.share
  | _ => none

def packet (c : Config n) (b : Book n m) (a : Fin n) (call : Call m) :
    Nat → List Cell → Option (Ledger.Op n)
  | 0x2c,[src,dst,coin,units,.raw 0] => do
    return ⟨← asset c coin,.transfer (← account c a src) (← account c a dst) (← value b call units)⟩
  | 0x22,[who,coin,units] => do
    return ⟨← asset c coin,.mint (← account c a who) (← value b call units)⟩
  | 0x23,[who,coin,units] => do
    return ⟨← asset c coin,.burn (← account c a who) (← value b call units)⟩
  | _,_ => none

def writes (log : List Event) : List (Cell × Cell) :=
  log.filterMap fun e => match e with
    | .write k v => some (k,v)
    | _ => none

def packets (log : List Event) : List (Nat × List Cell) :=
  log.filterMap fun e => match e with
    | .payment _ op args => some (op,args)
    | _ => none

def queue (c : Config n) (b : Book n m) (a : Fin n) (call : Call m) (r : Result) :=
  (packets r.log).mapM fun (op,args) => packet c b a call op args

def credit (b : Book n m) (a : Fin n) (q : Nat) (assets shares : Cell) :
    Option (Vault.Event n m × Book n m) := do
  let total ← value b (.deposit q) assets
  let supply ← value b (.deposit q) shares
  return (.deposit a q,⟨{b.state with assets := total, shares := supply},b.index⟩)

def register (b : Book n m) (a : Fin n) (id : Fin m) (q : Nat)
    (shares assets pending due next pos : Cell) : Option (Vault.Event n m × Book n m) := do
  let eval := value b (.request id q)
  let supply ← eval shares
  let total ← eval assets
  let locked ← eval pending
  let slot ← eval due
  let cursor ← eval next
  let i ← eval pos
  let r : Request n := ⟨a,q,slot⟩
  let x : Index m := ⟨cursor,fun j => if j = i then some id else b.index.byIndex j⟩
  let s := {b.state with
    shares := supply, assets := total, pending := locked
    request := fun j => if j = id then some r else b.state.request j
    status := fun j => if j = id then .waiting else b.state.status j}
  return (.request a id q,⟨s,x⟩)

def release (b : Book n m) (a : Fin n) (id : Fin m) (pending : Cell) :
    Option (Vault.Event n m × Book n m) := do
  let q ← claimed b.state id
  let locked ← value b (.claim id) pending
  let s := {b.state with
    pending := locked
    status := fun j => if j = id then .paid else b.state.status j}
  return (.claim a id q,⟨s,b.index⟩)

def storage (b : Book n m) (a : Fin n) :
    Call m → List (Cell × Cell) → Option (Vault.Event n m × Book n m)
  | .deposit q,
      [(.key 33 (.encoded 0 .vault),.encoded 15 assets),
       (.key 34 (.encoded 0 .vault),.encoded 15 shares)] => credit b a q assets shares
  | .request id q,
      [(.key 34 (.encoded 0 .vault),.encoded 15 shares),
       (.key 33 (.encoded 0 .vault),.encoded 15 assets),
       (.key 19 (.encoded 0 .vault),.encoded 15 pending),
       (.key 7 (.encoded 0 .rid),.encoded 8 .authority),
       (.key 13 (.encoded 0 .rid),.encoded 0 .vault),
       (.key 14 (.encoded 0 .rid),.encoded 15 .qty),
       (.key 12 (.encoded 0 .rid),.encoded 10 due),
       (.key 9 (.encoded 0 .rid),.encoded 10 (.lit 11)),
       (.lit 35,.encoded 10 next),
       (.key 39 (.encoded 10 pos),.encoded 0 .rid)] =>
    register b a id q shares assets pending due next pos
  | .claim id,
      [(.key 19 (.encoded 0 (.field 13)),.encoded 15 pending),
       (.key 9 (.encoded 0 .rid),.encoded 10 (.lit 20))] => release b a id pending
  | _,_ => none

end SoraSwap.CodeVaultDecode
