/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBridgeDecode

/-!
Decode each ordered list of writes and the return cell. An absent
NextOutboundNonce means one. An absent AssetLockedTotal means zero.
The key for the reserve is the key read from RouteAssetKey.
-/
namespace SoraSwap.CodeBridgeStore
open CodeBridgeMachine (Cell Result)
open CodeBridgeDecode (Proposal payment writes)
open CodeBridgeSelect (Registration)
open Settlement (Registry Call State)
open BridgeCustody (Book)

variable {n : Nat}

def register (s : Book n) (r : Registration n) (out : Result) : Option (Proposal n (Book n)) := do
  let .returned (.raw 0) := out.final | none
  let op ← payment (.listing r) out.log
  match writes out.log with
  | [(.key 22 (.encoded 3 .assetKey),.encoded 31 .asset),
     (.key 23 (.encoded 3 .assetKey),.encoded 19 .authority),
     (.key 33 (.encoded 3 .assetKey),.encoded 14 .domain),
     (.key 28 (.encoded 3 .assetKey),.encoded 14 .decimals),
     (.key 54 (.encoded 3 .assetKey),.encoded 35 (.field 46))] =>
    let item : BridgeCustody.Listing n := ⟨r.asset,r.caller,r.home,r.decimals,r.fee⟩
    return ⟨op,fun l => ⟨l,fun i => if i = r.key then some item else s.entries i⟩,none⟩
  | _ => none

def nonce (s : State n) (e : Call n) : Cell → Option Nat
  | .lit 16 => some 1
  | .field 48 => some (s.nextNonce e.route)
  | _ => none

def reserve (s : State n) (k : Nat) : Cell → Option Nat
  | .lit 36 => some 0
  | .field 34 => some (s.locked k)
  | _ => none

def balances (c : Registry n) (s : State n) (e : Call n) (xs : List (Cell × Cell)) :
    Option ((Nat → Nat) × List (Cell × Cell)) := do
  let k := c.key e.route
  match xs with
  | (.key 34 (.encoded 3 (.field 4)),.encoded 35 (.calc 0x10143 held .qty)) :: rest =>
    guard e.outgoing
    let amount ← reserve s k held
    return (fun j => if j = k then amount + e.amount else s.locked j,rest)
  | (.key 34 (.encoded 3 (.field 4)),.encoded 35 (.calc 0x10144 (.field 34) .qty)) :: rest =>
    guard (!e.outgoing)
    return (fun j => if j = k then s.locked k - e.amount else s.locked j,rest)
  | _ => return (s.locked,xs)

def relay (c : Registry n) (s : State n) (e : Call n) (out : Result) :
    Option (Proposal n (State n)) := do
  let .returned v := out.final | none
  let op ← payment (.relay c e) out.log
  let (locked,xs) ← balances c s e (writes out.log)
  match e.direction,xs with
  | .send sender remote,
    [(.key 47 (.encoded 3 .id),.encoded 3 .route),
     (.key 49 (.encoded 3 .id),.encoded 19 .authority),
     (.key 50 (.encoded 3 .id),.encoded 3 .remote),
     (.key 51 (.encoded 3 .id),.encoded 35 .qty),
     (.key 52 (.encoded 3 .id),.encoded 14 seq),
     (.key 53 (.encoded 3 .id),.encoded 14 (.lit 16)),
     (.key 48 (.encoded 3 .route),.encoded 14 (.calc 0x10105 before (.lit 16)))] =>
    guard (v = seq ∧ before = seq)
    let value ← nonce s e seq
    let record : Settlement.Outbound n := ⟨e.route,sender,remote,e.amount,value⟩
    return ⟨op,fun l => {s with
      ledger := l
      locked
      nextNonce := fun j => if j = e.route then value + 1 else s.nextNonce j
      outbound := fun i => if i = e.id then some record else s.outbound i},some value⟩
  | .receive ..,[(.key 40 (.encoded 3 .id),.encoded 14 (.lit 16))] =>
    guard (v = .raw 0)
    return ⟨op,fun l => {s with
      ledger := l
      locked
      consumed := fun i => if i = e.id then true else s.consumed i},none⟩
  | _,_ => none

end SoraSwap.CodeBridgeStore
