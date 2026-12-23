/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBridgeSelect

/-! Resolve the host packets using the authenticated caller and the
asset and vault bound to the route. Distinguish a missing packet from
failed decoding. The transfer scope must be zero. -/
namespace SoraSwap.CodeBridgeDecode
open CodeBridgeMachine (Cell Event Result)
open CodeBridgeSelect (Registration)
open Settlement (Registry Call)
open Ledger (Op Asset)

variable {n : Nat}

inductive Frame (n : Nat) where
  | listing (r : Registration n)
  | relay (c : Registry n) (e : Call n)

def account : Frame n → Cell → Option (Fin n)
  | .listing r,.authority => some r.caller
  | .listing r,.field 37 => some r.treasury
  | .relay _ e,.authority => some (match e.direction with
    | .send a _ | .receive a _ => a)
  | .relay _ e,.recipient => match e.direction with
    | .receive _ a => some a
    | _ => none
  | .relay c e,.field 59 => some (c.vault (c.key e.route))
  | _,_ => none

def asset : Frame n → Cell → Option Asset
  | .listing r,.field 45 => some r.coin
  | .relay c e,.field 57 => some (c.asset (c.key e.route))
  | _,_ => none

def quantity : Frame n → Cell → Option Nat
  | .listing r,.field 46 => some r.fee
  | .relay _ e,.qty => some e.amount
  | _,_ => none

def packets (log : List Event) := log.filterMap fun e => match e with
  | .payment pc op args => some (pc,op,args)
  | _ => none

def writes (log : List Event) := log.filterMap fun e => match e with
  | .write k v => some (k,v)
  | _ => none

def decode (f : Frame n) : Nat × Nat × List Cell → Option (Op n)
  | (3263,0x2c,[src,dst,coin,q,.raw 0]) => do
    return ⟨← asset f coin,.transfer (← account f src) (← account f dst) (← quantity f q)⟩
  | (2013,0x22,[dst,coin,q]) => do
    return ⟨← asset f coin,.mint (← account f dst) (← quantity f q)⟩
  | (2694,0x23,[src,coin,q]) => do
    return ⟨← asset f coin,.burn (← account f src) (← quantity f q)⟩
  | _ => none

def payment (f : Frame n) (log : List Event) : Option (Option (Op n)) :=
  match packets log with
  | [] => some none
  | [item] => (decode f item).map some
  | _ => none

structure Proposal (n : Nat) (α : Type) where
  op : Option (Op n)
  save : Ledger.State n → α
  result : Option Nat

def post {α : Type} (auth : Ledger.Admit n) (l : Ledger.State n) (p : Proposal n α) :=
  (Settlement.effect auth l p.op).map fun out => (p.save out,p.result)

def clean (p : CodeBridgeMachine.Path) :=
  let r := CodeBridgeSpec.spec p
  match r.final with
  | .aborted _ _ => (packets r.log).isEmpty && (writes r.log).isEmpty
  | .returned _ => decide ((packets r.log).length ≤ 1)

set_option maxRecDepth 16384 in
theorem checked : CodeBridgeSpec.paths.all clean = true := by decide +kernel

theorem aborted (p : CodeBridgeMachine.Path) {i j : Nat}
    (failed : (CodeBridgeSpec.spec p).final = .aborted i j) :
    packets (CodeBridgeSpec.spec p).log = [] ∧ writes (CodeBridgeSpec.spec p).log = [] := by
  have h := List.all_eq_true.mp checked p (CodeBridgeSpec.exhaustive p)
  simpa [clean,failed] using h

end SoraSwap.CodeBridgeDecode
