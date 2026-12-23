/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeVaultTrace
import SoraSwap.CodeVaultIndex
import SoraSwap.VaultJournal

/-!
Interpret comparison results against a single registered vault. The
optional scale descriptor defaults to 28. The delay descriptor distinguishes
an explicit one from the implicit one. Calls have a consistent view of
storage and the authenticated caller during the transaction.
-/
namespace SoraSwap.CodeVaultSelect
open Vault (State Config Request Status quantum)
open VaultExecution (Call)
open CodeVaultMachine (Path Delay)

variable {n m : Nat}

structure Encoding where
  scale : Bool
  delay : Delay
  deriving DecidableEq

def effective (d : Delay) (stored : Nat) :=
  match d with
  | .sync => 0
  | .defaultOne => 1
  | .configured => stored

structure Accurate (z : Encoding) (c : Config n) (s : State n m) : Prop where
  fallback : z.scale = false → c.scale.val = 28
  asyncFlag : (z.delay = .sync ↔ c.asynchronous = false)
  slots : effective z.delay s.delay = s.delay

def canonical (c : Config n) : Encoding :=
  ⟨true,if c.asynchronous then .configured else .sync⟩

theorem represented {c : Config n} {s : State n m} (ok : Vault.Sound c s) :
    Accurate (canonical c) c s := by
  have delay := ok.delay
  cases h : c.asynchronous <;> simp [h] at delay <;>
    constructor <;> simp [canonical,effective,h] <;> exact delay.symm

def deposit (c : Config n) (a : Fin n) (q : Nat) : Path :=
  if q = 0 then .zero false else if a = c.custody then .self else .deposit

def request (z : Encoding) (c : Config n) (s : State n m) (id : Fin m) (q : Nat) : Path :=
  if (s.request id).isSome then .duplicate
  else if q = 0 then .zero true
  else if s.shares < q then .insufficient
  else if q / quantum c * quantum c = q then .request z.scale z.delay
  else .badPrecision z.scale

def checked (a : Fin n) (r : Request n) (status : Status) (slot : Nat) : Path :=
  if r.owner ≠ a then .wrongOwner
  else match status with
    | .paid => .closed
    | .ready => .claim true
    | .waiting => if slot < r.due then .early else .claim false

def claim (s : State n m) (a : Fin n) (id : Fin m) : Path :=
  match s.request id with
  | none => .unknown
  | some r => checked a r (s.status id) s.slot

def select (z : Encoding) (c : Config n) (s : State n m) (a : Fin n) : Call m → Path
  | .deposit q => deposit c a q
  | .request id q => request z c s id q
  | .claim id => claim s a id

def action : Call m → CodeVaultBlocks.Action
  | .deposit _ => .deposit
  | .request .. => .request
  | .claim _ => .claim

theorem entrypoint (z : Encoding) (c : Config n) (s : State n m) (a : Fin n) (op : Call m) :
    (select z c s a op).action = action op := by
  cases op <;> simp only [select,deposit,request,claim,checked] <;> repeat' first | rfl | split

theorem fallback {c : Config n} {s : State n m} {z : Encoding}
    (ok : Accurate z c s) (absent : z.scale = false) (q : Nat) :
    q / quantum c * quantum c = q := by
  simp [quantum,ok.fallback absent]

end SoraSwap.CodeVaultSelect
