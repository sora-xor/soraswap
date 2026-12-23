/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBridgeStore

/-! Exact post-state functions decoded from successful host events.
The old nonce is returned to the caller before the increment is stored. -/
namespace SoraSwap.CodeBridgePost
open CodeBridgeDecode (Proposal)
open CodeBridgeSelect (Registration)
open CodeBridgeStore (relay)
open CodeBridgeSpec (spec)
open Settlement (State Registry Call)
open Ledger (Op)

variable {n : Nat}

def outgoing (s : State n) (route id q : Nat) (src : Fin n) (dest : Nat)
    (op : Op n) (held : Nat → Nat) (seq : Nat) : Proposal n (State n) :=
  ⟨some op,fun l => {s with
    ledger := l
    locked := held
    nextNonce := fun j => if j = route then seq + 1 else s.nextNonce j
    outbound := fun i => if i = id then some ⟨route,src,dest,q,seq⟩ else s.outbound i},some seq⟩

def inbound (s : State n) (id : Nat) (op : Option (Op n)) (held : Nat → Nat) :
    Proposal n (State n) :=
  ⟨op,fun l => {s with
    ledger := l
    locked := held
    consumed := fun i => if i = id then true else s.consumed i},none⟩

def add (s : State n) (k held q : Nat) :=
  fun j => if j = k then held + q else s.locked j

def sub (s : State n) (k q : Nat) :=
  fun j => if j = k then s.locked k - q else s.locked j

def readDefault (b : Bool) (x fallback : Nat) := if b then x else fallback

theorem current (z : Bool) (x d : Nat) :
    readDefault (z || x != d) x d = x := by
  by_cases h : x = d <;> simp [readDefault,h]

variable (c : Registry n) (s : State n) (r i q : Nat) (a u : Fin n) (toName : Nat)
  (b v h t : Bool)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem moved :
    let k := c.key r
    relay c s ⟨r,i,q,.send a toName⟩ (spec (.lock b (.moved v h t))) =
      some (outgoing s r i q a toName ⟨c.asset k,.transfer a (c.vault k) q⟩
        (add s k (readDefault t (s.locked k) 0) q) (readDefault v (s.nextNonce r) 1)) := by
  cases v <;> cases t <;> rfl

theorem burned :
    relay c s ⟨r,i,q,.send a toName⟩ (spec (.lock b (.burned v))) =
      some (outgoing s r i q a toName ⟨c.asset (c.key r),.burn a q⟩ s.locked
        (readDefault v (s.nextNonce r) 1)) := by
  cases v <;> rfl

theorem released :
    let k := c.key r
    relay c s ⟨r,i,q,.receive a u⟩ (spec (.finalize b (.released v h))) =
      some (inbound s i (some ⟨c.asset k,.transfer (c.vault k) u q⟩) (sub s k q)) :=
  rfl

theorem retired :
    relay c s ⟨r,i,q,.receive a u⟩ (spec (.finalize b (.vault v h))) =
      some (inbound s i none (sub s (c.key r) q)) :=
  rfl

theorem minted :
    relay c s ⟨r,i,q,.receive a u⟩ (spec (.finalize b (.minted v))) =
      some (inbound s i (some ⟨c.asset (c.key r),.mint u q⟩) s.locked) :=
  rfl

def listed (book : BridgeCustody.Book n) (x : Registration n) (op : Option (Op n)) :
    Proposal n (BridgeCustody.Book n) :=
  ⟨op,fun l => ⟨l,fun j => if j = x.key then some ⟨x.asset,x.caller,x.home,x.decimals,x.fee⟩
    else book.entries j⟩,none⟩

theorem charged (book : BridgeCustody.Book n) (x : Registration n) :
    CodeBridgeStore.register book x (spec (.register .paid)) =
      some (listed book x (some ⟨x.coin,.transfer x.caller x.treasury x.fee⟩)) :=
  rfl

theorem exempt (book : BridgeCustody.Book n) (x : Registration n) :
    CodeBridgeStore.register book x (spec (.register .treasury)) = some (listed book x none) ∧
    CodeBridgeStore.register book x (spec (.register .free)) = some (listed book x none) :=
  ⟨rfl,rfl⟩

end SoraSwap.CodeBridgePost
