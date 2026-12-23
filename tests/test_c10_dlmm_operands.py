# SPDX-License-Identifier: Apache-2.0
"""Check direct and routed C10 service order, operands and host settlement."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

FIXTURE = """
import SoraSwap.CodeC10DlmmPackets
import SoraSwap.CodeC10FrameChecks
import SoraSwap.CodeC10PrincipalChecks

open SoraSwap
open CodeC10Image (File Root Certified)
open CodeC10GuestCalls (Invocation)
open CodeC10PrincipalTree (Visit)
open CodeC10PrincipalChecks (ctx fixture stop)
open CodeC10PrincipalBatch (Policy)
open CodeC10HostQueue (Origin)
open CodeC10DlmmOperands (decode)

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 512

-- Reuse the synthetic frame directory. The public method calls the transfer
-- service, exchanges its source and destination operands, and calls it again.
def code : List CodeC10Word.Inst :=
  [.immediate 0x20 20 12 0,
   .immediate 0x20 10 21 0,.immediate 0x20 11 22 0,
   .immediate 0x20 12 23 0,.immediate 0x20 13 24 0,.syscall 0x2c,
   .immediate 0x20 10 22 0,.immediate 0x20 11 21 0,.syscall 0x2c,
   .store 0 20 0,.immediate 0x20 10 20 0,.immediate 0x20 11 0 1,
   .immediate 0x48 0 1 0,.halt,.halt,.immediate 0x48 0 1 0]
def entry : Root := {CodeC10FrameChecks.entry with mask := 1}
def file : File :=
  let h := CodeC10Image.header CodeC10FrameChecks.file
  let text := code.foldr (fun i v => CodeC10Word.encode i + (v <<< 32)) (0 : Nat)
  ⟨"fixture",h.size + 4 * code.length,h.raw + (text <<< (8 * h.size)),h.size⟩
theorem image : Certified file [entry] :=
  CodeC10Image.certify ((2^(5*9)-1)/31) 4 [[(0x2c,[1,2,3,4,5])]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def regs : CodeC10ControlStep.Bank
  | 10 => 0x100000
  | 11 | 13 => 1
  | 12 => 0x100008
  | 21 => 0x200100
  | 22 => 0x200200
  | 23 => 0x200000
  | 24 => 0x110000
  | _ => 0
def guest : Invocation :=
  ⟨⟨"fixture.test",true,.anyone,.both (.write .transfer) (.write .transfer)⟩,
    ⟨⟨file,[entry],image⟩,1000,fun _ id _ _ => if id = 0x2c then some ⟨[],[]⟩ else none⟩,
    entry,regs,fixture.space.mem,12⟩

def codec : StateCell.Codec := ⟨ctx.profile,ctx.chain⟩
def resolve : AssetInstruction.Resolution 2 :=
  ⟨ctx.account,ctx.asset,⟨fun _ _ => none,fun _ _ => none,fun _ _ => none,fun _ => none,
    fun _ _ _ => none,fun _ _ _ _ => none,fun _ => 28,fun _ _ _ _ _ => none⟩⟩
def policy : Policy := ⟨stop,[],[]⟩
def origins : List Origin := [⟨7,none,none⟩,⟨9,none,some 3⟩]

open CodeC10DlmmChild (Dispatch)
open CodeC10DlmmTrace (schedule)
open CodeC10DlmmPosting (Input post finish stage)
open CodeC10HostFrame (Request)

def host (os : List Origin) : Input 2 :=
  ⟨os.map (fun _ => policy),os,⟨⟨[],0⟩,⟨⟨0,0⟩,false⟩⟩,some (fun _ => some .global),
    ⟨fun | .move _ src _ _ _ => some (src.val+2) | _ => none,
      fun _ => some 8,⟨os.length,os.length*72⟩⟩⟩
def forward : Ledger.Op 2 := ⟨7,.transfer 0 1 (25*10^26)⟩
def back : Ledger.Op 2 := ⟨7,.transfer 1 0 (25*10^26)⟩
def direct := host origins
def inspectPost (m : Input 2) (j : Invocation) (d : Option Dispatch) (ops : List (Ledger.Op 2)) :=
  (post codec resolve m j guest d ops).map fun (q,gs) =>
    (q.queued.items.map (fun e : CodeC10HostQueue.Effect 2 => e.origin.authority),q.meter.used,gs)
"""


class DlmmOperands(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeC10DlmmPackets", "SoraSwap.CodeC10FrameChecks",
                           "SoraSwap.CodeC10PrincipalChecks")

    def test_visits(self):
        check_bundle(FIXTURE + """
open CodeC10GuestQueue (Settings replay reads)

def limit (n b : Nat) : Input 2 :=
  {direct with fees := {direct.fees with limit := ⟨n,b⟩}}
def units := 25*10^26
def bank : Ledger.State 2 :=
  ⟨fun _ => .closed,fun _ => units,fun _ i => if i = 0 then units else 0⟩
def commitBalances (auth : Ledger.Admit 2) := do
  let us ← schedule guest guest none
  let (ds,_) ← decode codec resolve us direct.policies direct.origins
  let out := finish direct us ds auth bank
  let (q,b) := CodeC10GuestLedger.commit direct.opening bank out
  return (out.isSome,q.queued.items.length,q.meter.used,b.balance 7 0,b.balance 7 1)
def outboundOnly : Ledger.Admit 2 := fun _ op => match op.action with
  | .transfer src _ _ => src == 0
  | _ => false

def reqs : List (Request 2) := [⟨forward,none,none⟩,⟨back,none,none⟩]

deriving instance DecidableEq for Request

def inspect (ms : List Policy) (os : List Origin) :
    Option (List (Nat × Nat) × List Origin × List (Request 2)) := do
  let us ← schedule guest guest none
  let (ds,rs) ← decode codec resolve us ms os
  return (us.map (fun v => (v.event.cut,v.event.ordinal)),ds.map Settings.origin,rs)

theorem inspected : inspect [policy,policy] origins = some ([(5,0),(8,1)],origins,reqs) := by
  decide +kernel

example : inspect [policy] origins = none ∧ inspect [policy,policy] (origins.take 1) = none ∧
    inspect [policy,{policy with tags := [14]}] origins = none ∧
    inspect [{policy with labels := [⟨stop - 1,stop⟩]},policy] origins = none := by
  decide +kernel

-- Retain a pre-existing unrelated instruction and its stamp. Each new
-- measured payload is 8 bytes plus the 64-byte reservation overhead.
def prior : CodeC10HostQueue.Effect 2 := ⟨⟨1,none,none⟩,.other 42⟩
def extended := {direct with opening := {direct.opening with queued := ⟨[prior],0⟩}}
def submit (m : Input 2) := inspectPost m guest none [forward,back]
def skipped : CodeC10HostQueue.Effect 2 := ⟨⟨7,none,none⟩,.remove 7⟩

private theorem pair {α : Type} {xs : List α} (h : xs.length = 2) : ∃ a b, xs = [a,b] := by
  match xs with
  | [a,b] => exact ⟨a,b,rfl⟩
  | [] | [_] | _::_::_::_ => simp at h

-- Decode the two windows once. Reuse the recovered requests in every host
-- replay, including the case where the second leg is refused after credit.
example :
    inspectPost direct guest none [forward,back] = some ([7,9],⟨2,144⟩,[2,3]) ∧
    inspectPost extended guest none [forward,back] = some ([1,7,9],⟨2,144⟩,[2,3]) ∧
    submit {direct with opening := {direct.opening with queued := ⟨[],1⟩}} = none ∧
    submit {direct with opening := {direct.opening with queued := ⟨[skipped],0⟩}} = none ∧
    submit {direct with catalog := some (fun _ => some .restricted)} = none ∧
    submit {direct with fees := {direct.fees with gas := fun _ => none}} = none ∧
    submit {direct with fees := {direct.fees with size := fun _ => none}} = none ∧
    inspectPost direct guest none [forward,forward] = none ∧
    inspectPost direct guest none [forward,⟨7,.transfer 1 0 (25*10^26+1)⟩] = none ∧
    inspectPost direct guest none [forward,⟨8,.transfer 1 0 (25*10^26)⟩] = none ∧
    inspectPost direct guest none [forward] = none ∧
    inspectPost (limit 1 144) guest none [forward,back] = none ∧
    inspectPost (limit 2 143) guest none [forward,back] = none ∧
    commitBalances (fun _ _ => true) = some (true,2,⟨2,144⟩,units,0) ∧
    commitBalances outboundOnly = some (false,0,⟨0,0⟩,units,0) := by
  have ok := inspected
  simp only [inspect,bind,pure,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨us,visits,ds,_,got,_,stamps,rfl⟩ := ok
  change decode codec resolve us direct.policies direct.origins = some (ds,reqs) at got
  have read := (CodeC10DlmmOperands.accepted.mp got).2
  obtain ⟨length,_,hlen,_⟩ := CodeC10DlmmOperands.lengths got
  obtain ⟨a,b,rfl⟩ := pair (show us.length = 2 from length)
  obtain ⟨d,e,rfl⟩ := pair (show ds.length = 2 from hlen.trans length)
  simp only [List.map_cons,List.map_nil,origins,List.cons.injEq,and_true] at stamps
  simp only [List.map_cons,List.map_nil,reads,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,
    reqs,List.cons.injEq] at read
  obtain ⟨_,first,_,⟨_,last,_,rfl,rfl⟩,rfl,eq⟩ := read
  cases eq
  simp only [inspectPost,post,commitBalances,finish,CodeC10GuestLedger.settle,visits,stage,
    submit,extended,limit,got,List.map_cons,List.map_nil,reads,replay,CodeC10GuestQueue.send,
    first,last,stamps.1,stamps.2,Option.bind_eq_bind,Option.bind_some]
  repeat' first | apply And.intro | rfl
""", ROOT / "formal")

    def test_posting(self):
        check_bundle(FIXTURE + """
-- The synthetic router inserts a single dispatch between its two writes.
def routerEntry : Root := {entry with mask := 17}
def routerFile : File :=
  let h := CodeC10Image.header file
  let body := code.take 6 ++ [.syscall 0xa9] ++ (code.drop 6).take 8 ++ [.immediate 0x48 0 1 0]
  let text := body.foldr (fun i v => CodeC10Word.encode i + (v <<< 32)) (0 : Nat)
  ⟨"router",h.size + 4 * body.length,h.raw + (text <<< (8 * h.size)),h.size⟩
theorem routerImage : Certified routerFile [routerEntry] :=
  CodeC10Image.certify (17*((2^(5*10)-1)/31)) 4
    [[(0x2c,[1,2,3,4,5]),(0xa9,[1,2,3,4,5,6])]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def router : Invocation :=
  {guest with
    root := routerEntry
    steps := 13
    ctx := ⟨⟨routerFile,[routerEntry],routerImage⟩,1000,
      fun _ id _ _ => if id = 0x2c ∨ id = 0xa9 then some ⟨[],[]⟩ else none⟩}
def via (i : Nat) : Dispatch :=
  ⟨i,"pool",⟨guest.source,guest.ctx,entry,guest.steps,CodeC10ArgumentHeap.fresh,regs,guest.mem⟩⟩
def cuts (j : Invocation) (d : Option Dispatch) :=
  (schedule j guest d).map fun us =>
    us.map fun u => (u.guest.root.mask,u.event.cut,u.event.ordinal)
example : cuts guest none = some [(1,5,0),(1,8,1)] ∧
    cuts router (some (via 1)) = some [(17,5,0),(1,5,0),(1,8,1),(17,9,2)] ∧
    cuts router none = none ∧ cuts guest (some (via 1)) = none ∧
    cuts router (some (via 0)) = none ∧ cuts router (some (via 2)) = none := by
  decide +kernel

def routed := host [⟨5,none,none⟩,⟨7,none,none⟩,⟨9,none,some 3⟩,⟨5,none,none⟩]
#guard decide (inspectPost routed router (some (via 1)) [forward,forward,back,back] =
    some ([5,7,9,5],⟨4,288⟩,[2,2,3,3]))

def submit (m : Input 2) := inspectPost m guest none [forward,back]
#guard decide (inspectPost routed router (some (via 1)) [forward,back,forward,back] = none)
#guard decide (submit {direct with policies := [policy,{policy with labels := [⟨stop - 1,stop⟩]}]} = none)
#guard decide (submit {direct with origins := origins ++ origins} = none)

-- Give the parent a different amount so that swapping a parent and child
-- visit would also change the concatenated byte stream.
open CodeC10PrincipalChecks (coin user amount)
open IdentifierFrame (envelope)
open CodeC10DlmmPackets (read Packet joined)
def packets (j k : Invocation) (d : Option Dispatch) := do
  let us ← schedule j k d
  us.mapM read
def packetBytes (j k : Invocation) (d : Option Dispatch) :=
  (packets j k d).map (List.map Packet.bytes)
def transferBytes (x y : UInt8) (q : NoritoChecksum.Bytes) :=
  envelope (user x) ++ envelope (user y) ++ envelope coin ++ q
def outerAmount := NumericFrame.envelope ⟨.quantity,50,2⟩
def outer : Invocation :=
  {router with mem := CodeC10ArgumentHeap.copy router.mem 0x110000 outerAmount}
#guard decide (packetBytes guest guest none =
    some [transferBytes 17 18 amount,transferBytes 18 17 amount])
def routedBytes := [transferBytes 17 18 outerAmount,transferBytes 17 18 amount,
    transferBytes 18 17 amount,transferBytes 18 17 outerAmount]
#guard decide (packetBytes outer guest (some (via 1)) = some routedBytes)
#guard decide ((packets outer guest (some (via 1))).map
    (fun ps => joined [1,2] ps [1,2,3,4]) = some ([1,2] ++ routedBytes.flatten ++ [3,4]))

-- A one-byte change in any of the four envelopes spoils the whole read,
-- even when dispatch and both transfers still execute.
def changed (j : Invocation) (pos : Nat) : Invocation :=
  {j with mem := fun i => if i = pos then j.mem i + 1 else j.mem i}
#guard [0x200100,0x200200,0x200000,0x110000].all fun ptr =>
  let bad := changed guest (ptr+7)
  (schedule bad bad none).isSome && (packetBytes bad bad none).isNone &&
    (schedule outer bad (some (via 1))).isSome && (packetBytes outer bad (some (via 1))).isNone
#guard (packetBytes (changed outer (0x110000 + outerAmount.length - 1)) guest (some (via 1))).isNone
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
