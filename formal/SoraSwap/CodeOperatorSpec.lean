/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorStep

/-! Exact observable host operations for every branch on canonical
service records. Withdrawal stages a clear before checking the payment.
A rejection of that call must discard the write. -/
namespace SoraSwap.CodeOperatorSpec
open CodeOperatorMachine

def key (i : Nat) : Cell := .key i (if i = 34 then .lit 33 else .encoded 3 .id)
def value (i : Nat) := Cell.field (key i)
def get (i : Nat) := Event.lookup (key i)
def set (i t : Nat) (v : Cell) := Event.write (key i) (.encoded t v)

def success (log : List Event) (out : List Cell := [.raw 0]) : Result := ⟨.returned out,log⟩
def abort (log : List Event) (code : Nat) : Result := ⟨.aborted 2 code,log ++ [.publish (.lit 2)]⟩

def equal (a b : Cell) : List Event := [.publish a,.publish b,.test 0x5f b a]

def pay (a b coin q : Cell) : List Event :=
  let args := [a,b,coin,q,Cell.raw 0]
  args.map Event.publish ++ [.payment 1363 44 args]

def positive (q : Cell) := Event.test 0x1014e q (.lit 1)
def own := [get 12,get 12] ++ equal (value 12) .authority
def available (coin vault : Nat) := [get coin,get vault,get coin,get vault]
def flag (b : Bool) : Cell := if b then .lit 24 else .lit 18
def jail (b : Bool) := set 17 19 (flag b)
def minimum := [get 12,positive .minimum]

def installed : List Event :=
  [set 12 7 .owner,set 13 5 .bondAsset,set 14 7 .bondVault,set 4 5 .feeAsset,set 6 7 .feeVault,
   set 16 10 .minimum,set 15 10 (.lit 1),set 20 21 (.lit 26),set 25 19 (.lit 18),
   set 9 10 (.lit 1),jail true]

def register : Register → Result
  | .duplicate => abort [get 12] 3
  | .zero => abort minimum 4
  | .saved => success (minimum ++ installed)

def delayTests : List Event := [.test 0x1010f .delay (.lit 24),.test 0x1010d .delay (.lit 35)]

def delay : Delay → Result
  | .low => abort (delayTests.take 1) 18
  | .high => abort delayTests 18
  | .saved => success (delayTests ++ [set 34 19 .delay])

def charge := [get 12,positive .qty] ++ available 4 6 ++ equal .authority (value 6)

def accrue : Accrue → Result
  | .absent => abort [get 12] 1
  | .zero => abort [get 12,positive .qty] 11
  | .self => abort charge 19
  | .paid => success (charge ++ pay .authority (value 6) (value 4) .qty ++
      [get 9,set 9 10 (.addQ (value 9) .qty)])

def deposit := own ++ [positive .qty] ++ available 13 14 ++ equal .authority (value 14)
def bonded := Cell.addQ (value 15) .qty
def increase := deposit ++ pay .authority (value 14) (value 13) .qty ++
  [get 15,set 15 10 bonded,get 16,.test 0x1014f bonded (value 16)]
def checkHealth := increase ++ [get 20,.test 0x1012c (value 20) (.lit 22)]

def bond : Bond → Result
  | .absent => abort [get 12] 1
  | .wrong => abort own 2
  | .zero => abort (own ++ [positive .qty]) 5
  | .self => abort deposit 19
  | .small => success increase
  | .sick => success checkHealth
  | .active => success (checkHealth ++ [jail false])

def unlocked := own ++ [get 17,.test 0x1010a (value 17) (.lit 18)]
def fees := unlocked ++ [get 9,positive (value 9)]
def cash := fees ++ available 4 6 ++ equal (value 6) .authority

def claim : Claim → Result
  | .absent => abort [get 12] 1
  | .wrong => abort own 2
  | .jailed => abort unlocked 12
  | .zero => abort fees 14
  | .self => abort cash 19
  | .paid => success (cash ++ pay (value 6) .authority (value 4) (value 9) ++
      [set 9 10 (.lit 1)]) [value 9]

def eligible := own ++ [get 15,get 16,.test 0x1014f (value 15) (value 16)]
def recent := eligible ++ [get 25,.test 0x1010e .slot (value 25)]
def current := recent ++ [.test 0x1010d .slot .now]
def lower := current ++ [.test 0x1012c .health (.lit 23)]
def upper := lower ++ [.test 0x1012a .health (.lit 26)]
def pulse := upper ++ [set 25 19 .slot,set 20 21 .health,.test 0x10129 .health (.lit 22)]

def heartbeat : Beat → Result
  | .absent => abort [get 12] 1
  | .wrong => abort own 2
  | .small => abort eligible 7
  | .stale => abort recent 8
  | .future => abort current 9
  | .low => abort lower 10
  | .high => abort upper 10
  | .jailed => success (pulse ++ [jail true])
  | .active => success (pulse ++ [jail false])

def waiting (b : Bool) : Cell := if b then value 29 else .lit 1
def waitSlots (b : Bool) : Cell := if b then value 34 else .lit 37
def places (e : Bool) : Cell := if e then .scale (value 13) else .lit 32
def enough := own ++ [positive .qty,get 15,.test 0x1014d .qty (value 15)]
def query := enough ++ [get 13,.publish (value 13),.definition (value 13)]
def precision (d : Bool) := query ++ [.explicit (value 13),.test 0x1014a (.rounded .qty (places d)) .qty]
def remaining := Cell.subQ (value 15) .qty
def reserve (prior configured jailed : Bool) :=
  [set 15 10 remaining,get 29,set 29 10 (.addQ (waiting prior) .qty),get 34,
   set 31 19 (.addI .now (waitSlots configured)),get 16,.test 0x1014c remaining (value 16)] ++
    (if jailed then [jail true] else [])

def request : Request → Result
  | .absent => abort [get 12] 1
  | .wrong => abort own 2
  | .zero => abort (own ++ [positive .qty]) 5
  | .short => abort enough 15
  | .missing => abort query 6
  | .bad e => abort (precision e) 20
  | .saved e p c j => success (precision e ++ reserve p c j)

def pending (b : Bool) := own ++ [get 29,positive (waiting b)]
def released := pending true ++ [get 31,.test 0x1010f .now (value 31)]
def clear := released ++ [set 29 10 (.lit 1),get 14,get 13] ++ equal (value 14) .authority

def withdraw : Withdraw → Result
  | .absent => abort [get 12] 1
  | .wrong => abort own 2
  | .zero b => abort (pending b) 16
  | .early => abort released 17
  | .self => abort clear 19
  | .paid => success (clear ++ pay (value 14) .authority (value 13) (value 29)) [value 29]

def summary (b : Bool) : List Cell :=
  if b then [.lit 24,value 16,value 15,value 20,value 25,value 9,value 17]
  else [.lit 18,.lit 1,.lit 1,.lit 23,.lit 18,.lit 1,.lit 18]

def spec : Path → Result
  | .register r => register r
  | .delay d => delay d
  | .claim c => claim c
  | .accrue a => accrue a
  | .bond b => bond b
  | .heartbeat b => heartbeat b
  | .request r => request r
  | .withdraw w => withdraw w
  | .main => success [] [.lit 24]
  | .state b => success ([12,16,15,20,25,9,17].map get) (summary b)
  | .unbond b c => success [get 29,get 31,get 34] [waiting b,if b then value 31 else .lit 18,waitSlots c]

def paths : List Path :=
  [.main,.state false,.state true,
   .register .duplicate,.register .zero,.register .saved,
   .delay .low,.delay .high,.delay .saved,
   .accrue .absent,.accrue .zero,.accrue .self,
   .accrue .paid,.bond .absent,.bond .wrong,
   .bond .zero,.bond .self,.bond .small,
   .bond .sick,.bond .active,.claim .absent,
   .claim .wrong,.claim .jailed,.claim .zero,
   .claim .self,.claim .paid,.heartbeat .absent,
   .heartbeat .wrong,.heartbeat .small,.heartbeat .stale,
   .heartbeat .future,.heartbeat .low,.heartbeat .high,
   .heartbeat .jailed,.heartbeat .active,.request .absent,
   .request .wrong,.request .zero,.request .short,
   .request .missing,.withdraw .absent,.withdraw .wrong,
   .withdraw .early,.withdraw .self,.withdraw .paid,
   .withdraw (.zero false),.request (.bad false),.unbond false false,
   .request (.saved false false false false),.request (.saved false false false true),.request (.saved false false true false),
   .request (.saved false false true true),.unbond false true,.request (.saved false true false false),
   .request (.saved false true false true),.request (.saved false true true false),.request (.saved false true true true),
   .withdraw (.zero true),.request (.bad true),.unbond true false,
   .request (.saved true false false false),.request (.saved true false false true),.request (.saved true false true false),
   .request (.saved true false true true),.unbond true true,.request (.saved true true false false),
   .request (.saved true true false true),.request (.saved true true true false),.request (.saved true true true true)]

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem exhaustive (p : Path) : p ∈ paths := by
  cases p <;> repeat' first | decide +kernel | (rename_i x; cases x)

end SoraSwap.CodeOperatorSpec
