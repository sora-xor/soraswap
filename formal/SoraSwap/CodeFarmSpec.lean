/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmStep

/-! Expected transcripts in execution order, including the literal used for
the contract error, all rounding modes and the scoped payment packet. -/
namespace SoraSwap.CodeFarmSpec
open CodeFarmMachine

def key (i : Nat) := Cell.key i (.encoded 0 .id)
def atKey (i : Nat) := Cell.field (key i)
def global (i : Nat) := Cell.field (.lit i)
def get (i : Nat) := Event.lookup (.lit i)
def row (i : Nat) := Event.lookup (key i)
def put (i t : Nat) (v : Cell) := Event.write (.lit i) (.encoded t v)
def setRow (i t : Nat) (v : Cell) := Event.write (key i) (.encoded t v)

def qtyDec := Cell.unary 0x10142
def intDec := Cell.unary 0x10120
def times := Cell.binary 0x10124
def plus := Cell.binary 0x10122
def minus := Cell.binary 0x10123
def addQ := Cell.binary 0x10143
def subQ := Cell.binary 0x10144
def subI := Cell.binary 0x10106
def floor28 (x : Cell) := Cell.div 0x10126 x (.lit 12) (.lit 13) (.raw 2)
def positive (pc : Nat) (v : Cell) := Event.test pc 0x1014e v (.lit 8)
def done (xs : List Event) (out : Cell := .raw 0) : Result := ⟨.returned [out],xs⟩
def fail (xs : List Event) (id : Nat) : Result := ⟨.aborted 21 id,xs ++ [.publish (.lit 21)]⟩

def move (self : Option Bool) : Result :=
  let start := [positive 1618 .qty]
  let check := start ++ [.publish .src,.publish .dst,.test 1626 0x5f .dst .src]
  let args : List Cell := [.src,.dst,.asset,.qty,.raw 0]
  match self with
  | none => done start
  | some true => fail check 10
  | some false => done (check ++ args.map Event.publish ++ [.payment 1656 0x2c args])

def owner (b : Option Bool) : Result :=
  let check := [row 20,row 20,.publish (atKey 20),.publish .staker,.test 583 0x5f .staker (atKey 20)]
  match b with
  | none => fail [row 20] 1
  | some false => fail check 2
  | some true => done check

def share := Cell.mulDiv 0x10130 (global 16) (qtyDec .qty) (qtyDec (global 17)) (.lit 13) (.raw 2)

def carry (b : Option Bool) : Result :=
  let start := [Event.test 629 0x1014a .qty (.lit 8)]
  let check := start ++ [get 16,.test 650 0x10127 (global 16) (.lit 10)]
  match b with
  | none => done start (.lit 10)
  | some false => done check (.lit 10)
  | some true => done (check ++ [get 16,.publish .qty,get 17,.publish (global 17)]) share

def debtCell (stored : Bool) := if stored then atKey 6 else Cell.lit 10
def delta := subI (global 3) (atKey 5)
def indexed := times (qtyDec (atKey 1)) (intDec delta)
def credit (stored : Bool) := minus (plus indexed (.out 136)) (debtCell stored)
def reward := Cell.mulDiv 0x10150 (atKey 1) (intDec delta) (.lit 12) (.lit 13) (.raw 2)

def accrue (stored : Bool) (a : Accrual) : Result :=
  let start := [row 1,get 3,row 5,row 6,positive 124 (atKey 1)]
  let rem := [get 16,.test 374 0x1012b (global 16) (.lit 10)]
  let debt := [Event.test 383 0x1012b (debtCell stored) (.lit 10)]
  let checkStake := [positive 416 (atKey 1)]
  let write := fun q => [row 14,setRow 14 2 (addQ (atKey 14) q)]
  let body := match a with
    | .empty => checkStake
    | .simple earned =>
      rem ++ debt ++ checkStake ++ [.test 506 0x1010e delta (.lit 19)] ++
        if earned then [.publish delta,.publish (.lit 11)] ++ write reward else []
    | .fractional hasRem earned sole =>
      let e := credit stored
      rem ++ (if hasRem then [] else debt) ++
        [.call 136 .carry [atKey 1],.publish (atKey 1),.publish delta,.test 166 0x1012b e (.lit 10)] ++
        (if earned then [.publish (.lit 11),.call 190 .checked [floor28 e]] ++ write (.out 190) else []) ++
        [get 15,.test 255 0x1014a (atKey 1) (global 15)] ++
        if sole then [put 16 7 (.lit 10),put 17 2 (.lit 8),setRow 6 7 (.lit 10)]
        else [setRow 6 7 (.out 136)]
  done (start ++ body ++ [get 3,setRow 5 4 (global 3)])

def rawEmission := times (qtyDec (global 35)) (intDec (subI .height (global 36)))
def emission (cap : Bool) := if cap then global 38 else Cell.out 2230
def scaled (q : Cell) := plus (times (qtyDec q) (.lit 12)) (.out 2288)
def rounded (q : Cell) := Cell.div 0x10126 (scaled q) (qtyDec (global 15)) (.lit 19) (.raw 0)
def increment (q : Cell) := Cell.unary 0x1012d (rounded q)

def updateIndex (q : Cell) : List Event :=
  let j := increment q
  let total := global 15
  [.publish q,.publish (.lit 11),get 15,.call 2288 .carry [total],get 15,
   .publish total,.publish (rounded q),.publish j,.publish total,
   put 16 7 (minus (scaled q) (times (intDec j) (qtyDec total))),
   get 15,put 17 2 total,get 3,put 3 4 (.binary 0x10105 (global 3) j),
   get 38,put 38 2 (subQ (global 38) q)]

def advance (a : Advance) : Result :=
  let first := [get 36,.test 2138 0x1010f .height (global 36)]
  let check := first ++ [.test 2148 0x1010a .height (global 36)]
  let stake := check ++ [get 15,positive 2173 (global 15)]
  let rate := stake ++ [get 35,positive 2443 (global 35)]
  let budget := rate ++ [get 38,positive 2454 (global 38)]
  let last := put 37 4 .height
  let finish := [put 36 4 .height,last]
  match a with
  | .rewind => fail first 3
  | .same => done (check ++ [last]) (.lit 8)
  | .empty => done (stake ++ finish) (.lit 8)
  | .idle => done (rate ++ finish) (.lit 8)
  | .unfunded => done (budget ++ finish) (.lit 8)
  | .emit cap active =>
    let q := emission cap
    done (budget ++ [get 36,get 35,.publish (global 35),.publish (subI .height (global 36)),
      .call 2230 .checked [rawEmission],get 38,.test 2240 0x1014e (.out 2230) (global 38)] ++
      (if cap then [get 38] else []) ++ [positive 2252 q] ++
      (if active then updateIndex q else []) ++ finish) q

def auth (pc : Nat) := Event.call pc .owner [.id,.authority]
def sync (pc : Nat) := Event.call pc .advance [.height]
def treasury := global 29
def payout (custom : Bool) := Cell.div 0x10147 (atKey 14) (.lit 28)
  (if custom then .scale (global 26) else .lit 13) (.raw 2)

def claim (b : Option (Bool × Bool)) : Result :=
  let start := [auth 782,sync 794,.call 804 .accrue [.id],row 14,get 26,
    .publish (global 26),.definition (global 26)]
  match b with
  | none => fail start 9
  | some (custom,ok) =>
    let q := payout custom
    let check := start ++ [.explicit (global 26),positive 879 q]
    if ok then
      done (check ++ [get 29,get 26,.call 908 .move [treasury,.authority,global 26,q],
        setRow 14 2 (subQ (atKey 14) q),get 31,put 31 2 (addQ (global 31) q),
        row 32,setRow 32 2 (addQ (atKey 32) q),get 3,setRow 5 4 (global 3)])
    else fail check 7

def register : List Event :=
  [setRow 20 22 .authority,setRow 14 2 (.lit 8),setRow 32 2 (.lit 8),
   get 3,setRow 5 4 (global 3),setRow 1 2 (.lit 8)]

def stake (b : Option Bool) : Result :=
  let start := [positive 1806 .qty]
  match b with
  | none => fail start 5
  | some fresh =>
    let q := addQ (atKey 1) .qty
    done (start ++ [sync 1824,row 20] ++ (if fresh then register else [auth 1846]) ++
      [.call 1852 .accrue [.id],get 29,get 34,.call 1873 .move [.authority,treasury,global 34,.qty],
       row 1,setRow 1 2 q,get 15,put 15 2 (addQ (global 15) .qty),
       .call 1954 .carry [q],setRow 6 7 (.out 1954)])

def unstake (b : Option Bool) : Result :=
  let start := [auth 2493,positive 2496 .qty]
  let check := start ++ [sync 2514,row 1,.test 2549 0x1014f (atKey 1) .qty]
  match b with
  | none => fail start 5
  | some false => fail check 6
  | some true =>
    let q := subQ (atKey 1) .qty
    done (check ++ [.call 2562 .accrue [.id],get 29,get 34,
      .call 2583 .move [treasury,.authority,global 34,.qty],
      setRow 1 2 q,get 15,put 15 2 (subQ (global 15) .qty),
      .call 2640 .carry [q],setRow 6 7 (.out 2640)])

def spec : Path → Result
  | .accrue b a => accrue b a
  | .owner b => owner b
  | .carry b => carry b
  | .move b => move b
  | .checked ok =>
    let xs := [Event.publish .amount,.convert .amount]
    if ok then done xs .converted else fail xs 8
  | .advance a => advance a
  | .claim b => claim b
  | .stake b => stake b
  | .unstake b => unstake b
  | .sync => done [sync 2107] (.out 2107)
  | .fund ok =>
    let start := [positive 1181 .qty]
    if ok then done (start ++ [sync 1199,get 29,get 26,
      .call 1223 .move [.authority,treasury,global 26,.qty],
      get 38,put 38 2 (addQ (global 38) .qty)]) .qty
    else fail start 4
  | .initFarm =>
    done [put 34 27 .stakeAsset,put 26 27 .reward,put 29 22 .vault,put 35 2 .rate,
      put 15 2 (.lit 8),put 38 2 (.lit 8),put 31 2 (.lit 8),put 36 4 .height,
      put 37 4 .height,put 3 4 (.lit 19),put 16 7 (.lit 10),put 17 2 (.lit 8)]
  | .main => done [] (.lit 39)
  | .config => ⟨.returned [global 34,global 26,treasury,global 35],[get 34,get 26,get 29,get 35]⟩
  | .state => ⟨.returned [global 36,global 37,global 3,.out 1152],
      [get 36,get 37,get 3,get 15,.call 1152 .carry [global 15]]⟩
  | .mirror b =>
    let read := fun i => if b then atKey i else Cell.lit 8
    ⟨.returned [.lit (if b then 39 else 19),read 1,read 14,read 32,global 15,
      global 38,global 31,global 35],[row 20,row 1,row 14,row 32,get 15,get 38,get 31,get 35]⟩
  | .debt none => fail [row 20] 1
  | .debt (some b) => ⟨.returned [atKey 5,debtCell b],[row 20,row 5,row 6]⟩

end SoraSwap.CodeFarmSpec
