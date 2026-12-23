/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeCoverStep

/-! Expected transcripts. The order of staged writes matters on paths
that can later fail in a callee. The sale has a shared opening and a
scale-dependent continuation. -/
namespace SoraSwap.CodeCoverSpec
open CodeCoverMachine

def keyAt (i : Nat) (policy : Cell) := Cell.key i (.encoded 4 policy)
def key (i : Nat) := keyAt i .id
def atKey (i : Nat) := Cell.field (key i)
def global (i : Nat) := Cell.field (.lit i)
def get (i : Nat) := Event.lookup (.lit i)
def row (i : Nat) := Event.lookup (key i)
def put (i t : Nat) (v : Cell) := Event.write (.lit i) (.encoded t v)
def setAt (i : Nat) (policy : Cell) (t : Nat) (v : Cell) := Event.write (keyAt i policy) (.encoded t v)
def setRow (i t : Nat) (v : Cell) := setAt i .id t v

def qtyDec := Cell.unary 0x10142
def intDec := Cell.unary 0x10120
def times := Cell.binary 0x10124
def minus := Cell.binary 0x10123
def addQ := Cell.binary 0x10143
def subQ := Cell.binary 0x10144
def addI := Cell.binary 0x10105
def subI := Cell.binary 0x10106
def positive (pc : Nat) (v : Cell) := Event.test pc 0x1014e v (.lit 23)
def claimable (pc : Nat) := Event.test pc 0x1010a (atKey 22) (.lit 29)
def done (xs : List Event) (out : Cell := .raw 0) : Result := ⟨.returned [out],xs⟩
def fail (xs : List Event) (id : Nat) : Result := ⟨.aborted 2 id,xs ++ [.publish (.lit 2)]⟩

def ownerCheck (b : Bool) : Result :=
  let xs := [get 0,.publish (global 0),.publish .authority,.test 19 0x5f .authority (global 0)]
  if b then done xs else fail xs 1

def move (self : Bool) : Result :=
  let xs : List Event := [.publish .src,.publish .dst,.test 2019 0x5f .dst .src]
  let args : List Cell := [.src,.dst,global 46,.qty,.raw 0]
  if self then fail xs 42 else done (xs ++ [get 46] ++ args.map Event.publish ++ [.payment 2055 0x2c args])

def fund (positiveQty : Bool) : Result :=
  let xs := [positive 1263 .qty]
  if positiveQty then done (xs ++ [get 27,.call 1286 .move [.authority,global 27,.qty]])
  else fail xs 6

def withdraw (a : Withdrawal) : Result :=
  let xs := [Event.call 7200 .ownerCheck [],positive 7203 .qty]
  let ys := xs ++ [.call 7215 .balance [],get 16,.test 7231 0x1014f (.out 7215) (addQ (global 16) .qty)]
  match a with
  | .zero => fail xs 6
  | .cash => fail ys 33
  | .send => done (ys ++ [get 27,.call 7252 .move [global 27,.dst,.qty]])

def route (a : Route) : Result :=
  let xs := [Event.call 6778 .existsCheck [.id],row 5,get 0,.publish (atKey 5),.publish .authority,
    .test 6823 0x5f .authority (atKey 5)]
  let ys := xs ++ [row 22,claimable 6865]
  let zs := ys ++ [.call 6877 .balance [],row 14,.test 6912 0x1014f (.out 6877) (atKey 14)]
  match a with
  | .owner => fail xs 20
  | .status => fail ys 22
  | .cash => fail zs 33
  | .pay => done (zs ++ [.call 6925 .pay [.id]]) (.out 6925)

def push (a : Push) : Result :=
  let xs := [Event.call 4286 .existsCheck [.id],row 22,claimable 4320]
  let ys := xs ++ [row 72,.test 4372 0x1010f .height (addI (atKey 72) (.lit 73))]
  match a with
  | .status => fail xs 22
  | .delay => fail ys 45
  | .pay => done (ys ++ [.call 4385 .pay [.id]]) (.out 4385)

def pay (a : Pay) : Result :=
  let xs := [row 22,claimable 2570]
  let ys := xs ++ [row 70,.test 2611 0x1014a (atKey 70) (.lit 23)]
  let zs := ys ++ [row 14,positive 2652 (atKey 14)]
  match a with
  | .status => fail xs 22
  | .paid => fail ys 23
  | .zero => fail zs 6
  | .send => done (zs ++ [get 27,row 5,.call 2709 .move [global 27,atKey 5,atKey 14],
      .call 2717 .close [.id,.lit 71],get 53,put 53 15 (addQ (global 53) (atKey 14)),
      setRow 70 15 (atKey 14)]) (atKey 14)

def moveTail : List Event :=
  let tail := keyAt 20 (global 18)
  [.lookup tail,setAt 20 (atKey 17) 4 (.field tail),setAt 17 (.field tail) 4 (atKey 17)]

def clearTail : List Event :=
  [setAt 20 (global 18) 4 (.lit 21),setRow 17 4 (.lit 21),put 18 4 (subI (global 18) (.lit 19)),
    setRow 22 4 .status]

def close (a : Close) : Result :=
  let xs := [row 14,get 16,.test 202 0x1014f (global 16) (atKey 14)]
  let ys := xs ++ [put 16 15 (subQ (global 16) (atKey 14)),row 17,get 18,
    .test 263 0x1010f (atKey 17) (.lit 19)]
  let zs := ys ++ [.test 452 0x1010d (atKey 17) (global 18)]
  let slot := keyAt 20 (atKey 17)
  let ids := zs ++ [.lookup slot,.test 488 0x1010a (.field slot) .id]
  let checked := ids ++ [.test 280 0x1010b (atKey 17) (global 18)]
  match a with
  | .reserve => fail xs 37
  | .zero => fail ys 34
  | .high => fail zs 34
  | .corrupt => fail ids 34
  | .last => done (checked ++ clearTail)
  | .swap => done (checked ++ moveTail ++ clearTail)

def rounded (explicit : Bool) :=
  Cell.div 0x10147 .payout (.lit 101) (if explicit then .scale (global 46) else .lit 105) (.raw 2)

def reserve := addQ (global 16) .payout
def index := addI (global 18) (.lit 19)
def newRow (i t : Nat) (v : Cell) := setAt i (global 58) t v
def issue : List Event :=
  [get 58,put 58 4 (addI (global 58) (.lit 19)),get 27,.call 5979 .move [.authority,global 27,.premium],
   put 16 15 reserve,get 52,put 52 15 (addQ (global 52) .premium),get 18,put 18 4 index,
   setAt 20 index 4 (global 58),newRow 17 4 index,newRow 5 1 .authority,
   newRow 90 79 .lower,newRow 91 79 .upper,newRow 14 15 .payout,newRow 75 4 .term,
   newRow 85 4 .duration,newRow 92 4 .observations,newRow 93 15 .notional,newRow 94 15 .premium,
   newRow 22 4 (.lit 19),newRow 74 4 .height,newRow 86 4 (.lit 21),newRow 81 4 (.lit 21),
   newRow 95 4 (.lit 21),newRow 76 4 (.lit 21),newRow 77 4 (.lit 84),newRow 78 79 (.lit 83),
   newRow 80 4 (.lit 21),newRow 70 15 (.lit 23),newRow 72 4 (.lit 21)]

def opening : List (List Event × Nat) :=
  [([get 12,.test 5544 0x1010a (global 12) (.lit 21)],3),
   ([get 11,.test 5560 0x1010a (global 11) (.lit 21)],4),
   ([get 10,get 9,.test 5582 0x1010d (global 10) (global 9)],4),
   ([get 37,.test 5599 0x1010a (global 37) (.lit 19)],39),
   ([get 28,.test 5615 0x1010f (global 28) (.lit 19)],12),
   ([.test 5625 0x1012c .lower (.lit 83)],5),
   ([.test 6588 0x1012b .upper .lower],5),
   ([get 36,.publish (global 36),.test 5666 0x1012c
    (times (minus .upper .lower) (.lit 100)) (times .upper (intDec (global 36)))],43),
   ([get 35,.test 5682 0x1014f .payout (global 35)],6),
   ([get 46,.publish (global 46),.definition (global 46)],6)]

def pricing (explicit : Bool) : List (List Event × Nat) :=
  [([.explicit (global 46),.test 5731 0x1014a (rounded explicit) .payout],6),
   ([positive 5741 .notional],7),
   ([get 31,.test 5757 0x1010f .term (global 31)],9),
   ([get 32,.test 6601 0x1010d .term (global 32)],9),
   ([get 33,.test 5776 0x1010f .duration (global 33)],38),
   ([.test 6606 0x1010d .duration .term],38),
   ([get 34,.test 5795 0x1010f .observations (global 34)],10),
   ([.test 6611 0x1010d .observations (.lit 40)],10),
   ([.publish .premium,.publish .payout,get 30,.publish (global 30),
    .test 5849 0x1012c (times (qtyDec .premium) (.lit 100)) (times (qtyDec .payout) (intDec (global 30)))],8),
   ([get 18,.test 5865 0x1010c (global 18) (.lit 40)],25),
   ([.call 5878 .balance [],get 16,.test 5890 0x1014f (.out 5878) (global 16)],33),
   ([get 16,.call 5917 .balance [],.test 5928 0x1014f (addQ (.out 5917) .premium) reserve],33)]

def sale (rules : List (List Event × Nat)) (stop : Nat) :=
  let xs := (rules.take (stop+1)).flatMap Prod.fst
  match rules[stop]? with
  | some (_,n) => fail xs n
  | none => done (xs ++ issue) (global 58)

def spec : Path → Result
  | .balance => done [get 27,get 46,.publish (global 27),.publish (global 46),
      .cash (global 27) (global 46)] (.cash (global 27) (global 46))
  | .ownerCheck b => ownerCheck b
  | .existsCheck b => if b then done [row 5] else fail [row 5] 19
  | .move b => move b
  | .fund b => fund b
  | .withdraw a => withdraw a
  | .push a => push a
  | .route a => route a
  | .pay a => pay a
  | .close a => close a
  | .opening a => sale opening a.ctorIdx
  | .pricing b a => sale (opening ++ pricing b) (opening.length + a.ctorIdx)

end SoraSwap.CodeCoverSpec
