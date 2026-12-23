/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentStep

/-! Ordered router effects, including proposed payments before a late abort. -/
namespace SoraSwap.CodeIntentSpec
open CodeIntentMachine

def key (i : Nat) : Cell := .key i (.encoded 1 .id)

def success (log : List Event) (out : List Cell := [.raw 0]) : Result :=
  ⟨.returned out,log⟩

def abort (log : List Event) (code : Nat) : Result :=
  ⟨.aborted 3 code,log ++ [.publish (.lit 3)]⟩

def equal (a b : Cell) : List Event := [.publish a,.publish b,.test 0x5f b a]

def pay (a b coin q : Cell) : List Event :=
  let args := [a,b,coin,q,Cell.raw 0]
  args.map Event.publish ++ [.payment 1768 44 args]

def positive (q : Cell) := Event.test 0x1014e q (.lit 20)

def move (a b coin q : Cell) (leg : Leg) : List Event :=
  [positive q] ++ match leg with
  | .zero => []
  | .self => equal a b
  | .paid => equal a b ++ pay a b coin q

def query (coin : Cell) : List Event := [.publish coin,.definition coin]

def places (coin : Cell) (d : Bool) : Cell := if d then .scale coin else .lit 22

def precision (coin q : Cell) (d : Bool) :=
  query coin ++ [.explicit coin,.test 0x1014a (.rounded q (places coin d)) q]

def fee (d : Bool) : Cell :=
  .fee (.field 5) (.decimal (.field 7)) (places (.field 2) d)

def net (d : Bool) : Cell := .net (.field 5) (fee d)

def write (i schema : Nat) (value : Cell) : Event := .write (key i) (.encoded schema value)

def initWrites : List Event :=
  [.write (.lit 15) (.encoded 16 .vault),.write (.lit 35) (.encoded 16 .treasury)]

def opened : List Event :=
  [write 10 16 .authority,write 2 14 .input,write 4 14 .output,
   write 5 13 .qty,write 6 13 .minimum,write 7 11 .bps,write 8 11 .deadline,
   write 42 11 .nonce,write 9 11 (.lit 12),write 38 13 (.lit 20),
   write 39 13 (.lit 20),write 40 11 (.lit 19)]

def cancelled := [write 9 11 (.lit 18)]

def filled (d : Bool) :=
  [write 9 11 (.lit 36),write 37 16 .authority,write 38 13 .amountOut,
   write 39 13 (fee d),write 40 11 .slot]

def distinct := [Event.lookup (key 10)] ++ equal .input .output

def amounts := distinct ++ [positive .qty,positive .minimum]

def rates := amounts ++ [.test 0x1010f .bps (.lit 19),.test 0x1010d .bps (.lit 47)]

def valid := rates ++ [.test 0x1010f .deadline .slot,.test 0x1010f .nonce (.lit 19)]

def create : Create → Result
  | .duplicate => abort [.lookup (key 10)] 3
  | .same => abort distinct 4
  | .zero => abort (distinct ++ [positive .qty]) 5
  | .small => abort amounts 6
  | .negative => abort (amounts ++ [.test 0x1010f .bps (.lit 19)]) 7
  | .excessive => abort rates 7
  | .late => abort (rates ++ [.test 0x1010f .deadline .slot]) 8
  | .nonce => abort valid 9
  | .missing => abort (valid ++ query .input) 15
  | .bad d => abort (valid ++ precision .input .qty d) 14
  | .deposit d self =>
    let log := valid ++ precision .input .qty d ++ [.lookup (.lit 15)] ++
      move .authority (.field 15) .input .qty (if self then .self else .paid)
    if self then abort log 16 else success (log ++ opened)

def reads (ids : List Nat) := ids.map fun i => Event.lookup (key i)

def required := [10,2,4,5,6,7,8,9]

def maker := reads [10,10] ++ equal (.field 10) .authority

def partialRow (isFill : Bool) (g : Gap) : Result :=
  if g = .maker then abort (reads [10]) 1 else
    abort ((if isFill then [] else maker) ++
      reads (required.take (required.idxOf g.index + 1))) 13

def status := reads required ++ [.lookup (key 9),.test 0x1010a (.field 9) (.lit 12)]

def cancel : Cancel → Result
  | .wrong => abort maker 2
  | .closed => abort (maker ++ status) 10
  | .transfer l =>
    let log := maker ++ status ++ reads [5,2] ++ [.lookup (.lit 15)] ++
      move (.field 15) .authority (.field 2) (.field 5) l
    if l = .self then abort log 16 else success (log ++ cancelled)

def floorOut := status ++ [.lookup (key 6),.test 0x1014f .amountOut (.field 6)]

def onTime := floorOut ++ [.lookup (key 8),.test 0x1010d .slot (.field 8)]

def solver := onTime ++ [.lookup (.lit 15)] ++ equal .authority (.field 15)

def terms := solver ++ reads [10,10,5,2,4,7]

def priced (d : Bool) := terms ++ precision (.field 2) (.field 5) d ++ [.publish (.field 7)]

def deliver (v : Delivery) :=
  equal .authority (.field 10) ++
    if v = .same then [] else
      move .authority (.field 10) (.field 4) .amountOut (if v = .paid then .paid else .zero)

def settle (d e : Bool) (v : Delivery) (n : Bool) (l : Leg) :=
  priced d ++ precision (.field 4) .amountOut e ++ deliver v ++ [.lookup (.lit 15)] ++
    move (.field 15) .authority (.field 2) (net d) (if n then .paid else .zero) ++
    [.lookup (.lit 15),.lookup (.lit 35)] ++ move (.field 15) (.field 35) (.field 2) (fee d) l

def fill : Fill → Result
  | .closed => abort status 10
  | .low => abort floorOut 11
  | .late => abort onTime 12
  | .self => abort solver 16
  | .missing => abort (terms ++ query (.field 2)) 15
  | .bad d => abort (terms ++ precision (.field 2) (.field 5) d) 14
  | .missingOutput d => abort (priced d ++ query (.field 4)) 15
  | .badOutput d e => abort (priced d ++ precision (.field 4) .amountOut e) 14
  | .settle d e v n l =>
    let log := settle d e v n l
    if l = .self then abort log 16 else success (log ++ filled d)

def flag (b : Bool) : Cell := if b then .lit 12 else .lit 19

def state (b sol : Bool) : Result :=
  let get := fun i => if b then Cell.field i else
    if i ∈ [5,6,38,39] then .lit 20 else .lit 19
  success (reads [10,37,9,5,6,7,8,42,38,39])
    [flag b,get 9,get 5,get 6,get 7,get 8,get 42,flag sol,get 38,get 39]

def spec : Path → Result
  | .init self =>
    let log := equal .vault .treasury
    if self then abort log 16 else success (log ++ initWrites)
  | .main => success [] [.lit 12]
  | .config => success [.lookup (.lit 15),.lookup (.lit 35)] [.field 15,.field 35]
  | .state b sol => state b sol
  | .gap b g => partialRow b g
  | .create c => create c
  | .cancel c => cancel c
  | .fill f => fill f

def paths : List Path :=
  [.main,.config,
   .init false,.init true,
   .state false false,.state false true,
   .state true false,.state true true,
   .create .duplicate,.create .same,
   .create .zero,.create .small,
   .create .negative,.create .excessive,
   .create .late,.create .nonce,
   .create .missing,.create (.bad false),
   .create (.deposit false false),.create (.deposit false true),
   .gap false .maker,.gap false .input,
   .gap false .output,.gap false .amount,
   .gap false .minimum,.gap false .bps,
   .gap false .deadline,.gap false .status,
   .create (.bad true),.create (.deposit true false),
   .create (.deposit true true),.gap true .maker,
   .gap true .input,.gap true .output,
   .gap true .amount,.gap true .minimum,
   .gap true .bps,.gap true .deadline,
   .gap true .status,.cancel .wrong,
   .cancel .closed,.cancel (.transfer .zero),
   .cancel (.transfer .self),.cancel (.transfer .paid),
   .fill .closed,.fill .low,
   .fill .late,.fill .self,
   .fill .missing,.fill (.bad false),
   .fill (.missingOutput false),.fill (.badOutput false false),
   .fill (.settle false false .same false .zero),.fill (.settle false false .same false .self),
   .fill (.settle false false .same false .paid),.fill (.settle false false .same true .zero),
   .fill (.settle false false .same true .self),.fill (.settle false false .same true .paid),
   .fill (.settle false false .zero false .zero),.fill (.settle false false .zero false .self),
   .fill (.settle false false .zero false .paid),.fill (.settle false false .zero true .zero),
   .fill (.settle false false .zero true .self),.fill (.settle false false .zero true .paid),
   .fill (.settle false false .paid false .zero),.fill (.settle false false .paid false .self),
   .fill (.settle false false .paid false .paid),.fill (.settle false false .paid true .zero),
   .fill (.settle false false .paid true .self),.fill (.settle false false .paid true .paid),
   .fill (.badOutput false true),.fill (.settle false true .same false .zero),
   .fill (.settle false true .same false .self),.fill (.settle false true .same false .paid),
   .fill (.settle false true .same true .zero),.fill (.settle false true .same true .self),
   .fill (.settle false true .same true .paid),.fill (.settle false true .zero false .zero),
   .fill (.settle false true .zero false .self),.fill (.settle false true .zero false .paid),
   .fill (.settle false true .zero true .zero),.fill (.settle false true .zero true .self),
   .fill (.settle false true .zero true .paid),.fill (.settle false true .paid false .zero),
   .fill (.settle false true .paid false .self),.fill (.settle false true .paid false .paid),
   .fill (.settle false true .paid true .zero),.fill (.settle false true .paid true .self),
   .fill (.settle false true .paid true .paid),.fill (.bad true),
   .fill (.missingOutput true),.fill (.badOutput true false),
   .fill (.settle true false .same false .zero),.fill (.settle true false .same false .self),
   .fill (.settle true false .same false .paid),.fill (.settle true false .same true .zero),
   .fill (.settle true false .same true .self),.fill (.settle true false .same true .paid),
   .fill (.settle true false .zero false .zero),.fill (.settle true false .zero false .self),
   .fill (.settle true false .zero false .paid),.fill (.settle true false .zero true .zero),
   .fill (.settle true false .zero true .self),.fill (.settle true false .zero true .paid),
   .fill (.settle true false .paid false .zero),.fill (.settle true false .paid false .self),
   .fill (.settle true false .paid false .paid),.fill (.settle true false .paid true .zero),
   .fill (.settle true false .paid true .self),.fill (.settle true false .paid true .paid),
   .fill (.badOutput true true),.fill (.settle true true .same false .zero),
   .fill (.settle true true .same false .self),.fill (.settle true true .same false .paid),
   .fill (.settle true true .same true .zero),.fill (.settle true true .same true .self),
   .fill (.settle true true .same true .paid),.fill (.settle true true .zero false .zero),
   .fill (.settle true true .zero false .self),.fill (.settle true true .zero false .paid),
   .fill (.settle true true .zero true .zero),.fill (.settle true true .zero true .self),
   .fill (.settle true true .zero true .paid),.fill (.settle true true .paid false .zero),
   .fill (.settle true true .paid false .self),.fill (.settle true true .paid false .paid),
   .fill (.settle true true .paid true .zero),.fill (.settle true true .paid true .self),
   .fill (.settle true true .paid true .paid)]

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem exhaustive (p : Path) : p ∈ paths := by
  cases p <;> repeat' first | decide +kernel | (rename_i x; cases x)

end SoraSwap.CodeIntentSpec
