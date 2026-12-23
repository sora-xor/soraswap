/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginStep

/-! Ordered host interactions for the compiled margin registry. Fields
in an expression refer to the most recent preceding lookup. In particular,
recalc loads the new exposure or collateral before writing health. -/
namespace SoraSwap.CodeMarginSpec
open CodeMarginMachine

def key (i : Nat) (arg : Cell := .id) : Cell := .key i (.encoded 0 arg)
def value (i : Nat) (arg : Cell := .id) := Cell.field (key i arg)
def get (i : Nat) (arg : Cell := .id) := Event.lookup (key i arg)
def set (i t : Nat) (v : Cell) (arg : Cell := .id) := Event.write (key i arg) (.encoded t v)
def m (i : Nat) := value i .market
def linked (i : Nat) := value i (value 15)

def success (log : List Event) (out : List Cell := [.raw 0]) : Result := ⟨.returned out,log⟩
def abort (log : List Event) (code : Nat) : Result := ⟨.aborted 17 code,log ++ [.publish (.lit 17)]⟩

def equal (a b : Cell) : List Event := [.publish a,.publish b,.test 0x5f b a]
def positive (a : Cell) := Event.test 0x1014e a (.lit 12)
def pay (arg a b q : Cell) : List Event :=
  let args := [a,b,value 33 arg,q,Cell.raw 0]
  [get 33 arg,get 23 arg,get 33 arg] ++ args.map Event.publish ++ [.payment 2182 44 args]

def listed := [get 20 .market]
def control := listed ++ listed ++ equal (m 20) .authority
def existsRow := [get 1,get 15]
def marketOf := existsRow ++ [get 15]
def own := existsRow ++ [get 1] ++ equal (value 1) .authority
def marketCheck := marketOf ++ equal (value 15) .market

def weight := listed ++ [.test 0x1012b .weight (.lit 41),.test 0x1012a .weight (.lit 13)]
def threshold := weight ++ [.test 0x1012b .threshold (.lit 41),.test 0x1012a .threshold (.lit 13)]
def registration := [set 20 19 .authority .market,set 33 34 .asset .market,set 23 19 .vault .market,
  set 39 7 .weight .market,set 32 7 .threshold .market]

def register : Register → Result
  | .duplicate => abort listed 2
  | .lowWeight => abort (weight.take 2) 3
  | .highWeight => abort weight 3
  | .lowThreshold => abort (threshold.take 4) 4
  | .highThreshold => abort threshold 4
  | .saved => success (threshold ++ registration)

def lower := control ++ [.test 0x1012c .penalty (.lit 41)]
def upper := lower ++ [.test 0x1012a .penalty (.lit 45)]
def configure : Configure → Result
  | .missing => abort listed 1
  | .wrong => abort control 8
  | .low => abort lower 18
  | .high => abort upper 18
  | .saved => success (upper ++ [set 37 7 .penalty .market])

def product (mode : Nat) := Cell.mulDiv (.decimal (value 5)) (linked 39) (.lit 42) (.lit 36) (.raw mode)
def score (shift : Bool) :=
  let numerator := if shift then Cell.product (.lit 44) (.lit 43) else .lit 44
  let denominator := if shift then Cell.product (.decimal (value 5)) (.product (linked 39) (.lit 43))
    else product 2
  Cell.mulDiv (.decimal (value 3)) numerator denominator (.lit 36) (.raw 2)
def rating : Recalc → Cell
  | .zero => .lit 13
  | .normal => score false
  | .shifted => score true

def recalc (c : Recalc) : List Event :=
  marketOf ++ [get 3,get 5,.test 0x1014a (value 5) (.lit 12)] ++
    (if c = .zero then [] else [get 39 (value 15),.publish (value 5),
      .test 0x10128 (product 2) (product 3),.publish (value 3)]) ++ [set 6 7 (rating c)]

def fresh := [set 1 19 .authority,set 15 0 .market,set 3 4 (.lit 12),set 5 4 (.lit 12),
  set 6 7 (.lit 13),set 8 9 (.lit 11)]
def funding := listed ++ [positive .qty]
def status := funding ++ [get 1]
def prepared (new : Bool) :=
  status ++ (if new then fresh else own ++ marketCheck) ++ [get 23 .market] ++ equal .authority (m 23)
def added (new : Bool) (c : Recalc) :=
  prepared new ++ pay .market .authority (m 23) .qty ++
    [get 3,set 3 4 (.addQ (value 3) .qty)] ++ recalc c
def deposit : Deposit → Result
  | .missing => abort listed 1
  | .zero => abort funding 9
  | .wrong => abort (status ++ own) 6
  | .other => abort (status ++ own ++ marketCheck) 7
  | .self new => abort (prepared new) 19
  | .opened => success (added true .zero)
  | .added c => success (added false c)

def redeem := own ++ [positive .qty]
def enough := redeem ++ [get 3,.test 0x1014f (value 3) .qty]
def reduced (c : Recalc) := enough ++ [set 3 4 (.subQ (value 3) .qty)] ++ recalc c ++
  marketOf ++ [get 32 (value 15),get 6,.test 0x1012c (value 6) (linked 32)]
def withdraw : Withdraw → Result
  | .absent => abort [get 1] 5
  | .wrong => abort own 6
  | .zero => abort redeem 9
  | .short => abort enough 10
  | .checked c false => abort (reduced c) 13
  | .checked c true => success (reduced c ++ [get 23 (value 15)] ++
      pay (value 15) (linked 23) .authority .qty)

def consent := own ++ marketCheck ++ [get 5,.test 0x1014f .qty (value 5)]
def approve : Approve → Result
  | .absent => abort [get 1] 5
  | .wrong => abort own 6
  | .other => abort (own ++ marketCheck) 7
  | .short => abort consent 17
  | .saved => success (consent ++ [set 18 4 .qty])

def managed := control ++ existsRow ++ marketCheck
def quantity := managed ++ [positive .qty]
def cap (b : Bool) := if b then value 18 else Cell.lit 12
def increased := Cell.addQ (value 5) .qty
def limit (b : Bool) := quantity ++ [get 5,get 18,.test 0x1014d increased (cap b)]
def lock : Lock → Result
  | .missing => abort listed 1
  | .wrong => abort control 8
  | .absent => abort (control ++ [get 1]) 5
  | .other => abort managed 7
  | .zero => abort quantity 11
  | .denied b => abort (limit b) 16
  | .saved shift => success (limit true ++ [set 5 4 increased] ++
      recalc (if shift then .shifted else .normal))

def exposure := quantity ++ [get 5,.test 0x1014f (value 5) .qty]
def release : Release → Result
  | .missing => abort listed 1
  | .wrong => abort control 8
  | .absent => abort (control ++ [get 1]) 5
  | .other => abort managed 7
  | .zero => abort quantity 11
  | .short => abort exposure 12
  | .saved c => success (exposure ++ [set 5 4 (.subQ (value 5) .qty)] ++ recalc c)

def check := existsRow ++ marketOf ++ [get 6,get 32 (value 15),.test 0x10129 (value 6) (linked 32)]
def query := check ++ [get 3,get 5,get 33 (value 15),.publish (linked 33),.definition (linked 33)]
def rate (arg : Cell) (configured : Bool) := if configured then value 37 arg else Cell.lit 38
def owed (e c : Bool) :=
  Cell.seize (value 5) (.sum (.lit 13) (rate (value 15) c)) (.lit 13)
    (if e then .scale (linked 33) else .lit 36) (.raw 2)
def taken (e c b : Bool) := if b then value 3 else owed e c
def liquidation (e c b positiveAmount : Bool) :=
  let q := taken e c b
  query ++ [.explicit (linked 33),get 37 (value 15),.test 0x1014e (owed e c) (value 3),
     set 3 4 (.subQ (value 3) q),set 5 4 (.lit 12),set 6 7 (.lit 13),
     get 8,set 8 9 (.addI (value 8) (.lit 2)),positive q] ++
    (if positiveAmount then [get 23 (value 15),get 20 (value 15),get 20 (value 15)] ++
      pay (value 15) (linked 23) (linked 20) q else [])
def liquidate : Liquidate → Result
  | .absent => abort [get 1] 5
  | .healthy => abort check 14
  | .missing => abort query 15
  | .settled e c b p => success (liquidation e c b p) [taken e c b]

def spec : Path → Result
  | .register r => register r
  | .configure r => configure r
  | .deposit r => deposit r
  | .withdraw r => withdraw r
  | .approve r => approve r
  | .lock r => lock r
  | .release r => release r
  | .liquidate r => liquidate r
  | .main => success [] [.lit 2]
  | .market b => success (listed ++ [get 39 .market,get 32 .market])
      (if b then [.lit 2,m 39,m 32] else [.lit 11,.lit 41,.lit 41])
  | .health b => success [get 1,get 3,get 5,get 6,get 8]
      (if b then [.lit 2,value 3,value 5,value 6,value 8]
       else [.lit 11,.lit 12,.lit 12,.lit 13,.lit 11])
  | .approval b => success [get 18] [cap b]
  | .penalty b => success [get 37 .market] [rate .market b]

def paths : List Path :=
  [.main,.health false,.health true,
   .approval false,.approval true,.market false,
   .market true,.penalty false,.penalty true,
   .register .duplicate,.register .lowWeight,.register .highWeight,
   .register .lowThreshold,.register .highThreshold,.register .saved,
   .configure .missing,.configure .wrong,.configure .low,
   .configure .high,.configure .saved,.deposit .missing,
   .deposit .zero,.deposit .wrong,.deposit .other,
   .deposit (.self false),.deposit (.self true),.deposit .opened,
   .deposit (.added .zero),.deposit (.added .normal),.deposit (.added .shifted),
   .withdraw .absent,.withdraw .wrong,.withdraw .zero,
   .withdraw .short,.withdraw (.checked .zero false),.withdraw (.checked .zero true),
   .withdraw (.checked .normal false),.withdraw (.checked .normal true),.withdraw (.checked .shifted false),
   .withdraw (.checked .shifted true),.approve .absent,.approve .wrong,
   .approve .other,.approve .short,.approve .saved,
   .lock .missing,.lock .wrong,.lock .absent,
   .lock .other,.lock .zero,.lock (.denied false),
   .lock (.denied true),.lock (.saved false),.lock (.saved true),
   .release .missing,.release .wrong,.release .absent,
   .release .other,.release .zero,.release .short,
   .release (.saved .zero),.release (.saved .normal),.release (.saved .shifted),
   .liquidate .absent,.liquidate .healthy,.liquidate .missing,
   .liquidate (.settled false false false false),.liquidate (.settled false false false true),.liquidate (.settled false false true false),
   .liquidate (.settled false false true true),.liquidate (.settled false true false false),.liquidate (.settled false true false true),
   .liquidate (.settled false true true false),.liquidate (.settled false true true true),.liquidate (.settled true false false false),
   .liquidate (.settled true false false true),.liquidate (.settled true false true false),.liquidate (.settled true false true true),
   .liquidate (.settled true true false false),.liquidate (.settled true true false true),.liquidate (.settled true true true false),
   .liquidate (.settled true true true true)]

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem exhaustive (p : Path) : p ∈ paths := by
  cases p <;> repeat' first | decide +kernel | (rename_i x; cases x)

end SoraSwap.CodeMarginSpec
