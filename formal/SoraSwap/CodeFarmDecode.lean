/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmCarry

/-! Recognize ordered effects and final registers, independently of the
path selector. In particular a later failure can still require an earlier
ownership check, accrual, or slot update. Keep those calls in order. -/
namespace SoraSwap.CodeFarmDecode
open CodeFarmMachine (Accrual Advance Event Cell Path Result)
open CodeFarmSpec (setRow put key global atKey intDec qtyDec subI times plus minus addQ subQ)
open CodeFarmQuestions (paths exhaustive)
open CodeFarmSelect (Input select)
open CodePolicy (Loaded)

inductive Tick where
  | rewind | same | idle | emit (cap active : Bool)
  deriving DecidableEq, Repr

inductive Credit where
  | skip | simple | fractional (converted : Option Bool) (sole : Bool)
  deriving DecidableEq, Repr

inductive Plan where
  | checked (ok : Bool)
  | owner (ok : Option Bool)
  | move (self : Option Bool)
  | advance (t : Tick)
  | accrue (c : Credit)
  | initFarm | sync | fund (positive : Bool)
  | stake (fresh : Option Bool) | unstake (enough : Option Bool)
  | claim (payment : Option (Bool × Bool))
  deriving DecidableEq, Repr

def ok (xs : List Event) (v : Cell := .raw 0) : Result := ⟨.returned [v],xs⟩
def abort (xs : List Event) (n : Nat) : Result := ⟨.aborted 21 n,xs⟩

def tick : Tick → Result
  | .rewind => abort [] 3
  | .same => ok [put 37 4 .height] (.lit 8)
  | .idle => ok [put 36 4 .height,put 37 4 .height] (.lit 8)
  | .emit cap active =>
    let raw := times (qtyDec (global 35)) (intDec (subI .height (global 36)))
    let q := if cap then global 38 else Cell.out 2230
    let total := global 15
    let scaled := plus (times (qtyDec q) (.lit 12)) (.out 2288)
    let index := Cell.unary 0x1012d (.div 0x10126 scaled (qtyDec total) (.lit 19) (.raw 0))
    let update := [Event.call 2288 .carry [total],
      put 16 7 (minus scaled (times (intDec index) (qtyDec total))),
      put 17 2 total,put 3 4 (.binary 0x10105 (global 3) index),put 38 2 (subQ (global 38) q)]
    ok ([.call 2230 .checked [raw]] ++ (if active then update else []) ++
      [put 36 4 .height,put 37 4 .height]) q

def credit (c : Credit) : Result :=
  let staked := atKey 1
  let change := intDec (subI (global 3) (atKey 5))
  let record := fun q => setRow 14 2 (addQ (atKey 14) q)
  let effects : List Event := match c with
    | .skip => []
    | .simple => [record (.mulDiv 0x10150 staked change (.lit 12) (.lit 13) (.raw 2))]
    | .fractional b sole =>
      let active := match b with
        | none => []
        | some stored =>
          let debt := if stored then atKey 6 else Cell.lit 10
          let earned := minus (plus (times (qtyDec staked) change) (.out 136)) debt
          [Event.call 190 .checked [.div 0x10126 earned (.lit 12) (.lit 13) (.raw 2)],
           record (.out 190)]
      [.call 136 .carry [staked]] ++ active ++
        if sole then [put 16 7 (.lit 10),put 17 2 (.lit 8),setRow 6 7 (.lit 10)]
        else [setRow 6 7 (.out 136)]
  ok (effects ++ [setRow 5 4 (global 3)])

def creation : List Event :=
  [setRow 20 22 .authority,setRow 14 2 (.lit 8),setRow 32 2 (.lit 8),
   setRow 5 4 (global 3),setRow 1 2 (.lit 8)]

def shape : Plan → Result
  | .advance t => tick t
  | .accrue c => credit c
  | .checked true => ok [.convert .amount] .converted
  | .checked false => abort [.convert .amount] 8
  | .owner none => abort [] 1
  | .owner (some false) => abort [] 2
  | .owner (some true) | .move none => ok []
  | .move (some true) => abort [] 10
  | .move (some false) => ok [.payment 1656 0x2c [.src,.dst,.asset,.qty,.raw 0]]
  | .sync => ok [.call 2107 .advance [.height]] (.out 2107)
  | .fund false => abort [] 4
  | .fund true => ok [.call 1199 .advance [.height],
      .call 1223 .move [.authority,global 29,global 26,.qty],put 38 2 (addQ (global 38) .qty)] .qty
  | .stake none => abort [] 5
  | .stake (some fresh) =>
    let q := addQ (atKey 1) .qty
    ok ([.call 1824 .advance [.height]] ++
      (if fresh then creation else [.call 1846 .owner [.id,.authority]]) ++
      [.call 1852 .accrue [.id],.call 1873 .move [.authority,global 29,global 34,.qty],
       setRow 1 2 q,put 15 2 (addQ (global 15) .qty),.call 1954 .carry [q],setRow 6 7 (.out 1954)])
  | .unstake none => abort [.call 2493 .owner [.id,.authority]] 5
  | .unstake (some false) => abort [.call 2493 .owner [.id,.authority],.call 2514 .advance [.height]] 6
  | .unstake (some true) =>
    let q := subQ (atKey 1) .qty
    ok [.call 2493 .owner [.id,.authority],.call 2514 .advance [.height],
        .call 2562 .accrue [.id],.call 2583 .move [global 29,.authority,global 34,.qty],
        setRow 1 2 q,put 15 2 (subQ (global 15) .qty),.call 2640 .carry [q],setRow 6 7 (.out 2640)]
  | .claim b =>
    let pre := [Event.call 782 .owner [.id,.authority],.call 794 .advance [.height],
      .call 804 .accrue [.id]]
    match b with
    | none => abort pre 9
    | some (_,false) => abort pre 7
    | some (explicit,true) =>
      let digits := if explicit then Cell.scale (global 26) else Cell.lit 13
      let q := Cell.div 0x10147 (atKey 14) (.lit 28) digits (.raw 2)
      ok (pre ++ [.call 908 .move [global 29,.authority,global 26,q],
        setRow 14 2 (subQ (atKey 14) q),put 31 2 (addQ (global 31) q),
        setRow 32 2 (addQ (atKey 32) q),setRow 5 4 (global 3)])
  | .initFarm =>
    ok [put 34 27 .stakeAsset,put 26 27 .reward,put 29 22 .vault,put 35 2 .rate,
      put 15 2 (.lit 8),put 38 2 (.lit 8),put 31 2 (.lit 8),put 36 4 .height,
      put 37 4 .height,put 3 4 (.lit 19),put 16 7 (.lit 10),put 17 2 (.lit 8)]

def patterns : CodeFarmMachine.Frame → List Plan
  | .owner => [.owner none,.owner (some false),.owner (some true)]
  | .checked => [.checked false,.checked true]
  | .move => [.move none,.move (some false),.move (some true)]
  | .advance => [.advance .rewind,.advance .same,.advance .idle] ++
      [false,true].flatMap fun c => [.advance (.emit c false),.advance (.emit c true)]
  | .accrue => [.accrue .skip,.accrue .simple] ++
      [none,some false,some true].flatMap fun b =>
        [.accrue (.fractional b false),.accrue (.fractional b true)]
  | .root .initFarm => [.initFarm]
  | .root .sync => [.sync]
  | .root .fund => [.fund false,.fund true]
  | .root .stake => [.stake none,.stake (some false),.stake (some true)]
  | .root .unstake => [.unstake none,.unstake (some false),.unstake (some true)]
  | .root .claim => [.claim none,.claim (some (false,false)),.claim (some (false,true)),.claim (some (true,true))]
  | _ => []

def project (r : Result) : Result := {r with log := r.log.filter CodeFarmCarry.effect}

def parse (m : CodeFarmMachine.Frame) (r : Result) :=
  (patterns m).find? fun p => shape p == project r

theorem complete {m r p} (h : parse m r = some p) : shape p = project r :=
  by
    unfold parse at h
    have test := List.find?_some h
    exact eq_of_beq test

def expected : Path → Option Plan
  | .owner b => some (.owner b)
  | .move b => some (.move b)
  | .checked b => some (.checked b)
  | .advance .rewind => some (.advance .rewind)
  | .advance .same => some (.advance .same)
  | .advance (.emit c a) => some (.advance (.emit c a))
  | .advance _ => some (.advance .idle)
  | .accrue _ (.simple true) => some (.accrue .simple)
  | .accrue stored (.fractional _ b s) =>
    some (.accrue (.fractional (if b then some stored else none) s))
  | .accrue .. => some (.accrue .skip)
  | .initFarm => some .initFarm
  | .sync => some .sync
  | .fund b => some (.fund b)
  | .stake b => some (.stake b)
  | .unstake b => some (.unstake b)
  | .claim (some (_,false)) => some (.claim (some (false,false)))
  | .claim b => some (.claim b)
  | _ => none

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem inspected : paths.all (fun p => parse p.frame (CodeFarmSpec.spec p) == expected p) = true := by
  decide +kernel

def decode (file : CodeImage.File) (f : Input) :=
  (CodeFarmGuards.inspect file f).bind (parse f.method)

theorem decoded {x : Loaded} (h : CodeFarmImage.Checked x) (f : Input) :
    decode x.file f = expected (select f) := by
  rw [decode,CodeFarmGuards.actual h,Option.bind_some]
  conv => lhs; arg 1; rw [← CodeFarmSelect.frame f]
  exact eq_of_beq (List.all_eq_true.mp inspected _ (exhaustive (select f)))

end SoraSwap.CodeFarmDecode
