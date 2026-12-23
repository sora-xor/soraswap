/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSeedStep

/-! Transcripts specified in execution order. The pool receives the
two deposits as separate arguments. Only positive returned shares
authorize the five accounting writes. -/
namespace SoraSwap.CodeSeedSpec
open CodeSeedMachine

def ok (xs : List Event) (v : Cell := .raw 0) : Result := ⟨.returned [v],xs⟩
def fail (xs : List Event) (n : Nat) : Result := ⟨.aborted 2 n,xs ++ [.publish (.lit 2)]⟩
def get := Event.lookup
def put (i t : Nat) (v : Cell) := Event.write i (.encoded t v)
def compare (pc : Nat) (a b : Cell) : List Event :=
  [.publish a,.publish b,.test pc 0x5f b a]
def pos (pc : Nat) (v : Cell) := Event.test pc 0x1014e v (.lit 19)
def add := Cell.binary 0x10143

def move (self : Option Bool) :=
  let start := [pos 480 .qty]
  let checked := start ++ compare 526 .src .dst
  let args : List Cell := [.src,.dst,.asset,.qty,.raw 0]
  match self with
  | none => ok start
  | some true => ok checked
  | some false => ok (checked ++ args.map Event.publish ++ [Event.payment 508 0x2c args])

def initWrites : List Event :=
  [put 16 13 (.lit 15),put 0 1 .authority,put 9 1 .guardian,put 12 13 (.lit 15),
   put 4 5 .pool,put 6 7 .baseAsset,put 8 7 .quoteAsset,put 10 1 .subject,put 11 1 .factory,
   put 18 13 (.lit 17),put 21 20 (.lit 19),put 22 20 (.lit 19),put 23 20 (.lit 19),
   put 24 13 (.lit 17)]

def initChecks :=
  [compare 156 .baseAsset .quoteAsset,compare 174 .subject .authority,
   compare 347 .factory .authority,compare 357 .factory .subject,
   compare 369 .guardian .authority,compare 379 .guardian .subject,compare 389 .guardian .factory]

def initSeed (a : Init) :=
  let tested := (initChecks.take (a.ctorIdx+1)).flatten
  match a with
  | .assets => fail tested 1
  | .valid => ok (tested ++ initWrites)
  | _ => fail tested 2

def stages : List Event :=
  [get 11,get 10,get 6,.call 639 .move [.field 11,.field 10,.field 6,.baseQty],
   get 11,get 10,get 8,.call 666 .move [.field 11,.field 10,.field 8,.quoteQty],
   get 4,.nested 685 (.field 4) (.lit 27) [.baseQty,.quoteQty] 112]

def totals : List Event :=
  [get 18,put 18 13 (.binary 0x10105 (.field 18) (.lit 15)),
   get 21,put 21 20 (add (.field 21) .baseQty),get 22,put 22 20 (add (.field 22) .quoteQty),
   get 23,put 23 20 (add (.field 23) (.out 685)),put 24 13 .height]

def seed (a : Seed) :=
  let openGate := [get 12,.test 569 0x1010a (.field 12) (.lit 17)]
  let sender := openGate ++ [get 11] ++ compare 591 (.field 11) .authority
  let first := sender ++ [pos 602 .baseQty]
  let second := first ++ [pos 806 .quoteQty]
  let minted := second ++ stages ++ [pos 689 (.out 685)]
  match a with
  | .paused => fail openGate 5
  | .authority => fail sender 7
  | .base => fail first 8
  | .quote => fail second 8
  | .shares => fail minted 9
  | .valid => ok (minted ++ totals) (.out 685)

def permission (validName : Option Bool) (enable : Bool) :=
  let check : List Event := [.call 826 .ownerCheck [],.publish .json,.publish (.lit 31),
    .readName .json (.lit 31)]
  let field := if validName.isSome then Cell.name else Cell.lit 34
  let tested := check ++ compare 846 field (.lit 32)
  if validName.getD false then
    ok (tested ++ [get 4,.nested 867 (.field 4) (.lit 33) [] 80,.publish (.out 867),.publish .json,
      if enable then .permission 879 0x34 (.out 867) .json else .permission 905 0x35 (.out 867) .json])
  else fail tested 10

def pause (a : Pause) :=
  let start := [Event.test 918 0x1010a .paused (.lit 17)]
  let checked := start ++ [.test 974 0x1010a .paused (.lit 15)]
  let one := Event.test 931 0x1010a .paused (.lit 15)
  let admin := checked ++ [one,get 0] ++ compare 947 (.field 0) .authority
  let both := admin ++ [get 9] ++ compare 990 (.field 9) .authority
  let save := put 12 13 .paused
  match a with
  | .invalid => fail checked 6
  | .resume => ok (start ++ [one,.call 1004 .ownerCheck [],save])
  | .owner => ok (admin ++ [save])
  | .guardian => ok (both ++ [save])
  | .denied => fail both 4

def view (keys : List Nat) : Result := ⟨.returned (keys.map Cell.field),keys.map get⟩

def spec : Path → Result
  | .ownerCheck b =>
    let tested := [get 0] ++ compare 19 (.field 0) .authority
    if b then ok tested else fail tested 3
  | .move b => move b
  | .subject => ok [] .subject
  | .config => view [4,6,8,0,9,10,11,12]
  | .main => view [16]
  | .state => view [18,21,22,23,24]
  | .count => view [18]
  | .initSeed a => initSeed a
  | .seed a => seed a
  | .permission b e => permission b e
  | .pause a => pause a

end SoraSwap.CodeSeedSpec
