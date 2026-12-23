/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeVaultStep

/-!
Independent expected traces for all outcomes in the registered-record
projection, plus missing configuration branches. Aborts observe just
the prefix ending at the failed guard and publish the error table.
-/
namespace SoraSwap.CodeVaultSpec
open CodeVaultMachine

def key (i : Nat) (k : Cell := .vault) : Cell := .key i (.encoded 0 k)

def amount (i op : Nat) (v : Cell := .qty) (k : Cell := .vault) : Event :=
  .write (key i k) (.encoded 15 (.calc op (.field i) v))

def payment (pc op : Nat) (args : List Cell) :=
  args.map Event.publish ++ [.payment pc op args]

def deposit : List Event :=
  [.lookup (key 1),.test 0x1014e .qty (.lit 24),.lookup (key 16),.lookup (key 32),
   .lookup (key 18),.publish .authority,.publish (.field 18),.test 0x5f (.field 18) .authority] ++
  payment 951 0x2c [.authority,.field 18,.field 16,.qty,.raw 0] ++
  payment 967 0x22 [.authority,.field 32,.qty] ++
  [.lookup (key 33),amount 33 0x10143,.lookup (key 34),amount 34 0x10143]

def delayValue : Delay → Cell
  | .sync => .lit 22
  | .defaultOne => .lit 11
  | .configured => .field 41

def request (scale : Bool) (d : Delay) : List Event :=
  [.lookup (key 1),.lookup (key 7 .rid),.test 0x1014e .qty (.lit 24),
   .lookup (key 34),.test 0x1014f (.field 34) .qty,
   .lookup (key 16),.publish (.field 16),.definition (.field 16),
   .test 0x1014a (.rounded (if scale then .scale else .lit 46)) .qty,.lookup (key 32)] ++
  payment 2419 0x23 [.authority,.field 32,.qty] ++
  [amount 34 0x10144,.lookup (key 33),amount 33 0x10144,.lookup (key 19),amount 19 0x10143,
   .write (key 7 .rid) (.encoded 8 .authority),.write (key 13 .rid) (.encoded 0 .vault),
   .write (key 14 .rid) (.encoded 15 .qty),
   .lookup (key 40),.test 0x1010a (.field 40) (.lit 22)] ++
  (if d = .sync then [] else [.lookup (key 41)]) ++
  [.write (key 12 .rid) (.encoded 10 (.calc 0x10105 .slot (delayValue d))),
   .write (key 9 .rid) (.encoded 10 (.lit 11)),.lookup (.lit 35),
   .write (.lit 35) (.encoded 10 (.calc 0x10105 (.field 35) (.lit 11))),
   .write (.key 39 (.encoded 10 (.field 35))) (.encoded 0 .rid)]

def claim (ready : Bool) : List Event :=
  [.lookup (key 7 .rid),.lookup (key 7 .rid),.publish (.field 7),.publish .authority,
   .test 0x5f .authority (.field 7),.lookup (key 9 .rid),.test 0x1010a (.field 9) (.lit 11)] ++
  (if ready then [.test 0x1010a (.field 9) (.lit 23)] else []) ++
  [.test 0x1010a (.field 9) (.lit 11)] ++
  (if ready then [] else [.lookup (key 12 .rid),.test 0x1010f .slot (.field 12)]) ++
  [.lookup (key 13 .rid),.lookup (key 13 .rid),.lookup (key 14 .rid),
   .lookup (key 16 (.field 13)),.lookup (key 18 (.field 13))] ++
  payment 434 0x2c [.field 18,.authority,.field 16,.field 14,.raw 0] ++
  [.lookup (key 19 (.field 13)),amount 19 0x10144 (.field 14) (.field 13),
   .write (key 9 .rid) (.encoded 10 (.lit 20))]

def abort (log : List Event) (n code : Nat) : Result :=
  ⟨.aborted 2 code,log.take n ++ [.publish (.lit 2)]⟩

def spec : Path → Result
  | .noVault _ => abort deposit 1 4
  | .zero false => abort deposit 2 8
  | .noUnderlying => abort deposit 3 20
  | .noShare => abort deposit 4 20
  | .noCustody => abort deposit 5 20
  | .self => abort deposit 8 25
  | .deposit => ⟨.returned,deposit⟩
  | .duplicate => abort (request true .sync) 2 12
  | .zero true => abort (request true .sync) 3 13
  | .insufficient => abort (request true .sync) 5 15
  | .noBacking => abort (request true .sync) 6 20
  | .noDefinition => abort (request true .sync) 8 20
  | .badPrecision b => abort (request b .sync) 9 27
  | .noShareToBurn b => abort (request b .sync) 10 20
  | .request b d => ⟨.returned,request b d⟩
  | .unknown => abort (claim false) 1 16
  | .wrongOwner => abort (claim false) 5 17
  | .closed => abort (claim true) 8 18
  | .early => abort (claim false) 10 19
  | .noBinding b => abort (claim b) (11-b.toNat) 16
  | .noPayout b => abort (claim b) (14-b.toNat) 20
  | .noSource b => abort (claim b) (15-b.toNat) 20
  | .claim b => ⟨.returned,claim b⟩

def casesToCheck : List Path :=
  [.noVault false,.noVault true,.zero false,.zero true,.noUnderlying,.noShare,.noCustody,.self,
   .deposit,.duplicate,.insufficient,.noBacking,.noDefinition,.unknown,.wrongOwner,.closed,.early] ++
  [false,true].flatMap (fun b =>
    [.badPrecision b,.noShareToBurn b,.request b .sync,.request b .defaultOne,.request b .configured,
     .noBinding b,.noPayout b,.noSource b,.claim b])

theorem exhaustive (p : Path) : p ∈ casesToCheck := by
  cases p <;> (try cases ‹Bool›) <;> (try cases ‹Delay›) <;> decide

end SoraSwap.CodeVaultSpec
