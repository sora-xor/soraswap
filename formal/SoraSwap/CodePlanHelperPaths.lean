/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePlanHelperMachine

/-!
All branch combinations of the private index, reserve and scale helpers.
The finite checks execute instructions including the jump to the common
error handler and the nested call from available_output to floor_asset_amount.
-/
namespace SoraSwap.CodePlanHelper
open CodeImage (File)
open CodePlanImage (Verified)
open CodePlanBlocks (callees)
open CodePlanFetch (Program select read)

inductive Query where
  | absolute (negative : Bool)
  | adjacent (descending found valid : Bool)
  | reserve (base found : Bool)
  | definition (found explicit : Bool)
  | floor
  | available (bounded : Bool)
  deriving DecidableEq, Repr

def execute (code : Program) : Query → Result
  | .absolute negative => run code {negative} (initial 1 1) 32
  | .adjacent descending found valid => run code {descending,found,valid} (initial 985 2) 96
  | .reserve base found => run code {found} (initial (if base then 1534 else 1589) 1) 64
  | .definition found explicit => run code {found,explicit} (initial 1255 1) 56
  | .floor => run code {} (initial 3176 2) 32
  | .available bounded => run code {bounded} (initial 1300 3) 80

def expected : Query → Answer × List Nat
  | .absolute negative => (.success (if negative then .negated else .arg 0),[])
  | .adjacent descending found valid =>
    let path := if descending then 25 else 26
    let value := if found then Cell.field path else .lit (if descending then 30 else 29)
    (if valid then .success value else .error 12,[path])
  | .reserve base found =>
    let path := if base then 18 else 20
    (.success (if found then .field path else .lit 37),[path])
  | .definition found explicit =>
    (if found then .success (if explicit then .scale else .lit 41) else .error 41,[3])
  | .floor => (.success .rounded,[])
  | .available bounded => (.success (if bounded then .lit 37 else .payable),[])

def inspect (f : File) (q : Query) := execute (select (read f callees.reverse)) q

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

theorem paths (q : Query) :
    execute (select callees.reverse) q = some (expected q) := by
  cases q with
  | absolute n => cases n <;> decide +kernel
  | adjacent d f v => cases d <;> cases f <;> cases v <;> decide +kernel
  | reserve b f => cases b <;> cases f <;> decide +kernel
  | definition f e => cases f <;> cases e <;> decide +kernel
  | available b => cases b <;> decide +kernel
  | floor => decide +kernel

theorem inspected {f : File} (image : Verified f) (q : Query) :
    inspect f q = some (expected q) := by
  rw [inspect,CodePlanFetch.exact image (by decide +kernel)]
  exact paths q

end SoraSwap.CodePlanHelper
