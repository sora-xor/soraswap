/- SPDX-License-Identifier: Apache-2.0 -/
import Lean.Elab.Term
import SoraSwap.CodeC10HubQuote
import SoraSwap.CodeC10PrincipalChecks
import SoraSwap.StatePrincipals

/-! Concrete runtime checks for all 22 physical n3x fields. Build a
compressed binary tree from the typed scalar values, then restore
the state from its commitment and point proofs in declaration order.
These synthetic checks exercise the checker independently of the
general proof of authenticated decoding. -/
namespace HubTree
open SoraSwap
open CodeC10HubBook (Names Terms values)
open CodeC10HubLayout (Field fields slot load)
open StatePrincipals (codec)
open StatePoint (Store Proof commitment)
open StateRoot (Bytes Word key right sharedBits)
open StateTree (Tree)
open AssetValues (Value)
open N3xExecution.Projection (emptyBook)

def address := "test.hub"

def account (i : UInt8) := Identifier.text codec.network (CodeC10PrincipalChecks.user i)
def asset (i : UInt8) := Identifier.text codec.network <| .asset
  [i,17,34,51,68,85,70,119,136,153,170,187,204,221,238,255]

def names : Names := ⟨account 17,asset 10,asset 11,asset 12,asset 13,account 18⟩
def terms : Terms := ⟨1000,1000,2500,2500,5000⟩
def initial := values names terms emptyBook

structure Row where
  path : Bytes
  digest : Word
  raw : Bytes

def row (addr : String) (f : Field) (v : Value) : Option Row := do
  guard (v.kind = f.2)
  let wire ← MixedAtom.encode codec.profile codec.network (NumericRecord.atom v)
  let raw := StateRecord.pack (StateRecord.Shape.scalar f.2).digest [wire]
  guard (StateCell.project codec (slot f) raw = some v)
  let path := StateCell.base addr f.1
  return ⟨path,key path,raw⟩

-- The root consumes the first differing bit in MSB-first order. Each
-- fork has two nonempty children. Equal digests cannot produce a fork.
def tree : Nat → Nat → List Row → Option Tree
  | _,_,[] => none
  | _,_,[x] => some (.entry x.path x.raw)
  | 0,_,_::_::_ => none
  | fuel+1,start,x::y::ys => do
    let rows := x::y::ys
    let offset ← (List.range (256-start)).find? fun k =>
      let i := (start+k).toUInt8
      rows.any fun r => right x.digest i != right r.digest i
    let next := start + offset
    let bit := next.toUInt8
    let (lefts,rights) := rows.partition fun r => !(right r.digest bit)
    let l ← tree fuel (next+1) lefts
    let r ← tree fuel (next+1) rights
    return .fork bit (sharedBits x.digest bit) l r

def build (address : String) (xs : List Value) : Option (Store × List Proof) := do
  guard (xs.length = fields.length)
  let rows ← (fields.zip xs).mapM fun (f,v) => row address f v
  let sorted := rows.mergeSort fun a b => (compare a.digest.val b.digest.val).isLE
  let db : Store := some (← tree rows.length 0 sorted)
  return (db,rows.map fun r => StateOpening.prove r.path db)

open Lean in
run_elab do
  unless [names.owner,names.vault,account 19].Nodup ∧
      [names.usdt,names.usdc,names.kusd,names.token].Nodup do
    throwError "expected distinct synthetic accounts and assets"
  let some (db,ps) := build address initial
    | throwError "unable to build n3x store and point proofs"
  let root := commitment db
  unless StatePoint.size db = 22 ∧ ps.length = 22 ∧
      load codec address root ps = some initial do
    throwError "n3x point proof round trip failed"
  let p::rest := ps | throwError "missing initialization proof"
  let some changed := row address ("HubInitialized",.integer) (.integer 0)
    | throwError "could not encode modified initialization flag"
  let altered := {p with answer := .found changed.raw}
  unless p.path = changed.path ∧ p.answer ≠ altered.answer ∧
      load codec address root (altered::rest) = none do
    throwError "initialization substitution survived the n3x root check"
  unless load codec address (commitment none) ps = none ∧
      load codec address root ps.reverse = none ∧
      load codec (address ++ ".other") root ps = none do
    throwError "mismatched n3x root, proof order or deployment accepted"

end HubTree
