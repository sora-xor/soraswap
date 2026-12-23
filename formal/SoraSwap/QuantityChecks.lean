/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QuantityPrivacy
import SoraSwap.QuantityVectors

/-! Negative cases use small artificial identifiers, never native
evidence. Exercise repeated self-payments which leave balances unchanged,
a zero-effect registration, and a supply change followed by a burn. -/
namespace SoraSwap.QuantityChecks
open StateRoot (Bytes)
open QuantityFact (Fact Grant)
open QuantitySource (Entry Statement Plan)
open QuantityVectors (unit state selfPay mint burn)
open Ledger (Op)

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

def q (x : Nat) := KeyedQuantity.encode ⟨.quantity,x,0⟩
def grant (k : UInt8) : Grant := ⟨[4],[k]⟩

def pay (k : UInt8) (j := 0) (middle := 5) : Fact Bytes :=
  ⟨j,grant k,[1],[9],q 2,.transfer ⟨[1],q 7,q middle⟩ ⟨[1],q middle,q 7⟩⟩

def issue (supply := 15) : Fact Bytes :=
  ⟨0,grant 5,[1],[9],q 5,.mint ⟨[0],q 3,q 8⟩ (q 10) (q supply)⟩
def destroy : Fact Bytes := ⟨1,grant 5,[1],[9],q 2,.burn ⟨[0],q 8,q 6⟩ (q 15) (q 13)⟩
def leaf (j : Nat) (rows : List (Fact Bytes)) : Statement := ⟨j,⟨7,[6],[7]⟩,[8],rows⟩
def entry (i : Nat) (id : UInt8) (body : Option Statement) : Entry :=
  ⟨i,[id],⟨[3],[4]⟩,body⟩
def plan (contexts : List UInt8) : Plan :=
  ⟨⟨[3],[4]⟩,some ⟨7,[6],[7]⟩,contexts.map grant,none,[]⟩
def keys : KeyedAssets.Registry 2 := ⟨fun _ i => [i.val.toUInt8],fun _ => [1]⟩
def db : KeyedImage.Extract := ⟨[],[([1],[9])]⟩
def test (ops : List (Op 2)) (p : Plan) (rows : List (Fact Bytes)) :=
  QuantityTape.check [] keys ⟨db,db⟩ p (entry 0 1 (some (leaf 0 rows)))
    (fun _ _ => true) (state 3 7) ops

theorem repetition :
    test [selfPay,selfPay] (plan [5,6]) [pay 5,pay 6 1] = true ∧
    test [selfPay,selfPay] (plan [5,6]) [pay 6,pay 5 1] = false ∧
    test [selfPay,selfPay] (plan [5,6]) [pay 5,pay 6] = false ∧
    test [selfPay,selfPay] (plan [5]) [pay 5] = false ∧
    test [selfPay] (plan [5,6]) [pay 5,pay 6 1] = false ∧
    test [selfPay] (plan [5]) [pay 5 0 7] = false := by decide +kernel

theorem alterations :
    test [selfPay] (plan [5]) [{ pay 5 with incarnation := [8] }] = false ∧
    test [selfPay] (plan [5]) [{ pay 5 with definition := [2] }] = false ∧
    test [selfPay] (plan [5]) [{ pay 5 with grant := ⟨[0],[5]⟩ }] = false ∧
    test [selfPay] (plan [5]) [{ pay 5 with amount := q 2 ++ [0] }] = false ∧
    test [selfPay] { plan [5] with route := ⟨[3],[5]⟩ } [pay 5] = false ∧
    test [selfPay] { plan [5] with roots := none } [pay 5] = false := by decide +kernel

theorem supply :
    test [mint,burn] (plan [5,5]) [issue,destroy] = true ∧
    test [mint,burn] (plan [5,5]) [issue 13,destroy] = false ∧
    test [mint,burn] (plan [5,5]) [destroy,issue] = false ∧
    test [mint,burn] (plan [5,5]) [issue,{ destroy with ordinal := 0 }] = false ∧
    test [⟨0,.burn 0 (4*unit)⟩] (plan [5]) [destroy] = false := by decide +kernel

def first := entry 0 1 (some (leaf 0 [pay 5]))
def blank := entry 1 2 none
def last := entry 2 3 (some (leaf 1 [pay 6]))

theorem positions :
    QuantitySource.complete [first,blank,last] = true ∧
    QuantitySource.complete [first,last] = false ∧
    QuantitySource.complete [first,blank,{ last with identity := [1] }] = false ∧
    QuantitySource.complete [first,blank,entry 2 3 (some (leaf 2 [pay 6]))] = false ∧
    QuantitySource.complete [first,entry 1 2 (some (leaf 1 []))] = false := by decide +kernel

def registered : Entry := { blank with identity := QuantityVectors.data "registration.entry" }
def creation (k : Nat) : Plan :=
  ⟨registered.route,none,[],some ⟨QuantityVectors.data "registration.header",by decide +kernel⟩,[k]⟩

def register (p : Plan) (e : Entry) :=
  QuantityTape.check QuantityVectors.network QuantityVectors.keys
    ⟨⟨[],[]⟩,QuantityVectors.table⟩ p e (fun _ _ => true)
    ⟨fun _ => .absent,fun _ => 0,fun _ _ => 0⟩ [⟨0,.registerOnce⟩]

theorem lifecycle :
    register (creation 258) registered = true ∧
    register (creation 0) registered = false ∧
    register (creation 258) { registered with identity := QuantityVectors.data "0.entry_hash" } = false ∧
    register { creation 258 with registrationHeader := none } registered = false ∧
    register { creation 258 with lifecycleOrdinals := [258,259] } registered = false ∧
    register (creation 258) { registered with statement := some (leaf 0 [pay 5]) } = false := by
  decide +kernel

end SoraSwap.QuantityChecks
