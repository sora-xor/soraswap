/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PurposeBinding

/-! Relate the original bytes used by ordinary-purpose hashes to the
independently recovered asset movement. Preserve the resolved identifiers
and the exact original Quantity bytes through projection. -/
namespace SoraSwap.PurposeEffect
open StateRoot (Bytes)
open PurposeFrames (Leg Instruction)
open QuantityFact (Fact Balance expected)
open EventRecovery (Move move)
open KeyedQuantity (quantity)
open Ledger (State Op)

inductive Part where
  | transfer (leg : Leg)
  | supply (mint : Bool) (wallet amount : Bytes)
  deriving DecidableEq

def Part.amount : Part → Bytes
  | .transfer l => l.amount
  | .supply _ _ q => q

def parts (x : Instruction) : List Part :=
  match x.operation with
  | .transfer _ legs => legs.map Part.transfer
  | .supply mint wallet amount => [.supply mint wallet amount]

def extract (raw : Fact Bytes) : Part :=
  match raw.change with
  | .transfer a b => .transfer ⟨a.id,b.id,raw.amount⟩
  | .mint b _ _ => .supply true b.id raw.amount
  | .burn b _ _ => .supply false b.id raw.amount

def decode (definition : Bytes) (p : Part) : Option Move := do
  let q ← quantity p.amount
  match p with
  | .transfer l => return .transfer l.source l.destination q
  | .supply true w _ => return .mint definition w q
  | .supply false w _ => return .burn definition w q

def movement (f : Fact Nat) :=
  match f.change with
  | .transfer a b => Move.transfer a.id b.id f.amount
  | .mint b _ _ => .mint f.definition b.id f.amount
  | .burn b _ _ => .burn f.definition b.id f.amount

variable {n : Nat} {r : KeyedAssets.Registry n} {b : QuantityLifecycle.Tables}
  {p : QuantitySource.Plan} {e : QuantitySource.Entry} {s t : State n}
  {o : Op n} {j : Nat} {raw : Fact Bytes} {f : Fact Nat}

theorem amount (raw : Fact Bytes) : (extract raw).amount = raw.amount := by
  cases raw with
  | mk _ _ _ _ _ change => cases change <;> rfl

theorem wallet {x : Balance Bytes} {y : Balance Nat} (ok : QuantityFact.leg x = some y) :
    x.id = y.id := by
  simp only [QuantityFact.leg,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,rfl⟩ := ok
  rfl

theorem decoded (ok : QuantityFact.read raw = some f) :
    decode raw.definition (extract raw) = some (movement f) := by
  obtain ⟨_,_,key,_,q,kind⟩ := QuantityFact.original ok
  rcases f with ⟨idx,g,definition,incarnation,value,act⟩
  rw [decode,amount,q]
  cases h : raw.change with
  | transfer x y =>
    rw [h] at kind
    obtain ⟨a,one,more⟩ := Option.bind_eq_some_iff.mp kind
    obtain ⟨b,two,eq⟩ := Option.bind_eq_some_iff.mp more
    cases Option.some.inj eq
    simp [extract,h,movement,wallet one,wallet two]
  | mint x a z | burn x a z =>
    rw [h] at kind
    obtain ⟨w,balance,more⟩ := Option.bind_eq_some_iff.mp kind
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj eq
    simp [extract,h,movement,wallet balance,key]

theorem expectedMove {g : QuantityFact.Grant} {token : Bytes}
    (ok : expected r s t o j g token = some f) : movement f = move r o := by
  rcases o with ⟨asset,act⟩
  cases act <;> try contradiction
  all_goals cases Option.some.inj ok; rfl

theorem exact (ok : QuantityTape.Paid r b p e s t o j raw f) :
    decode raw.definition (extract raw) = some (move r o) ∧
    quantity (extract raw).amount = some f.amount ∧ 0 < f.amount ∧
    ∀ q, quantity q = some f.amount → q = (extract raw).amount := by
  have canonical := (QuantityFact.original ok.original).2.2.2.2.1
  rw [decoded ok.original,expectedMove ok.exact,amount]
  exact ⟨rfl,canonical,ok.amount,fun _ hit => KeyedQuantity.unique hit canonical⟩

end SoraSwap.PurposeEffect
