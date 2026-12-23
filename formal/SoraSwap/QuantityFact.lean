/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EventLink

/-! D7 execution effects retain the sequential legs even when the two
balance keys coincide. The fact decoder accepts only canonical quantities.
A registration has no quantity effect. Retirement is outside this profile. -/
namespace SoraSwap.QuantityFact
open StateRoot (Bytes)
open KeyedQuantity (quantity)
open KeyedAssets (Registry)
open Ledger (State Op)

structure Balance (α : Type) where
  id : Bytes
  prior : α
  result : α
  deriving DecidableEq

inductive Change (α : Type) where
  | transfer (source destination : Balance α)
  | mint (balance : Balance α) (supplyBefore supplyAfter : α)
  | burn (balance : Balance α) (supplyBefore supplyAfter : α)
  deriving DecidableEq

structure Grant where
  authority : Bytes
  context : Bytes
  deriving DecidableEq

structure Fact (α : Type) where
  ordinal : Nat
  grant : Grant
  definition : Bytes
  incarnation : Bytes
  amount : α
  change : Change α
  deriving DecidableEq

def leg (b : Balance Bytes) : Option (Balance Nat) := do
  return ⟨b.id,← quantity b.prior,← quantity b.result⟩

def change : Change Bytes → Option (Change Nat)
  | .transfer x y => do return .transfer (← leg x) (← leg y)
  | .mint x p q => do return .mint (← leg x) (← quantity p) (← quantity q)
  | .burn x p q => do return .burn (← leg x) (← quantity p) (← quantity q)

def read (x : Fact Bytes) : Option (Fact Nat) := do
  return ⟨x.ordinal,x.grant,x.definition,x.incarnation,← quantity x.amount,← change x.change⟩

variable {n : Nat}

def monetary (o : Op n) : Bool :=
  match o.action with
  | .registerOnce => false
  | _ => true

def expected (r : Registry n) (s t : State n) (o : Op n) (j : Nat)
    (grant : Grant) (token : Bytes) : Option (Fact Nat) :=
  let a := o.asset
  let key := r.wallet a
  let balance := fun i => Balance.mk (key i) (s.balance a i) (t.balance a i)
  let fact := fun q act => some (Fact.mk j grant (r.definition a) token q act)
  match o.action with
  | .registerOnce => none
  | .transfer x y q =>
    let middle := s.balance a x - q
    fact q (.transfer ⟨key x,s.balance a x,middle⟩
      ⟨key y,if x = y then middle else s.balance a y,t.balance a y⟩)
  | .mint y q => fact q (.mint (balance y) (s.supply a) (t.supply a))
  | .burn x q => fact q (.burn (balance x) (s.supply a) (t.supply a))

def Balanced (x : Fact Nat) :=
  match x.change with
  | .transfer l h => l.result + x.amount = l.prior ∧ h.result = h.prior + x.amount
  | .mint b p q => b.result = b.prior + x.amount ∧ q = p + x.amount
  | .burn b p q => b.result + x.amount = b.prior ∧ q + x.amount = p

variable {r : Registry n} {s t : State n} {o : Op n} {j : Nat} {g : Grant}
  {token : Bytes} {raw : Fact Bytes} {x : Fact Nat} {auth : Ledger.Admit n}

theorem original (ok : read raw = some x) :
    raw.ordinal = x.ordinal ∧ raw.grant = x.grant ∧ raw.definition = x.definition ∧
    raw.incarnation = x.incarnation ∧ quantity raw.amount = some x.amount ∧
    change raw.change = some x.change := by
  simp only [read,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
  obtain ⟨_,amount,_,fields,rfl⟩ := ok
  exact ⟨rfl,rfl,rfl,rfl,amount,fields⟩

theorem funded (ran : Ledger.step auth s o = some t)
    (hit : expected r s t o j g token = some x) :
    monetary o = true ∧ x.ordinal = j ∧ x.grant = g ∧ x.definition = r.definition o.asset ∧
    x.incarnation = token ∧ 0 < x.amount ∧ Balanced x := by
  obtain ⟨_,wallet,supply⟩ := Ledger.exact_step ran
  have enough : Ledger.allowed s o.asset o.action = true := by
    unfold Ledger.step at ran
    split at ran
    · exact (Bool.and_eq_true_iff.mp (by assumption)).2
    · contradiction
  rcases o with ⟨a,act⟩
  cases act with
  | registerOnce => contradiction
  | transfer i k q =>
    cases Option.some.inj hit
    have dest := wallet k
    by_cases same : i = k
    · subst i
      simp [Ledger.allowed,Ledger.debit,Ledger.credit,monetary,Balanced] at enough dest ⊢
      omega
    · simp [Ledger.allowed,Ledger.debit,Ledger.credit,monetary,Balanced,same,Ne.symm same]
        at enough dest ⊢
      omega
  | mint i q | burn i q =>
    cases Option.some.inj hit
    have cash := wallet i
    simp [Ledger.allowed,Ledger.debit,Ledger.credit,Ledger.issued,Ledger.destroyed,
      monetary,Balanced] at enough cash supply ⊢
    omega

end SoraSwap.QuantityFact
