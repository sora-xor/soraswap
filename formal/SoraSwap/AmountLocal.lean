/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AmountMarket
import SoraSwap.AmountPerps
import SoraSwap.AmountAccrual

/-! Additional product computations share an input snapshot and the
    same rule for binding it to the originating contract. -/
namespace SoraSwap.AmountLocal
open AssetBinding (Binding)
open AssetFrame (Frame)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open AmountFormula (Inputs inputs)

inductive Rule where
  | perps (r : AmountPerps.Rule)
  | market (r : AmountMarket.Rule)
  | accrual (r : AmountAccrual.Rule)
  deriving DecidableEq

def select (b : Binding) : Option (Frame × Rule) :=
  match AmountMarket.select b, AmountAccrual.select b, AmountPerps.select b with
  | some (f,r),none,none => some (f,.market r)
  | none,some (f,r),none => some (f,.accrual r)
  | none,none,some (f,r) => some (f,.perps r)
  | _,_,_ => none

def compute (s : Inputs) : Rule → Option Nat
  | .perps r => AmountPerps.compute s r
  | .market r => AmountMarket.compute s r
  | .accrual r => AmountAccrual.compute s r

variable {n : Nat} {ρ τ : Resolution n} {t : Ticket} {f : Frame} {r : Rule}
  {b : Binding} {a : Ledger.Asset} {i q : Nat}

def evaluate (ρ : Resolution n) (t : Ticket) (f : Frame) (r : Rule) (i : Nat)
    (a : Ledger.Asset) : Option Nat :=
  if f.owner = t.contract ∧ AssetFrame.context ρ t f = some ⟨t.address,none⟩ then do
    let x ← compute (inputs ρ t i a) r
    if 0 < x then some x else none
  else none

theorem selected (hit : select b = some (f,r)) :
    AssetFrame.locate b "amount" = some f ∧
    match r with
    | .perps m => AmountPerps.classify b.root f = some m
    | .market m => AmountMarket.classify f = some m
    | .accrual m => AmountAccrual.classify f = some m := by
  unfold select at hit
  split at hit <;> cases hit
  · exact AmountMarket.selected ‹_›
  · exact AmountAccrual.selected ‹_›
  · exact AmountPerps.selected ‹_›

theorem evaluated (ok : evaluate ρ t f r i a = some q) :
    f.owner = t.contract ∧
    AssetFrame.Route ρ.storage ⟨t.address,none⟩ t.contract f.before ⟨t.address,none⟩ ∧
    compute (inputs ρ t i a) r = some q ∧ 0 < q := by
  unfold evaluate at ok
  split at ok
  · rename_i ctx
    obtain ⟨x,read,out⟩ := Option.bind_eq_some_iff.mp ok
    split at out <;> cases out
    exact ⟨ctx.1,AssetFrame.follow_iff.mp ctx.2,read,‹_›⟩
  · contradiction

theorem evaluate_congr (scale : ρ.storage.scale a = τ.storage.scale a)
    (cells : ∀ state key, ρ.storage.amountAt t t.address state key i =
      τ.storage.amountAt t t.address state key i)
    (observations : ∀ label, ρ.storage.observed t t.address label i =
      τ.storage.observed t t.address label i) :
    evaluate ρ t f r i a = evaluate τ t f r i a := by
  have same : inputs ρ t i a = inputs τ t i a := by simp only [inputs,cells,observations,scale]
  simp only [evaluate,AmountRead.context_iff (ρ := ρ) (τ := τ),same]

end SoraSwap.AmountLocal
