/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBinImage
import SoraSwap.BinCache

/-!
The view returns only the paid amount. Recover the offered gross using
the cap and inverse price, with equality treated as a cap hit. A plan
can skip a zero-output offer even when its offered gross is positive.
Bin keys in SwapExecution are directed. Supply the physical ID to the
router and use the same snapshot throughout the calculation.
-/
namespace SoraSwap.CodeBinOffer
open CodeBinEval (Host Arguments query)
open CodeBinBundle (Checked)
open CodeImage (File)
open SwapArithmetic (Config Snapshot)
open SwapArithmetic.Projection (offer inputTick output grossNeeded fill)
open SwapExecution (Pool)
open RouteBinQuote (request payable limit)

def Scales (e : Host) (c : Config) :=
  e.definition (e.field 14) = some c.baseScale ∧ e.definition (e.field 15) = some c.quoteScale

def args (c : Config) (b : Snapshot) (id step : Int) (amount : Nat) : Arguments :=
  ⟨b.base,b.quoteReserve,amount,c.fee,id,step,if c.baseInput then 1 else 0,
    c.minBase,c.minQuote,c.liquidityCap⟩

def gross (c : Config) (b : Snapshot) (amount paid : Nat) :=
  if paid = payable c b then
    if paid = 0 then 0 else grossNeeded c b paid
  else limit c b amount

def physical (p : Pool) (k : Int) := BinCache.orient p.cfg.baseInput k

def Prices (p : Pool) (step : Int) :=
  ∀ k ∈ p.ids, BinPrice.price (physical p k) step = some (p.read k).price

def read (f : File) (e : Host) (p : Pool) (step k : Int) (amount : Nat) : Option (Nat × Nat) := do
  let paid ← CodeBinImage.run f e (args p.cfg (p.read k) (physical p k) step amount)
  return (gross p.cfg (p.read k) amount paid,paid)

variable {e : Host} {c : Config} {p : Pool} {f : File} {step id k : Int}
  {b : Snapshot} {amount : Nat}

theorem inputs (ok : Scales e c) (b : Snapshot) (id step : Int) (amount : Nat) :
    query e (args c b id step amount) = request c b id step amount := by
  simp only [query,args,ok.1,ok.2,request]

theorem cost (aligned : inputTick c ∣ amount) (b : Snapshot) :
    gross c b amount (offer c b amount).2 = (offer c b amount).1 := by
  by_cases dry : payable c b = 0
  · have empty : offer c b amount = (0,0) := by
      change fill c b (limit c b amount) (payable c b) = _
      simp [fill,dry]
    simp [empty,gross,dry]
  by_cases hit : payable c b ≤ output c b (limit c b amount)
  · rw [(RouteBinQuote.capped aligned (Nat.pos_of_ne_zero dry) hit).1]
    simp [gross,dry]
  · have less := Nat.lt_of_not_le hit
    rw [RouteBinQuote.below_cap less]
    simp [gross,Nat.ne_of_lt less]

theorem available (image : Checked f) (sc : Scales e c)
    (price : BinPrice.price id step = some b.price) (amount : Nat) :
    CodeBinImage.run f e (args c b id step amount) =
      if 0 < amount ∧ inputTick c ∣ amount then some (offer c b amount).2 else none := by
  rw [CodeBinImage.refines image,inputs sc,RouteBinQuote.projection price]

theorem recover (image : Checked f) (sc : Scales e p.cfg) (prices : Prices p step)
    (live : k ∈ p.ids) (pos : 0 < amount) (aligned : inputTick p.cfg ∣ amount) :
    read f e p step k amount = some (offer p.cfg (p.read k) amount) := by
  rw [read,available image sc (prices _ live),ite_eq_left ⟨pos,aligned⟩]
  simp only [Option.bind_eq_bind,Option.bind_some,cost aligned]
  rfl

theorem remaining (c : Config) (b : Snapshot) (amount : Nat) (aligned : inputTick c ∣ amount) :
    inputTick c ∣ amount - (offer c b amount).1 := by
  apply Nat.dvd_sub aligned
  obtain ⟨g,eq⟩ := aligned
  rw [eq,Nat.mul_comm (inputTick c),SwapArithmetic.offer_refines]
  exact Nat.dvd_mul_left _ _

end SoraSwap.CodeBinOffer
