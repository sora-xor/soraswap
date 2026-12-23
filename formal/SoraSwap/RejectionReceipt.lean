/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.RejectionPrice
import SoraSwap.RejectionBudget

/-! Direct Network Nexus receipts. The constructor fixes the actual
source, payer, route and measured schedule. Independent input validation
checks the receipt's arithmetic. It does not choose the active rates or
prove the route. Canonical frame sizes are observations. -/
namespace SoraSwap.RejectionReceipt

open SigningFiles (Bytes)
open RejectionSource (Source)
open RejectionMeter (Work)
open RejectionPrice (meter plan)
open FeeLimits (Bill allowed covers)
open FeeSchedule (Rates max64 policy terms amount)
open FeeDecimal (wide units)

structure Receipt where
  version : Nat
  entry : Bytes
  space : Nat
  lane : Nat
  height : Nat
  payer : ManifestFees.Debit
  revision : Option Nat
  lease : Option Bytes
  burn : Bool
  asset : Bytes
  value : Nat
  bytes : Nat
  instructions : Nat
  gas : Nat
  rates : Rates

def make (x : Source) (w : Work) (q : Nat) (b : Bill) : Receipt :=
  ⟨2,x.entry,x.owner.space,x.owner.lane,x.height,.account x.authority,none,none,true,
    b.nexusAsset,b.nexusAmount,x.bytes,w.count,q,x.rates⟩

def emitted (x : Source) (w : Work) (q : Nat) (b : Bill) :=
  if b.nexusAmount = 0 then none else some (make x w q b)

def metering (r : Receipt) : FeeSchedule.Meter := ⟨r.bytes,r.instructions,r.gas,0⟩

def arithmetic (r : Receipt) :=
  wide (units r.rates.base) (terms r.rates (metering r)) == some r.value

def fixed (r : Receipt) := r.rates.base.scale = 0 ∧ r.value = units r.rates.base ∧
  r.rates.perByte.m = 0 ∧ r.rates.perInstruction.m = 0 ∧ r.rates.perGas.m = 0

def validate (x : Source) (size : Nat) (r : Receipt) :=
  r.version == 2 && r.entry == x.entry && r.height == x.height && x.height != 0 &&
  r.value != 0 && r.lease.isNone && r.burn && decide (size ≤ RejectionBudget.portable) &&
  x.intent.sponsor.isNone && r.payer == .account x.authority && r.revision.isNone &&
  covers x.intent.limits ⟨.nexus,r.asset,r.value⟩ && r.bytes == x.bytes && arithmetic r

def Valid (x : Source) (size : Nat) (r : Receipt) :=
  r.version = 2 ∧ r.entry = x.entry ∧ r.height = x.height ∧ 0 < x.height ∧
  0 < r.value ∧ r.lease = none ∧ r.burn = true ∧ size ≤ RejectionBudget.portable ∧
  x.intent.sponsor = none ∧ r.payer = .account x.authority ∧ r.revision = none ∧
  covers x.intent.limits ⟨.nexus,r.asset,r.value⟩ = true ∧ r.bytes = x.bytes ∧
  FeeDecimal.Supported (units r.rates.base) (terms r.rates (metering r)) ∧
  r.value = amount r.rates (metering r)

variable {x : Source} {w : Work} {q : Nat} {b : Bill} {r : Receipt} {size : Nat}

theorem exact : validate x size r = true ↔ Valid x size r := by
  simp [validate,Valid,arithmetic,FeeDecimal.wide_iff,FeeSchedule.formula,
    Nat.pos_iff_ne_zero,and_assoc]

set_option exponentiation.threshold 512 in
theorem flat (rates : policy r.rates) (ok : fixed r) : arithmetic r = true := by
  obtain ⟨_,eq,a,i,g⟩ := ok
  have zero : FeeDecimal.Fits 0 :=
    FeeDecimal.fits_units (x := ⟨0,0⟩) (⟨by decide,Nat.pow_pos (by decide),.inl rfl⟩)
  have base := FeeDecimal.fits_units rates.1
  simp [arithmetic,FeeDecimal.wide_iff,terms,FeeDecimal.Supported,FeeDecimal.dot,
    eq,FeeDecimal.units,a,i,g,zero] at base ⊢
  exact base

theorem present : emitted x w q b = some r ↔
    0 < b.nexusAmount ∧ make x w q b = r := by
  simp [emitted,Nat.pos_iff_ne_zero]

theorem fields (paid : emitted x w q b = some r) :
    r.space = x.owner.space ∧ r.lane = x.owner.lane ∧ r.rates = x.rates ∧
    r.gas = q ∧ r.instructions = w.count ∧ r.value = b.nexusAmount ∧ r.asset = b.nexusAsset := by
  rw [← (present.mp paid).2]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem accepted (real : plan x w q = .priced b) (rates : policy x.rates)
    (covered : allowed x.intent.limits b = true) (authority : x.intent.sponsor = none)
    (height : 0 < x.height) (bound : size ≤ RejectionBudget.portable)
    (paid : emitted x w q b = some r) : validate x size r = true := by
  obtain ⟨positive,rfl⟩ := present.mp paid
  have cost := (FeeSchedule.exact rates).mp (RejectionPrice.priced.mp real).1
  have limits : covers x.intent.limits ⟨.nexus,b.nexusAsset,b.nexusAmount⟩ = true := by
    rw [allowed,FeeLimits.charges,List.all_append,Bool.and_eq_true] at covered
    have yes := covered.2
    simpa [FeeLimits.row,Nat.ne_of_gt positive] using yes
  exact exact.mpr ⟨rfl,rfl,rfl,height,positive,rfl,rfl,bound,authority,rfl,rfl,limits,rfl,cost.2.2⟩

theorem route (space lane : Nat) :
    validate x size {r with space, lane} = validate x size r := by
  rfl

end SoraSwap.RejectionReceipt
