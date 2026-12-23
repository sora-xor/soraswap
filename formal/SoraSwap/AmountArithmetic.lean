/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AmountFormula

/-! Arithmetic obligations for each formula. Conservation is stated with
    addition so truncated natural subtraction cannot justify a payout. -/
namespace SoraSwap.AmountArithmetic
open AssetValues (Value)
open AmountFormula
variable {s : Inputs} {q x b scale extra tick : Nat} {v : Option Value}
  {k : Value} {field : String} {fee : Bool}

theorem qty_iff : qty v = some q ↔ v = some (.quantity q) := by
  cases v with
  | none => simp [qty]
  | some val => cases val <;> simp [qty]

theorem whole_iff : whole v = some q ↔ v = some (.integer q) := by
  cases v with
  | none => simp [whole]
  | some val =>
    cases val <;> simp [whole]
    omega

theorem number_iff :
    number s k field = some q ↔ s.cell field k = some (some (.integer q)) ∨
      s.cell field k = some none ∧ q = 0 := by
  cases seen : s.cell field k with
  | none => simp [number,seen]
  | some entry => cases entry <;> simp [number,seen,whole_iff] <;> omega

theorem stock_iff :
    stock s k field = some q ↔ s.cell field k = some (some (.quantity q)) ∨
      s.cell field k = some none ∧ q = 0 := by
  cases seen : s.cell field k with
  | none => simp [stock,seen]
  | some entry => cases entry <;> simp [stock,seen,qty_iff,eq_comm (a := q)]

def Floor (x b tick q : Nat) : Prop :=
  q * 10000 ≤ x * b ∧ x * b < (q + tick) * 10000 ∧ tick ∣ q

theorem floor (x b tick : Nat) (positive : 0 < tick) :
    Floor x b tick (charge x b tick) :=
  Pricing.floor_spec _ _ _ (by decide) positive

theorem solver_spec (ok : solver x b scale fee = some q) :
    let t := 10 ^ (28 - scale)
    scale ≤ 28 ∧ b ≤ 10000 ∧ t ∣ x ∧ t ∣ q ∧
      ∃ cost net, Floor x b t cost ∧ cost ≤ x ∧ net + cost = x ∧ t ∣ net ∧
        q = (if fee then cost else net) := by
  let t := 10 ^ (28 - scale)
  have ht : 0 < t := Nat.pow_pos (by decide)
  unfold solver at ok
  dsimp only at ok ⊢
  split at ok
  · rename_i valid
    obtain ⟨limit,range,aligned⟩ := valid
    obtain ⟨le,sum,multiple,residual⟩ := Pricing.split_bps x b t range ht aligned
    cases ok
    exact ⟨limit,range,aligned,by split; exact multiple; exact residual,
      _,_,floor x b t ht,le,sum,residual,rfl⟩
  · contradiction

theorem conserved {net cost : Nat}
    (left : solver x b scale false = some net)
    (right : solver x b scale true = some cost) : net + cost = x := by
  obtain ⟨_,range,aligned,_⟩ := solver_spec left
  have sum := (Pricing.split_bps x b _ range (Nat.pow_pos (by decide)) aligned).2.1
  simp [solver] at left right
  rw [← left.2,← right.2]
  exact sum

theorem premium_spec (ok : premium x b extra scale = some q) :
    let t := 10 ^ (28 - scale)
    scale ≤ 28 ∧ b ≤ 10000 ∧ extra ≤ 10000 ∧ t ∣ q ∧
      ∃ base bump, Floor x b t base ∧ Floor base extra t bump ∧
        q = base + bump ∧ bump ≤ base ∧ base ≤ x ∧ q ≤ 2 * x := by
  let t := 10 ^ (28 - scale)
  have ht : 0 < t := Nat.pow_pos (by decide)
  unfold premium at ok
  dsimp only at ok ⊢
  split at ok
  · rename_i valid
    obtain ⟨limit,range,bounded⟩ := valid
    cases ok
    have one := floor x b t ht
    have two := floor (charge x b t) extra t ht
    have h₁ : charge x b t ≤ x := Pricing.proportional_bound x range (by decide) ht
    have h₂ : charge (charge x b t) extra t ≤ charge x b t :=
      Pricing.proportional_bound _ bounded (by decide) ht
    refine ⟨limit,range,bounded,Nat.dvd_add one.2.2 two.2.2,_,_,one,two,rfl,h₂,h₁,?_⟩
    exact Nat.le_trans (Nat.add_le_add h₁ (Nat.le_trans h₂ h₁)) (by omega)
  · contradiction

theorem listing (ok : compute s .listing = some q) :
    s.scalar "ListingFeeAmount" = some (.quantity q) :=
  qty_iff.mp ok

theorem deposit (ok : compute s (.deposit field) = some q) :
    ∃ units : Nat, s.arg field = some (.integer units) ∧ q = units * 10^28 := by
  obtain ⟨units,h,eq⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨units,whole_iff.mp h,(Option.some.inj eq).symm⟩

theorem settle (ok : compute s .settle = some q) :
    ∃ units cash : Nat, s.arg "amount" = some (.integer units) ∧
      s.scalar "PerpsCollateralPoolBalance" = some (.integer cash) ∧
      units ≤ cash ∧ q = units * 10^28 ∧ q = min units cash * 10^28 := by
  simp only [compute,Option.bind_eq_bind,Option.bind_eq_some_iff,whole_iff] at ok
  obtain ⟨units,h,cash,observed,eq⟩ := ok
  split at eq <;> cases eq
  exact ⟨units,cash,h,observed,‹_›,rfl,by rw [Nat.min_eq_left ‹_›]⟩

theorem surplus (ok : compute s .surplus = some q) :
    ∃ initial claims seeds,
      s.arg "initial_supply" = some (.quantity initial) ∧
      s.arg "claim_inventory" = some (.quantity claims) ∧
      s.arg "seed_inventory" = some (.quantity seeds) ∧ initial = claims + seeds + q := by
  simp only [compute,Option.bind_eq_bind,Option.bind_eq_some_iff,qty_iff] at ok
  obtain ⟨initial,h,claims,c,seeds,d,eq⟩ := ok
  split at eq <;> cases eq
  exact ⟨_,_,_,h,c,d,by omega⟩

def Reserved (s : Inputs) (k : Value) (r : Nat) :=
  ∃ seeded, number s k "Seeded" = some seeded ∧
    (seeded = 1 → ∃ sold claimed, stock s k "Sold" = some sold ∧
      stock s k "ClaimedSupply" = some claimed ∧ sold = claimed + r) ∧
    (seeded ≠ 1 → r = 0)

theorem inventory_spec (ok : inventory s k = some q) :
    ∃ claims seeds r, stock s k "ClaimInventory" = some claims ∧
      stock s k "SeedInventory" = some seeds ∧ Reserved s k r ∧
      r ≤ claims ∧ q + r = claims + seeds := by
  unfold inventory at ok
  obtain ⟨r,used,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨flag,h,res⟩ := Option.bind_eq_some_iff.mp used
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at rest
  obtain ⟨claims,c,seeds,d,eq⟩ := rest
  split at eq <;> cases eq
  refine ⟨_,_,_,c,d,⟨_,h,?_⟩,‹_›,by omega⟩
  split at res
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at res
    obtain ⟨sold,m,claimed,n,eq⟩ := res
    split at eq <;> cases eq
    exact ⟨fun _ => ⟨_,_,m,n,by omega⟩,by simp_all⟩
  · cases res
    exact ⟨by simp_all,fun _ => rfl⟩

theorem inventory_source (ok : compute s .inventory = some q) :
    ∃ sale, s.arg "sale" = some (.name sale) ∧ inventory s (.name sale) = some q := by
  rw [compute] at ok
  split at ok <;> first | contradiction | exact ⟨_,‹_›,ok⟩

theorem solver_source (ok : compute s (.solver fee) = some q) :
    ∃ id amount rate, s.arg "intent_id" = some (.name id) ∧
      stock s (.name id) "IntentAmountIn" = some amount ∧
      number s (.name id) "IntentSolverFeeBps" = some rate ∧
      solver amount rate s.scale fee = some q := by
  rw [compute] at ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨amount,read,rate,seen,eq⟩ := ok
    exact ⟨_,_,_,‹_›,read,seen,eq⟩
  · contradiction

theorem premium_source (ok : compute s .premium = some q) :
    ∃ id amount rate flag bump, s.arg "series_id" = some (.integer id) ∧
      s.arg "notional" = some (.quantity amount) ∧
      number s (.integer id) "OptFactorySeriesPremiumBps" = some rate ∧
      number s (.integer id) "OptFactorySeriesBumpActive" = some flag ∧
      (if flag = 1 then number s (.integer id) "OptFactorySeriesBumpPercentBps"
       else some 0) = some bump ∧ premium amount rate bump s.scale = some q := by
  rw [compute] at ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,qty_iff] at ok
    obtain ⟨amount,m,rate,r,flag,h,eq⟩ := ok
    split at eq
    · obtain ⟨b,cell,paid⟩ := Option.bind_eq_some_iff.mp eq
      exact ⟨_,_,_,_,_,‹_›,m,r,h,by rw [ite_eq_left ‹_›]; exact cell,paid⟩
    · exact ⟨_,_,_,_,0,‹_›,m,r,h,by rw [ite_eq_right ‹_›],eq⟩
  · contradiction

end SoraSwap.AmountArithmetic
