/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Privacy

/-!
Browser calls with gas estimation. Work on decoded, well-typed fields.
A simulation failure other than a recognized out-of-gas reply has no step.
The list contains exactly the replies consumed, in request order.
-/
namespace SoraSwap.CallBudget
open Privacy Privacy.Source

def minimum : Nat := 1500000
def cap : Nat := 50000000
def window : Nat := 900000
def candidate (used : Nat) := min cap (max minimum (((used * 6) + 4) / 5))
def grow (limit : Nat) := min cap (((limit * 5) + 3) / 4)

structure Target where
  address : String
  entrypoint : String
  deriving DecidableEq

structure Code where
  codeHash : String
  abiHash : String
  deriving DecidableEq

structure Reply where
  target : Target
  code : Code
  limit : Nat
  /-- Only the recognized out-of-gas reply is represented by none. -/
  used : Option Nat
  deriving DecidableEq

def quote (target : Target) (code : Code) : Nat → List Reply → Option Nat
  | _, [] => none
  | limit, r :: rs =>
    if r.target = target ∧ r.limit = limit ∧ r.code = code then
      match r.used with
      | none => if limit = cap then none else quote target code (grow limit) rs
      | some used => if 0 < used ∧ used ≤ limit ∧ rs = [] then some limit else none
    else none

def estimate (target : Target) : List Reply → Option (Code × Nat)
  | [] => none
  | r :: tail =>
    match r.used with
    | none => none
    | some used =>
      if r.target = target ∧ r.limit = cap ∧ 0 < used ∧ used ≤ cap then
        if candidate used = cap then
          if tail = [] then some (r.code, cap) else none
        else
          (quote target r.code (candidate used) tail).map (r.code, ·)
      else none

theorem budget (used : Nat) (valid : used ≤ cap) :
    minimum ≤ candidate used ∧ used ≤ candidate used ∧ candidate used ≤ cap := by
  unfold candidate minimum cap at *
  omega

theorem grow_bounds (limit : Nat) (low : minimum ≤ limit) (high : limit < cap) :
    limit < grow limit ∧ grow limit ≤ cap := by
  unfold grow minimum cap at *
  omega

def floorAfter : Nat → Nat
  | 0 => minimum
  | n + 1 => grow (floorAfter n)

theorem floor_cap : floorAfter 16 = cap := by decide

/-- Every retry at depth n has a limit of at least floorAfter n. -/
theorem next_floor {n limit : Nat} (le : floorAfter n ≤ limit) :
    floorAfter (n+1) ≤ grow limit := by
  rw [floorAfter]
  unfold grow
  omega

def Matches (target : Target) (code : Code) (r : Reply) :=
  r.target = target ∧ r.code = code ∧ minimum ≤ r.limit ∧ r.limit ≤ cap

def Completed (target : Target) (code : Code) (gas : Nat) (rs : List Reply) :=
  ∃ earlier used, rs = earlier ++ [⟨target, code, gas, some used⟩] ∧ 0 < used ∧ used ≤ gas

variable {target : Target} {code : Code} {gas limit n : Nat} {rs : List Reply}

theorem retries (ok : quote target code limit rs = some gas)
    (low : minimum ≤ limit) (high : limit ≤ cap) (floor : floorAfter n ≤ limit) (depth : n ≤ 16) :
    limit ≤ gas ∧ gas ≤ cap ∧ n + rs.length ≤ 17 ∧
      (∀ r ∈ rs, Matches target code r) ∧ Completed target code gas rs := by
  induction rs generalizing limit n with
  | nil => simp [quote] at ok
  | cons r tail ih =>
    rw [quote] at ok
    split at ok
    · rename_i valid
      obtain ⟨address, eq, same⟩ := valid
      have m : Matches target code r := ⟨address, same, eq.symm ▸ low, eq.symm ▸ high⟩
      cases h : r.used with
      | none =>
        simp only [h] at ok
        split at ok
        · contradiction
        · rename_i smaller
          have depth' : n < 16 := by
            apply Classical.byContradiction
            intro h
            have : n = 16 := by omega
            rw [this, floor_cap] at floor
            omega
          obtain ⟨strict, bounded⟩ := grow_bounds limit low (by omega)
          obtain ⟨lower, upper, count, all, pre, used, last, usage⟩ :=
            ih ok (by omega) bounded (next_floor floor) (by omega)
          refine ⟨by omega, upper, by simp; omega, ?_, r :: pre, used, ?_, usage⟩
          · simp only [List.forall_mem_cons]
            exact ⟨m, all⟩
          · simp [last]
      | some used =>
        simp only [h] at ok
        split at ok
        · rename_i success
          obtain ⟨positive, bound, rfl⟩ := success
          cases ok
          refine ⟨Nat.le_refl _, high, by simp; omega, by simpa using m, [], used, ?_, positive, bound⟩
          cases r
          simp_all
        · contradiction
    · contradiction

/-- The initial full-cap simulation is followed by at most 17 more.
    A successful sequence ends in a successful simulation at the exact limit. -/
theorem simulated (ok : estimate target rs = some (code, gas)) :
    minimum ≤ gas ∧ gas ≤ cap ∧ rs.length ≤ 18 ∧
      (∀ r ∈ rs, Matches target code r) ∧ Completed target code gas rs := by
  cases rs with
  | nil => simp [estimate] at ok
  | cons r tail =>
    cases h : r.used with
    | none => simp [estimate, h] at ok
    | some used =>
      simp only [estimate, h] at ok
      split at ok
      · rename_i validated
        obtain ⟨same, full, positive, bounded⟩ := validated
        have minCap : minimum ≤ cap := by decide
        have m : Matches target r.code r := ⟨same, rfl, by omega, by omega⟩
        split at ok
        · split at ok
          · rename_i empty
            cases ok
            subst tail
            refine ⟨minCap, Nat.le_refl _, by simp, by simpa using m, [], used, ?_, positive, bounded⟩
            cases r
            simp_all
          · contradiction
        · obtain ⟨amount, next, eq⟩ := Option.map_eq_some_iff.mp ok
          cases eq
          obtain ⟨lower, _, upper⟩ := budget used bounded
          obtain ⟨le, hi, count, all, pre, last, final, usage⟩ :=
            retries (n := 0) next lower upper lower (by decide)
          refine ⟨by omega, hi, by simp; omega, ?_, r :: pre, last, ?_, usage⟩
          · simp only [List.forall_mem_cons]
            exact ⟨m, all⟩
          · simp [final]
      · contradiction

/-! The fee validator runs on canonical quantity strings. The decimal point
    is removed before the integer bound is checked. No rescaling is implicit. -/
inductive Kind where
  | nexus | pipelineGas
  deriving DecidableEq

structure Charge where
  kind : Kind
  asset : String
  scale : Nat
  digits : Nat
  mantissa : Nat
  deriving DecidableEq

def order : Kind → Nat
  | .nexus => 0
  | .pipelineGas => 1

def validCharge (c : Charge) : Bool :=
  decide (c.asset ≠ "" ∧ c.scale ≤ 28 ∧ c.digits ≤ 154 ∧ 0 < c.mantissa ∧ c.mantissa ≤ 2^511 - 1)

def checkCharges (previous : Int) : List Charge → Bool
  | [] => true
  | c :: cs => decide (previous < (order c.kind : Int)) && validCharge c &&
      checkCharges (order c.kind) cs

structure Fee where
  payer : String
  gas : Nat
  charges : List Charge
  deriving DecidableEq

def feeOK (limit : Nat) (fee : Fee) : Bool :=
  decide (fee.payer = "authority" ∧ fee.gas = limit ∧ fee.charges.length ≤ 2) &&
    checkCharges (-1) fee.charges

def SafeQuote (limit : Nat) (fee : Fee) :=
  fee.payer = "authority" ∧ fee.gas = limit ∧ fee.charges.length ≤ 2 ∧
  (fee.charges.map Charge.kind).Nodup ∧
  (∀ a b, fee.charges = [a, b] → a.kind = .nexus ∧ b.kind = .pipelineGas) ∧
  ∀ c ∈ fee.charges, c.asset ≠ "" ∧ c.scale ≤ 28 ∧ c.digits ≤ 154 ∧
    0 < c.mantissa ∧ c.mantissa < 2^511

set_option exponentiation.threshold 512 in
private theorem valid_amount (c : Charge) (ok : validCharge c) :
    c.asset ≠ "" ∧ c.scale ≤ 28 ∧ c.digits ≤ 154 ∧ 0 < c.mantissa ∧ c.mantissa < 2^511 := by
  simp [validCharge] at ok
  exact ⟨ok.1, ok.2.1, ok.2.2.1, ok.2.2.2.1, by omega⟩

set_option exponentiation.threshold 512 in
theorem fees {fee : Fee} (ok : feeOK gas fee) : SafeQuote gas fee := by
  simp only [feeOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨payer, bound, length⟩, checked⟩ := ok
  refine ⟨payer, bound, length, ?_⟩
  generalize fee.charges = cs at *
  match cs with
  | [] => simp
  | [c] =>
    simp only [checkCharges, Bool.and_eq_true] at checked
    simpa using valid_amount c checked.1.2
  | [a, b] =>
    simp only [checkCharges, Bool.and_eq_true, decide_eq_true_eq] at checked
    have sorted := checked.2.1.1
    have first : a.kind = .nexus ∧ b.kind = .pipelineGas := by
      cases ha : a.kind <;> cases hb : b.kind <;> simp [order, ha, hb] at sorted ⊢
    have left := valid_amount a checked.1.2
    have right := valid_amount b checked.2.1.2
    simp [first, left, right]
  | _ :: _ :: _ :: _ => simp at length

/-- The non-null alias case is rejected during decoding. Only quoted fees
    and the returned data space and digests are supplied by the upstream. -/
structure Stable where
  target : Target
  code : Code
  dataspace : String
  created : Nat
  ttl : Nat
  gas : Nat
  fee : Fee
  payloadDigest : String
  deriving DecidableEq

def checkedDraft (d : Draft) (target : Target) (rs : List Reply) (created : Nat) (s : Stable) :
    Draft :=
  { d with
    wellFormed := d.wellFormed && decide (s.target = target ∧ s.created = created ∧
      0 < created ∧ s.ttl = window) && feeOK s.gas s.fee
    simulationMatches := decide (estimate target rs = some (s.code, s.gas))
    expires := created + window }

def Bound (target : Target) (rs : List Reply) (created : Nat) (s : Stable) :=
  s.target = target ∧ s.created = created ∧ 0 < created ∧ s.ttl = window ∧
  minimum ≤ s.gas ∧ s.gas ≤ cap ∧ rs.length ≤ 18 ∧
  (∀ r ∈ rs, Matches target s.code r) ∧ Completed target s.code s.gas rs ∧
  SafeQuote s.gas s.fee

variable {d : Draft} {created : Nat} {s : Stable} {digest : List UInt8 → List UInt8}

theorem signing (keyUse : reaches
    (passed digest (checkedDraft d target rs created s)) .sign stages) :
    Bound target rs created s ∧ d.beforeVerify < s.created + s.ttl ∧
    d.beforeSign < s.created + s.ttl ∧ d.localIntentVerified ∧
    d.outbound = d.scope.account ∧ d.signingMessage = digest d.payload := by
  obtain ⟨ready, _, message, matchesCode, verifyTime, intent, signTime, _, _, _, bound⟩ :=
    (reaches_signing _ _).mp keyUse
  simp only [checkedDraft, Bool.and_eq_true, decide_eq_true_eq] at ready matchesCode
  obtain ⟨⟨_, same, eq, pos, ttl⟩, fee⟩ := ready
  obtain ⟨floor, ceiling, count, all, final⟩ := simulated matchesCode
  exact ⟨⟨same, eq, pos, ttl, floor, ceiling, count, all, final, fees fee⟩,
    eq.symm ▸ (ttl.symm ▸ verifyTime), eq.symm ▸ (ttl.symm ▸ signTime), intent, bound, message⟩

theorem accepted {response : Stable} {tx entry receiptTx receiptEntry expected : String}
    (sent : reaches (passed digest (checkedDraft d target rs created s)) .send stages)
    (stable : decide (response = s) = true)
    (receipt : denyReceipt tx entry receiptTx receiptEntry = false)
    (localHash : denyAdmission tx entry expected = false) :
    Bound target rs created response ∧ response = s ∧
    d.beforeSend < response.created + response.ttl ∧
    tx = expected ∧ entry = expected ∧ receiptTx = expected ∧ receiptEntry = expected := by
  obtain ⟨sign, _, _, _, live⟩ := (reaches_submission _ _).mp sent
  have ok := (signing sign).1
  obtain rfl := of_decide_eq_true stable
  refine ⟨ok, rfl, ?_, (admission_hash_binding ..).mp ⟨receipt, localHash⟩⟩
  rw [ok.2.1, ok.2.2.2.1]
  exact live

end SoraSwap.CallBudget
