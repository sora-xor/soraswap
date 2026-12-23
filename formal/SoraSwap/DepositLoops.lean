/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BinCache

/-!
The two read-only loops used to open a DLMM bin. Enumerate every break
and the normal exit. Merge values with conditional selection and keep each
check under the exact path on which the instruction executes. All statements
here concern pure loops with total reads. See DEPOSIT.md for the boundary
between these calculations and the verifier implementation.
-/

namespace SoraSwap.DepositLoops

structure Loop (σ α : Type) where
  stop : σ → Bool
  check : σ → Bool
  step : σ → σ
  out : σ → α

structure Exit (α : Type) where
  enabled : Bool
  valid : Bool
  value : α

variable {σ α : Type}

namespace Loop

/-- Expand the next iteration even if an earlier branch would have exited.
    The final record represents exhaustion of the iteration budget. -/
def exits (l : Loop σ α) : Nat → σ → Bool → Bool → List (Exit α)
  | 0, x, live, ok => [⟨live, ok, l.out x⟩]
  | fuel + 1, x, live, ok =>
    ⟨live && l.stop x, ok, l.out x⟩ ::
    l.exits fuel (l.step x) (live && !l.stop x) (ok && l.check x)

theorem count (l : Loop σ α) (n : Nat) (x : σ) (live ok : Bool) :
    (l.exits n x live ok).length = n + 1 := by
  induction n generalizing x live ok <;> simp [exits, *]

/-- A break disables every later exit, even if its arithmetic would fail. -/
private theorem disabled (l : Loop σ α) (n : Nat) (x : σ) (ok : Bool) :
    (l.exits n x false ok).filter Exit.enabled = [] := by
  induction n generalizing x ok <;> simp [exits, *]

theorem unique (l : Loop σ α) (n : Nat) (x : σ) (ok : Bool) :
    ∃ e, (l.exits n x true ok).filter Exit.enabled = [e] := by
  induction n generalizing x ok with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    cases h : l.stop x
    · simpa [exits,h] using ih (l.step x) (ok && l.check x)
    · simp [exits,h,disabled]

/-- Reference semantics, taking only the first reachable exit. -/
def run (l : Loop σ α) : Nat → σ → Option α
  | 0, x => some (l.out x)
  | n + 1, x => if l.stop x then some (l.out x)
    else if l.check x then l.run n (l.step x) else none

end Loop

/-- A rejected branch contributes a failed check only if selected.
    Values and checks are merged independently. -/
def merge (xs : List (Exit α)) : Option α :=
  if xs.all (fun e => !e.enabled || e.valid) then
    xs.foldr (fun e rest => if e.enabled then some e.value else rest) none
  else none

theorem omit_disabled (xs : List (Exit α)) :
    merge xs = merge (xs.filter Exit.enabled) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : x.enabled
    · simpa [merge,h] using ih
    · have same : xs.all (fun e => !e.enabled || e.valid) =
          (xs.filter Exit.enabled).all (fun e => !e.enabled || e.valid) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true,List.mem_filter]
        constructor
        · exact fun a e he => a e he.1
        · intro a e he
          cases en : e.enabled
          · rfl
          · simpa [en] using a e ⟨he,en⟩
      simp only [List.filter_cons, h, ite_true, merge, List.all_cons, List.foldr_cons, same]

private theorem invalid (l : Loop σ α) (n : Nat) (x : σ) :
    merge (l.exits n x true false) = none := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    cases h : l.stop x
    · simpa [merge,Loop.exits,h] using ih (l.step x)
    · simp [merge,Loop.exits,h]

theorem agreement (l : Loop σ α) (n : Nat) (x : σ) :
    merge (l.exits n x true true) = l.run n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    cases h : l.stop x
    · cases c : l.check x
      · simpa [merge,Loop.exits,Loop.run,h,c] using invalid l n (l.step x)
      · simpa [merge,Loop.exits,Loop.run,h,c] using ih (l.step x)
    · rw [omit_disabled]
      simp [Loop.exits,Loop.run,h,Loop.disabled,merge]

open BinIndex

def search (links : Int → Int) (y : Int) : Loop Int (Int × Int) where
  stop x := decide (links x ≥ y)
  check _ := true
  step := links
  out x := (x,links x)

theorem index (links : Int → Int) (y x : Int) (n : Nat) :
    merge ((search links y).exits n x true true) = some (scan links y n x) := by
  rw [agreement]
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    by_cases h : links x < y
    · simpa [Loop.run,search,scan,h,show ¬y ≤ links x by omega] using ih (links x)
    · simp [Loop.run,search,scan,h,show y ≤ links x by omega]

open BinPrice

structure Power where
  n : Nat
  f : Nat
  p : Nat

def allowed (a : Power) :=
  decide ((a.n % 2 = 1 → selected a.n a.f a.p ≤ cap) ∧
    (a.n / 2 ≠ 0 → mul a.f a.f ≤ cap))

/-- Continuing calculations after a rejected check are irrelevant. Keep
    their values bounded instead of growing unused powers by squaring. -/
def powers : Loop Power (Nat × Nat) where
  stop a := decide (a.n = 0)
  check := allowed
  step a := if allowed a then
    ⟨a.n / 2, if a.n / 2 = 0 then a.f else mul a.f a.f, selected a.n a.f a.p⟩
    else a
  out a := (a.p,a.n)

private theorem stopped (fuel f p : Nat) :
    powers.run fuel ⟨0,f,p⟩ = some (p,0) := by
  cases fuel <;> rfl

theorem price_loop (fuel n f p : Nat) :
    merge (powers.exits fuel ⟨n,f,p⟩ true true) = BinPrice.loop fuel n f p := by
  rw [agreement]
  induction fuel generalizing n f p with
  | zero => rfl
  | succ fuel ih =>
    by_cases zero : n = 0
    · subst n
      rfl
    have check : allowed ⟨n,f,p⟩ = true ↔
        (n % 2 = 1 → selected n f p ≤ cap) ∧ (n / 2 ≠ 0 → mul f f ≤ cap) := by
      simp only [allowed, decide_eq_true_eq]
    rw [Loop.run,BinPrice.loop]
    simp only [powers, decide_eq_true_eq, zero, ite_false, check]
    split
    · rename_i good
      rw [ite_eq_right (show ¬ (n % 2 = 1 ∧ cap < selected n f p) from
        fun h => (Nat.not_lt.mpr (good.1 h.1)) h.2)]
      by_cases last : n / 2 = 0
      · simpa only [powers,last,ite_true] using stopped fuel f (selected n f p)
      · simpa only [powers,ite_eq_right last,ite_eq_right (Nat.not_lt.mpr (good.2 last))] using
          ih (n / 2) (mul f f) (selected n f p)
    · split
      · rfl
      · split
        · omega
        · split <;> first | rfl | omega

def mergedPrice (id step : Int) : Option Nat :=
  if valid id step then
    let choices := powers.exits 18 ⟨id.natAbs,factor step.toNat,scale⟩ true true
    (merge choices).map fun r => if id < 0 then inverse r.1 else r.1
  else none

theorem same_price (id step : Int) : mergedPrice id step = price id step := by
  simp only [mergedPrice, price, price_loop]

open BinCache BinCache.Projection

def erase (links : Int → Int) (y x : Int) := if x = y then last else links x

/-- The contract clears the new key's old links before scanning.
    Every lookup in this scan is strictly below the insertion key, even
    on the final exit. The reverse links are never read by the scan. -/
theorem scan_erased (links : Int → Int) (y : Int) (n : Nat) {x : Int} (lt : x < y) :
    scan (erase links y) y n x = scan links y n x := by
  induction n generalizing x with
  | zero => simp [scan,erase,show x ≠ y by omega]
  | succ n ih =>
    have same : erase links y x = links x := by simp [erase,show x ≠ y by omega]
    rw [scan,scan,same]
    split
    · exact ih ‹links x < y›
    · rfl

/-- Execute both sets of exit conditions before updating either direction
    of the index. Existing keys still bypass the capacity and price checks. -/
def insert (s : Pool) (y : Int) : Option Pool := do
  if (s.cache y).isSome then return s
  if s.count + held s y ≥ 64 then none else
    let amount ← mergedPrice y s.step
    let (p,q) ← merge ((search (erase s.next y) y).exits 64 first true true)
    let cache := fun x => if x = y then some amount else s.cache x
    let anchor := (cache s.active).isNone
    return { s with
      cache := cache
      count := s.count + 1
      next := splice s.next anchor s.active p y q
      back := splice s.back anchor (-s.active) (-q) (-y) (-p) }

/-- Equality includes the failure case and the complete two link maps. -/
theorem same_cache (s : Pool) (y : Int) : insert s y = ensure s y := by
  simp only [insert, ensure, same_price, index]
  cases h : price y s.step with
  | none => rfl
  | some v =>
    have lower := ((success_iff ..).mp h).1.1
    have lt : first < y := by unfold first; omega
    simp only [scan_erased s.next y 64 lt]
    rfl

theorem admission {s : Pool} {ids : List Int} (h : Sound s ids) (y : Int) :
    (insert s y).isSome = true ↔ y ∈ ids ∨
      (ids.length + (if y = s.home ∨ s.home ∈ ids then 0 else 1) < 64 ∧
        valid y s.step ∧ power y s.step ≤ cap) := by
  rw [same_cache,can_index h]
  have pass : (price y s.step).isSome = true ↔ valid y s.step ∧ power y s.step ≤ cap := by
    cases eq : price y s.step with
    | some v =>
      obtain ⟨a,b,_⟩ := (success_iff _ _ _).mp eq
      simp [a,b]
    | none =>
      have no := (rejected_iff _ _).mp eq
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      exact fun h => no.elim (fun e => e h.1) (Nat.not_lt.mpr h.2)
  rw [pass]

-- A break skips a failed check. A failure before that break is observable.
example : merge [⟨true,true,7⟩,⟨false,false,8⟩] = some 7 := by decide
example : merge [⟨false,true,7⟩,⟨true,false,8⟩] = none := by decide
example : (powers.exits 18 ⟨0,scale,scale⟩ true true).length = 19 := Loop.count ..
example : ((search (fun _ => last) 0).exits 64 first true true).length = 65 := Loop.count ..

end SoraSwap.DepositLoops
