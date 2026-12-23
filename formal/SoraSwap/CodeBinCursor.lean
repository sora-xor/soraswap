/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BinCache
import SoraSwap.SwapExecution

/-!
The execution cursor names the next bin to examine. BinIndex.walk
starts strictly after its argument. A live active bin must therefore
be included separately, while a retired active bin is only an anchor.
In directed coordinates a missing neighbor is always BinIndex.last.
-/
namespace SoraSwap.CodeBinCursor
open SwapExecution (Pool scan keys execute)
open BinIndex (Valid last walk)

def cursor (p : Pool) := if p.active ∈ p.ids then p.active else p.step p.active

def Reach (p : Pool) (k : Int) := k ∈ p.ids ∨ k = last

def direct (p : Pool) : Nat → Int → List Int
  | 0, _ => []
  | n+1, k => if k = last then [] else k :: direct p n (p.step k)

variable {p : Pool} {k : Int}

theorem start (ok : Valid p.ids p.active p.step) : Reach p (cursor p) := by
  unfold cursor
  split
  · exact Or.inl (by assumption)
  · exact (ok.links p.active (.inr (.inr rfl))).2.1.symm

theorem step (ok : Valid p.ids p.active p.step) (live : Reach p k) (ne : k ≠ last) :
    k ∈ p.ids ∧ Reach p (p.step k) ∧ (BinCache.orient p.cfg.baseInput k).natAbs ≤ 200_000 := by
  have mem := live.resolve_right ne
  refine ⟨mem,(ok.links k (.inr (.inl mem))).2.1.symm,?_⟩
  have range := ok.bounded k mem
  unfold BinIndex.InRange BinIndex.first BinIndex.last at range
  unfold BinCache.orient
  split <;> omega

theorem empty (p : Pool) (n : Nat) (k : Int) : direct p (n+1) k = [] ↔ k = last := by
  rw [direct]
  split <;> simp_all

theorem cons (p : Pool) (n : Nat) {k : Int} (ne : k ≠ last) :
    direct p (n+1) k = k :: direct p n (p.step k) := by
  rw [direct,ite_eq_right ne]

theorem after (p : Pool) (n : Nat) (k : Int) :
    direct p n (p.step k) = walk p.step n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [direct,walk,ih]

theorem shorter (p : Pool) (k : Int) {n m : Nat} (h : n ≤ m) :
    direct p n k = (direct p m k).take n := by
  induction n generalizing k m with
  | zero => simp [direct]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      by_cases stop : k = last
      · simp [direct,stop]
      rw [cons p n stop,cons p m stop,List.take_succ_cons,ih _ (Nat.le_of_succ_le_succ h)]

theorem candidates (ok : Valid p.ids p.active p.step) :
    direct p 64 (cursor p) = BinIndex.candidates p.ids p.active p.step := by
  have cap := BinIndex.candidate_capacity ok
  unfold cursor
  unfold BinIndex.candidates at cap ⊢
  by_cases live : p.active ∈ p.ids
  · rw [ite_eq_left live] at cap
    have room : (walk p.step 64 p.active).length ≤ 63 := by
      rw [List.length_cons] at cap
      omega
    rw [ite_eq_left live,ite_eq_left live,cons p 63 (Int.ne_of_lt ok.cursor.2),
      shorter p _ (by decide : 63 ≤ 64),after,List.take_of_length_le room]
  · rw [ite_eq_right live,ite_eq_right live,after]

theorem initialSegment (ok : Valid p.ids p.active p.step) (n : Nat) (h : n ≤ 64) :
    direct p n (cursor p) = (BinIndex.candidates p.ids p.active p.step).take n := by
  rw [shorter p _ h,candidates ok]

theorem bounded (ok : Valid p.ids p.active p.step) :
    direct p p.limit (cursor p) = (BinIndex.candidates p.ids p.active p.step).take p.limit := by
  exact initialSegment ok _ p.bounds.2

theorem scanPrefix (p : Pool) (n : Nat) (ks : List Int) (amount : Nat) :
    scan p n (ks.take n) amount = scan p n ks amount := by
  induction n generalizing ks amount with
  | zero => rfl
  | succ n ih =>
    cases ks with
    | nil => rfl
    | cons k ks => simp only [List.take_succ_cons,scan,ih]

theorem visited (ok : Valid p.ids p.active p.step) (amount : Nat) :
    scan p p.limit (direct p p.limit (cursor p)) amount = keys p amount := by
  rw [bounded ok,scanPrefix,keys]

theorem outOfRange (ok : Valid p.ids p.active p.step)
    (outside : 200_000 < (BinCache.orient p.cfg.baseInput (cursor p)).natAbs) :
    cursor p = last ∧ BinIndex.candidates p.ids p.active p.step = [] ∧
    (∀ amount, keys p amount = []) ∧
    (∀ amount minimum full, execute p amount minimum full = none) := by
  have stop : cursor p = last := by
    by_cases h : cursor p = last
    · exact h
    exact False.elim (Nat.not_le_of_lt outside (step ok (start ok) h).2.2)
  have exhausted : BinIndex.candidates p.ids p.active p.step = [] := by
    rw [← candidates ok]
    exact (empty p 63 _).mpr stop
  have noneLeft (amount : Nat) : keys p amount = [] := by
    rw [keys,exhausted]
    cases p.limit <;> rfl
  refine ⟨stop,exhausted,noneLeft,?_⟩
  intro amount minimum full
  simp [execute,noneLeft,SwapArithmetic.Projection.run,SwapArithmetic.Projection.plan]

end SoraSwap.CodeBinCursor
