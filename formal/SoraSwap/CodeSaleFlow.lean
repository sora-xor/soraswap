/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSaleWords

/-!
Check the region from the public sale entry through the first mint
setup. Unrelated callers may use the same private functions. Track a
private visit only when its genuine saved continuation is in this
region. The two leaf functions may finish through a common abort block.
-/
namespace SoraSwap.CodeSaleFlow
open CodeFlow (Text State instruction fetch edges Step)
open CodePassage (History)
open CodeSaleWords (first second aborting Field follows Holds Changes replay)
open CodeSelection (Algebra)

def outer (i : Nat) :=
  (4442 ≤ i && i ≤ 4563) || (4723 ≤ i && i ≤ 4742)

def active (s : State) := outer s.pc || s.stack.any outer

def located (s : State) :=
  match s.stack with
  | [] => outer s.pc
  | [4488] => first s.pc || aborting s.pc
  | [4532] => second s.pc || aborting s.pc
  | _ => false

def edge (t : Text) (i : Nat) (s : State) :=
  !active s || (located s && (s.pc != 4563 || i == 4562) &&
    [Field.domain,.asset,.supply].all fun k => follows k i s.pc (fetch t i))

def exits (t : Text) (i : Nat) (stack : List Nat) :=
  match instruction t i with
  | .call d => edge t i ⟨d,(i+1)::stack⟩
  | .ret =>
    match stack with
    | [] => true
    | j :: rest => edge t i ⟨j,rest⟩
  | op => (edges i op).all fun j => edge t i ⟨j,stack⟩

def control (t : Text) (i : Nat) :=
  if i = 4487 then decide (instruction t i = .call 1241)
  else if i = 4531 then decide (instruction t i = .call 5934)
  else if i = 1276 ∨ i = 6611 then decide (instruction t i = .ret)
  else true

/-- Outside the caller region, no instruction can jump or return
    directly into it. For JAL, include both its target and continuation. -/
def row (t : Text) (i : Nat) :=
  (outer i || (edges i (instruction t i)).all fun j => !outer j) &&
    (control t i && [[],[4488],[4532]].all fun stack =>
      !located ⟨i,stack⟩ || exits t i stack)

def scan (t : Text) : Nat → Nat → Bool
  | 0, i => i ≥ t.size || row t i
  | d+1, i => scan t d i && scan t d (i + (1 <<< d))

def check (t : Text) :=
  let d := t.size.log2 + 1
  t.size ≤ (1 <<< d) && scan t d 0

def Checked (t : Text) := ∀ i, i < t.size → row t i = true

variable {t : Text} {i j depth start root : Nat} {u v s : State} {xs : List Nat}

theorem covered (h : scan t depth start = true) (lo : start ≤ i)
    (hi : i < start + (1 <<< depth)) (live : i < t.size) : row t i = true := by
  induction depth generalizing start with
  | zero =>
    have eq : start = i := by simp only [Nat.shiftLeft_zero] at hi; omega
    subst start
    simpa [scan,Nat.not_le.mpr live] using h
  | succ d ih =>
    rw [scan,Bool.and_eq_true] at h
    rw [Nat.shiftLeft_eq,Nat.pow_succ] at hi
    by_cases side : i < start + (1 <<< d)
    · exact ih h.1 lo side
    · exact ih h.2 (by omega) (by simp only [Nat.shiftLeft_eq]; omega)

theorem checked (h : check t = true) : Checked t := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact fun i live => covered h.2 (Nat.zero_le i) (by omega) live

theorem earlier (good : row t u.pc = true) (step : Step t u v)
    (hit : active v = true) : active u = true := by
  rw [row,Bool.and_eq_true] at good
  by_cases yes : outer u.pc = true
  · simp [active,yes]
  have safe := List.all_eq_true.mp (Bool.or_eq_true_iff.mp good.1 |>.resolve_left yes)
  cases step with
  | ordinary _ jump =>
    have out := safe _ jump
    simp [active] at hit out ⊢
    exact Or.inr (hit.resolve_left (by simp [out]))
  | @enter pc dest stack call =>
    have back := safe (pc+1) (by simp [call,edges])
    have front := safe dest (by simp [call,edges])
    simp [active] at hit back front ⊢
    simp [front,back] at hit
    exact Or.inr hit
  | @leave pc next stack ret =>
    simp [active] at hit ⊢
    exact Or.inr hit

theorem known (inside : located u = true) : u.stack ∈ [[],[4488],[4532]] := by
  unfold located at inside
  split at inside <;> simp_all

theorem next (good : row t u.pc = true) (inside : located u = true)
    (step : Step t u v) : edge t u.pc v = true := by
  rw [row,Bool.and_eq_true] at good
  have moves := List.all_eq_true.mp (Bool.and_eq_true_iff.mp good.2).2 _ (known inside)
  have allowed : exits t u.pc u.stack = true := by simpa [inside] using moves
  cases step with
  | @ordinary i j stack notCall jump =>
    have notRet : instruction t i ≠ .ret := by intro eq; simp [eq,edges] at jump
    have localOK : (edges i (instruction t i)).all (fun k => edge t i ⟨k,stack⟩) = true := by
      change exits t i stack = true at allowed
      unfold exits at allowed
      cases h : instruction t i <;> first | exact False.elim (notRet h) | exact False.elim (notCall _ h) | simpa only [h] using allowed
    exact List.all_eq_true.mp localOK j jump
  | enter call => simpa [exits,call] using allowed
  | leave ret => simpa [exits,ret] using allowed

variable {α : Type}

def Origin (t : Text) (root : Nat) (s : State) (xs : List Nat) :=
  root = 4442 ∧ located s = true ∧
    (s.pc = 4563 → ∃ before, xs = 4562 :: before ∧ History t root ⟨4562,[]⟩ before) ∧
    ∀ (α : Type) (a : Algebra α) cells (change : Changes α) k,
      Holds a (replay t a cells change xs) s.pc k

theorem history (ok : Checked t) (entry : outer root = true → root = 4442)
    (live : ∀ q, CodeFlow.Run t root q → q.pc < t.size)
    (steps : History t root s xs) (hit : active s = true) : Origin t root s xs := by
  induction steps with
  | initial =>
    have same := entry (by simpa [active] using hit)
    subst root
    exact ⟨rfl,rfl,by simp,fun _ _ cells _ k => CodeSaleWords.initial k cells⟩
  | @more a b prior before step ih =>
    have good := ok a.pc (live _ (CodePassage.run before))
    obtain ⟨started,inside,_,held⟩ := ih (earlier good step hit)
    have move := next good inside step
    simp only [edge,hit,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,
      bne_iff_ne,beq_iff_eq,List.all_eq_true] at move
    refine ⟨started,move.1.1,?_,?_⟩
    · intro pc
      have previous := move.1.2.resolve_left (by simp [pc])
      rcases a with ⟨i,stack⟩
      change i = 4562 at previous
      subst i
      have allowed := known inside
      change stack ∈ [[],[4488],[4532]] at allowed
      simp at allowed
      rcases allowed with rfl | rfl | rfl
      · exact ⟨prior,rfl,before⟩
      all_goals contradiction
    · intro β input cells change k
      have mem : k ∈ [Field.domain,.asset,.supply] := by cases k <;> simp
      rw [replay]
      exact CodeSaleWords.retained (held _ input cells change k) (move.2 _ mem) _

end SoraSwap.CodeSaleFlow
