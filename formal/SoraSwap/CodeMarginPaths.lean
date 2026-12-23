/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginRuntime

/-!
All symbolic paths have frames with canonical metadata. A valid market
and a consistent account exclude six paths. These are witnesses for one
invocation, without any assumption about reachability from an empty book.
-/
namespace SoraSwap.CodeMarginPaths
open CodeMarginMachine (Path)
open CodeMarginSelect (Frame select tick)
open CodeMarginSpec (spec paths exhaustive)
open MarginExecution (Config Account Consistent)
open MarginExecution.Projection (valid)
open Markets.Margin (S health)

variable {n : Nat}

def explicit (p : Path) :=
  match p with
  | .liquidate (.settled e ..) => e
  | _ => false

def sample (p : Path) : Frame 4 :=
  let actor : Fin 4 := match p with
    | .deposit (.self _) => 1
    | .configure .wrong | .deposit .wrong | .withdraw .wrong | .approve .wrong
    | .lock .wrong | .release .wrong => 2
    | _ => 0
  let matching := decide (p ∉ [.deposit .other,.approve .other,.lock .other,.release .other])
  let risk : Int := match p with
    | .register .lowWeight => 0
    | .register .highWeight => (10000*S : Nat) + 1
    | _ => (10000*S : Nat)
  let threshold : Int := match p with
    | .register .lowThreshold => -1
    | .register .highThreshold => (10000*S : Nat) + 1
    | _ => (10000*S : Nat)
  let penalty : Int := match p with
    | .configure .low => -1
    | .configure .high => (2000*S : Nat) + 1
    | _ => (2000*S : Nat)
  let qty := match p with
    | .deposit .zero | .withdraw .zero | .lock .zero | .release .zero => 0
    | _ => 100
  let c : Config 4 := ⟨0,1,10,if p.mode = .shifted then 10000*S-1 else 10000*S,
    if p = .withdraw (.checked .zero false) then 10000*S+1 else 10000*S,
    if explicit p then 100 else 1⟩
  let col := match p with
    | .withdraw .short => 0
    | .withdraw (.checked _ false) | .liquidate .missing => 100
    | .liquidate (.settled _ _ _ positive) => if positive then 100 else 0
    | _ => 400
  let exposure := match p with
    | .liquidate (.settled false _ false positive) => if positive then 50 else 0
    | .liquidate (.settled true _ false positive) => if positive then 101 else 1
    | .liquidate (.settled ..) | .liquidate .missing | .approve .short => 200
    | .release (.saved .zero) => 100
    | _ => if p.mode = .zero then 0 else 200
  let limit := if p.approved && p ≠ .lock (.denied true) then 500 else 0
  let rating := match p with
    | .liquidate (.settled false _ false _) => 0
    | _ => health col exposure c.weight
  let x : Account 4 := ⟨if p = .deposit (.self false) then 1 else 0,col,exposure,limit,rating,0⟩
  let row := if p.bound then some x else none
  ⟨p.action,actor,c,p.listed,row,matching,qty,risk,threshold,penalty,p.configured,
    if p.configured then 0 else 500*S,p.bound && p.approved,decide (p ≠ .liquidate .missing),explicit p⟩

def metadata (f : Frame n) : Bool :=
  (if f.explicit then (List.range 29).any fun d => f.market.tick == tick (some d)
   else f.market.tick == tick none) &&
  (if f.configured then f.listed && decide (f.rate ≤ 2000*S) else f.rate == 500*S) &&
  (if f.stored then f.row.isSome else f.row.all (fun x => x.approval == 0))

def validMarket (f : Frame n) := decide (0 < f.market.weight ∧ f.market.weight ≤ 10000*S ∧
  0 < f.market.threshold ∧ f.market.threshold ≤ 10000*S ∧ 0 < f.market.tick)

def sane (f : Frame n) :=
  metadata f && validMarket f && f.row.all fun x =>
    decide (x.owner ≠ f.market.vault ∧ x.exposure ≤ x.approval ∧ f.market.tick ∣ x.collateral ∧
      x.healthBps = health x.collateral x.exposure f.market.weight)

theorem records {f : Frame n} (ok : sane f = true) :
    metadata f = true ∧ valid f.market ∧ ∀ x, f.row = some x → Consistent f.market x := by
  obtain ⟨pair,rows⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨tags,cfg⟩ := Bool.and_eq_true_iff.mp pair
  refine ⟨tags,by unfold valid; exact of_decide_eq_true cfg,?_⟩
  intro x found
  rw [found,Option.all_some] at rows
  obtain ⟨separate,consent,aligned,current⟩ := of_decide_eq_true rows
  exact ⟨separate,consent,aligned,current⟩

def admissible : Path → Bool
  | .withdraw (.checked .zero false) | .deposit (.self false)
  | .liquidate (.settled false _ false _) => false
  | _ => true

def concrete := paths.filter admissible

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem checked :
    paths.length = 82 ∧ paths.Nodup ∧ concrete.length = 76 ∧
      (paths.all fun p => select (sample p) == p && metadata (sample p) &&
        (validMarket (sample p) == decide (p ≠ .withdraw (.checked .zero false))) &&
        (sane (sample p) == admissible p)) = true := by
  decide +kernel

theorem witness (p : Path) :
    select (sample p) = p ∧ metadata (sample p) = true ∧
    (validMarket (sample p) = true ↔ p ≠ .withdraw (.checked .zero false)) ∧
    sane (sample p) = admissible p := by
  have ok := List.all_eq_true.mp checked.2.2.2 p (exhaustive p)
  simp only [Bool.and_eq_true_iff,beq_iff_eq] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,by simp [ok.1.2],ok.2⟩

private theorem zero (f : Frame n) (cfg : valid f.market) :
    CodeMarginSelect.withdraw f ≠ .checked .zero false := by
  unfold CodeMarginSelect.withdraw
  cases f.row with
  | none => simp
  | some x =>
    simp only
    split
    · simp
    split
    · simp
    split
    · simp
    by_cases empty : x.exposure = 0
    · simp [CodeMarginSelect.mode,empty,MarginExecution.Projection.recalc,cfg.2.2.2.1]
    · simp [CodeMarginSelect.mode,empty]
      split <;> simp

theorem market (p : Path) : (∃ n, ∃ f : Frame n, metadata f = true ∧
    valid f.market ∧ select f = p) ↔ p ≠ .withdraw (.checked .zero false) := by
  constructor
  · rintro ⟨n,f,_,cfg,rfl⟩
    cases method : f.method <;> simp [select,method]
    exact zero f cfg
  · intro allowed
    have facts := witness p
    refine ⟨4,sample p,facts.2.1,?_,facts.1⟩
    unfold valid
    exact of_decide_eq_true (facts.2.2.1.mpr allowed)

private theorem deposit (f : Frame n) (safe : ∀ x, f.row = some x → Consistent f.market x) :
    CodeMarginSelect.deposit f ≠ .self false := by
  unfold CodeMarginSelect.deposit
  split
  · simp
  split
  · simp
  cases row : f.row with
  | none => simp only; split <;> simp
  | some x =>
    simp only
    split
    · simp
    rename_i same
    have away := (safe x row).separate
    simp only [ne_eq,Decidable.not_not] at same
    rw [same] at away
    split <;> simp

private theorem liquidation (f : Frame n) (tags : metadata f = true) (cfg : valid f.market)
    (safe : ∀ x, f.row = some x → Consistent f.market x) :
    admissible (.liquidate (CodeMarginSelect.liquidate f)) = true := by
  unfold CodeMarginSelect.liquidate
  cases row : f.row with
  | none => rfl
  | some x =>
    simp only
    split
    · rfl
    rename_i bad
    split
    · rfl
    cases explicit : f.explicit with
    | true => rfl
    | false =>
      have unit : f.market.tick = 1 := by
        have known := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp tags).1).1
        rw [explicit] at known
        exact eq_of_beq known
      have lower := Nat.lt_of_not_ge bad
      rw [(safe x row).current] at lower
      have debt := MarginExecution.underwater cfg lower
      have paid : x.exposure ≤ CodeMarginSelect.charge x.exposure f.rate f.market.tick := by
        rw [CodeMarginSelect.charge,Pricing.down,unit,Nat.one_mul,Nat.mul_one]
        exact (Nat.le_div_iff_mul_le (by decide : 0 < 10000*S)).mpr
          (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
      rw [decide_eq_true (Nat.lt_of_lt_of_le debt paid)]
      rfl

theorem possible (p : Path) :
    (∃ n, ∃ f : Frame n, sane f = true ∧ select f = p) ↔ admissible p = true := by
  constructor
  · rintro ⟨n,f,ok,rfl⟩
    obtain ⟨tags,cfg,safe⟩ := records ok
    cases method : f.method <;> simp only [select,method] <;> try rfl
    · have separate := deposit f safe
      cases h : CodeMarginSelect.deposit f <;> try rfl
      rename_i fresh
      cases fresh <;> first | rfl | exact False.elim (separate h)
    · exact liquidation f tags cfg safe
    · have bounded := zero f cfg
      cases h : CodeMarginSelect.withdraw f <;> try rfl
      rename_i mode passed
      cases mode <;> cases passed <;> first | rfl | exact False.elim (bounded h)
  · intro allowed
    exact ⟨4,sample p,(witness p).2.2.2.trans allowed,(witness p).1⟩

theorem traces {x : CodePolicy.Loaded} (ok : CodeMarginImage.Checked x) (p : Path) :
    CodeMarginRuntime.inspect x.file (sample p) = some (spec p) ∧ metadata (sample p) = true ∧
      (sane (sample p) = true ↔ p ∈ concrete) := by
  rw [CodeMarginRuntime.actual ok,(witness p).1,(witness p).2.2.2]
  exact ⟨rfl,(witness p).2.1,by simp [concrete,exhaustive p]⟩

end SoraSwap.CodeMarginPaths
