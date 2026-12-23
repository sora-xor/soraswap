/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePoolFeeFrame

/-!
Run the two reserve stores and the fee helper as a single proposed
inventory update. A failing division discards both stores. Presence
flags describe the decoded share and pot records at the selected bin.
-/
namespace SoraSwap.CodeFillCredit
open SwapExecution (Write)
open SwapFees (Inventory Sides)
open SwapFees.Allocation (write)
open FillCredit (conditions reserved faithful)

def Ready (d : Bool) (w : Write) (s : Inventory) : Prop :=
  w.fee = 0 ∨ 0 < (s w.key d).total

instance (d : Bool) (w : Write) (s : Inventory) : Decidable (Ready d w s) := by
  unfold Ready
  infer_instance

def reserve (d : Bool) (w : Write) (s : Inventory) : Option Inventory := do
  let (_, [a,b,.call 2304 .key .fee .direction], _) ←
    FillPosting.trace FillPosting.block | none
  let first ← FillPosting.applyAt w d w.key (s w.key) a
  let second ← FillPosting.applyAt w d w.key first b
  return fun k => if w.key = k then second else s k

def stepAt (d : Bool) (w : Write) (s : Inventory) (shares pot : Bool) : Option Inventory := do
  let next ← reserve d w s
  let (.returned log,_) ← CodePoolFeeFrame.replay (conditions w d next shares pot)
    FillCredit.program FillCredit.initial 256 | none
  let after ← log.foldlM (FillCredit.applyAt w w.key) (next w.key)
  return fun k => if w.key = k then after else s k

/-- A total inventory supplies both records. Sparse storage is handled by stepAt. -/
def step (d : Bool) (w : Write) (s : Inventory) : Option Inventory :=
  stepAt d w s true true

variable {d shares pot : Bool} {w : Write} {s : Inventory}

theorem stores (d : Bool) (w : Write) (s : Inventory) :
    reserve d w s = some (reserved w s) := by
  unfold reserve
  rw [FillPosting.dispatch]
  simp [FillPosting.expected,FillPosting.applyAt,FillPosting.value]
  funext k a
  by_cases hit : w.key = k <;> cases a <;> simp [reserved,hit]

theorem projected (d : Bool) (w : Write) (s : Inventory) (shares pot : Bool) :
    stepAt d w s shares pot =
      (FillCredit.project w d w.key (reserved w s) shares pot).map
        (fun after k => if w.key = k then after else s k) := by
  obtain ⟨final,replay,_⟩ := CodePoolFeeFrame.recorded (conditions w d (reserved w s) shares pot)
  simp only [stepAt,stores,Option.bind_eq_bind,Option.bind_some,replay,
    FillCredit.project,FillCredit.trace]
  cases FillCredit.expected (conditions w d (reserved w s) shares pot) with
  | zeroDivisor => rfl
  | returned log =>
    dsimp only
    cases log.foldlM (FillCredit.applyAt w w.key) (reserved w s w.key) <;> rfl

theorem free (zero : w.fee = 0) (d : Bool) (s : Inventory) (shares pot : Bool) :
    stepAt d w s shares pot =
      some (fun k => if w.key = k then write d w (s k) else s k) := by
  rw [projected,FillCredit.project,FillCredit.free _ _ _ _ _ zero]
  simp [List.foldlM]
  funext k a
  by_cases hit : w.key = k <;> cases d <;> cases a <;>
    simp [hit,reserved,write,SwapFees.Allocation.credit,zero]

theorem rejected (fee : w.fee ≠ 0) (empty : shares = false ∨ (s w.key d).total = 0)
    (pot : Bool) : stepAt d w s shares pot = none := by
  have bad : shares = false ∨ (reserved w s w.key d).total = 0 := by
    simpa [reserved] using empty
  rw [projected,FillCredit.project,FillCredit.rejected _ _ _ _ _ fee bad]
  rfl

/-- A missing pot record supplies typed zeros to both additions. -/
def loaded (d : Bool) (b : Sides) (pot : Bool) : Sides :=
  fun a => if !pot && a == d then {b a with pot := 0, growth := 0} else b a

theorem paid (fee : w.fee ≠ 0) (live : 0 < (s w.key d).total) (pot : Bool) :
    stepAt d w s true pot =
      some (fun k => if w.key = k then write d w (loaded d (s k) pot) else s k) := by
  rw [projected,FillCredit.project,FillCredit.trace]
  have pos := Nat.ne_of_gt live
  cases d <;> cases pot <;>
    simp [FillCredit.expected,conditions,FillCredit.supply,fee,reserved,pos,List.foldlM,
      FillCredit.applyAt,FillCredit.selected,FillCredit.side,FillCredit.old]
  all_goals
    funext k a
    by_cases hit : w.key = k <;> cases a <;>
      simp [hit,loaded,write,SwapFees.Allocation.credit,fee]

theorem admissible (ok : w.fee = 0 ∨
    (shares = true ∧ 0 < (s w.key d).total ∧ faithful (s w.key d) pot)) :
    stepAt d w s shares pot =
      some (fun k => if w.key = k then write d w (s k) else s k) := by
  by_cases fee : w.fee = 0
  · exact free fee _ _ _ _
  obtain ⟨rfl,live,read⟩ := ok.resolve_left fee
  have same : loaded d (s w.key) pot = s w.key := by
    funext a
    cases pot
    · obtain ⟨hp,hg⟩ := read rfl
      by_cases eq : a = d
      · subst a
        simp [loaded]
        generalize s w.key d = b at hp hg ⊢
        cases b
        simp_all only
      · simp [loaded,eq]
    · rfl
  rw [paid fee live]
  apply congrArg some
  funext k
  by_cases hit : w.key = k
  · subst k
    rw [same]
  · simp [hit]

theorem failureAt (d : Bool) (w : Write) (s : Inventory) (shares pot : Bool) :
    stepAt d w s shares pot = none ↔
      w.fee ≠ 0 ∧ (shares = false ∨ (s w.key d).total = 0) := by
  refine ⟨fun fail => ?_,fun bad => rejected bad.1 bad.2 pot⟩
  by_cases fee : w.fee = 0
  · rw [free fee] at fail
    contradiction
  refine ⟨fee,?_⟩
  cases shares
  · exact Or.inl rfl
  right
  by_cases nonzero : (s w.key d).total = 0
  · exact nonzero
  rw [paid fee (Nat.pos_of_ne_zero nonzero)] at fail
  contradiction

theorem refines (ok : Ready d w s) :
    step d w s = some (fun k => if w.key = k then write d w (s k) else s k) := by
  rcases ok with zero | live
  · exact free zero _ _ _ _
  · exact admissible (Or.inr ⟨rfl,live,fun h => by contradiction⟩)

theorem failure (d : Bool) (w : Write) (s : Inventory) :
    step d w s = none ↔ w.fee ≠ 0 ∧ (s w.key d).total = 0 := by
  simp [step,failureAt]

theorem success {t : Inventory} :
    step d w s = some t ↔
      Ready d w s ∧ t = (fun k => if w.key = k then write d w (s k) else s k) := by
  by_cases ok : Ready d w s
  · rw [refines ok,Option.some.injEq,eq_comm,and_iff_right ok]
  · have fail : step d w s = none := (failure d w s).mpr (by simpa [Ready] using ok)
    simp [fail,ok]

theorem preserved {t : Inventory} (ok : step d w s = some t) (k : Int) (side : Bool) :
    (t k side).total = (s k side).total ∧ (t k side).positions = (s k side).positions := by
  obtain ⟨_,rfl⟩ := success.mp ok
  by_cases hit : w.key = k
  · cases d <;> cases side <;> by_cases zero : w.fee = 0 <;>
      simp [hit,write,SwapFees.Allocation.credit,zero]
  · simp [hit]

theorem funded {p : SwapExecution.Pool} {q m used paid : Nat} {full : Bool}
    (linked : SwapFees.Linked p s) (report : SwapExecution.Report p q m used paid full)
    (mem : w ∈ SwapExecution.posted p q) : Ready p.cfg.baseInput w s :=
  Or.inr (SwapFees.credited linked report w mem).live

end SoraSwap.CodeFillCredit
