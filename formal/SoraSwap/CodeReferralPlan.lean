/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeReferralExecution

/-! Reconstruct exactly the authorized effect from every returned writer
trace. Zero shares leave both counters untouched. -/
namespace SoraSwap.CodeReferralPlan
open CodeReferralSelect (Frame select aligned)
open CodeReferralSpec (fixed value key portion residual)
open CodeReferralDecode (expected reward)
open CodeReferralExecution (Proposal preview resolve transfer write add increment)
open CodeReferralGuards (quantity account)
open ReferralExecution (Book put creditTo cleared)
open CodePolicy (Loaded)

variable {n m : Nat}

def enroll (f : Frame n m) (parent : Option (Fin m)) : Proposal n m :=
  ⟨none,put f.book f.member ⟨some f.actor,parent,0,0,0,0⟩⟩

def bind (f : Frame n m) :=
  if f.row.owner = none then some (enroll f f.row.parent) else none

def link (f : Frame n m) :=
  if f.row.owner = none ∧ f.member ≠ f.parent ∧ (f.book f.parent).owner.isSome then
    some (enroll f (some f.parent))
  else none

def distribute (f : Frame n m) : Book n m :=
  match f.row.parent with
  | none => creditTo f.book f.member f.qty
  | some p => creditTo (creditTo f.book f.member f.portion) p f.left

def accrue (f : Frame n m) : Option (Proposal n m) :=
  if f.row.owner.isSome ∧ 0 < f.qty ∧ f.found ∧ aligned f.digits f.qty ∧
      f.actor ≠ f.config.treasury then
    some ⟨some ⟨f.config.asset,.transfer f.actor f.config.treasury f.qty⟩,distribute f⟩
  else none

def claim (f : Frame n m) : Option (Proposal n m) :=
  if f.row.owner = some f.actor ∧ 0 < f.row.pending ∧ f.config.threshold ≤ f.row.pending ∧
      f.config.treasury ≠ f.actor then
    some ⟨some ⟨f.config.asset,.transfer f.config.treasury f.actor f.row.pending⟩,
      put f.book f.member (cleared f.row)⟩
  else none

def plan (f : Frame n m) :=
  match f.method with
  | .bind => bind f
  | .parent => link f
  | .accrue => accrue f
  | .claim => claim f
  | _ => none

theorem binding (f : Frame n m) :
    (expected (.bind f.row.owner.isSome)).bind (resolve f) = bind f := by
  cases row : f.row.owner <;> simp [bind,row,expected,resolve,write,transfer,enroll]

theorem linked (f : Frame n m) :
    (expected (.parent (CodeReferralSelect.link f))).bind (resolve f) = link f := by
  cases row : f.row.owner <;> cases p : (f.book f.parent).owner <;>
    by_cases eq : f.member = f.parent <;>
    simp [CodeReferralSelect.link,link,row,p,eq,expected,resolve,write,transfer,enroll]

theorem paid (f : Frame n m) :
    (expected (.claim (CodeReferralSelect.claim f))).bind (resolve f) = claim f := by
  cases row : f.row.owner <;> simp only [CodeReferralSelect.claim,claim,row]
  all_goals repeat' first | rfl | split | contradiction
  all_goals grind

theorem allocated (f : Frame n m) (pos : 0 < f.qty) :
    write f (reward f.digits.isSome (CodeReferralSelect.shares f)) = some (distribute f) := by
  cases p : f.row.parent with
  | none =>
    simp [CodeReferralSelect.shares,distribute,p,reward,write,add,quantity,creditTo,pos,increment]
  | some i =>
    by_cases a : 0 < f.portion <;> by_cases b : 0 < f.left <;>
      simp [CodeReferralSelect.shares,distribute,p,reward,write,add,quantity,creditTo,a,b,
        portion,residual,increment]

theorem funded (f : Frame n m) :
    (expected (.accrue (CodeReferralSelect.accrual f))).bind (resolve f) = accrue f := by
  simp only [CodeReferralSelect.accrual,accrue]
  repeat' split
  all_goals first | rfl | contradiction | skip
  all_goals try
    rename_i h
    simp only [expected,Option.bind_some,resolve,transfer,fixed,quantity,account,
      Option.bind_eq_bind,Option.bind_some,allocated f h.2.1]
    rfl
  all_goals grind

theorem proposed {x : Loaded} (ok : CodeReferralImage.Checked x) (f : Frame n m) :
    preview x.file f = plan f := by
  rw [CodeReferralExecution.actual ok]
  cases h : f.method <;> simp only [select,plan,h]
  case bind => exact binding f
  case parent => exact linked f
  case accrue => exact funded f
  case claim => exact paid f
  all_goals rfl

end SoraSwap.CodeReferralPlan
