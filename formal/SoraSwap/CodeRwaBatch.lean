/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaPost
import SoraSwap.RedemptionPosted

/-! Exact guard and batch equivalence, prior to any ledger execution. -/
namespace SoraSwap.CodeRwaBatch
open CodeRwaMachine (interpret)
open CodeRwaDecode (Proposal stage)
open CodeRwaPost (openTicket redeem refund requested reported configured settled cancelled)
open CodeRwaSelect (Encoding Accurate Plain select)
open CodePolicy (Loaded)
open Redemption (State Config Action)
open Redemption.Projection (quote)

variable {n m : Nat}

def preview (f : CodeImage.File) (z : Encoding) (c : Config n) (s : State n m)
    (a : Fin n) (slot : Nat) (op : Action m) :=
  (interpret f (select z c s a slot op)).bind (stage z c s a slot op)

def expected (c : Config n) (s : State n m) (a : Fin n) (slot : Nat) :
    Action m → Option (Proposal n m)
  | .report p t h =>
    if a = c.controller ∧ p > 0 ∧ 1 ≤ h ∧ h ≤ 3 ∧ t ≥ s.reserved then
      some ⟨[],{s with price := p,total := t,status := h},none⟩
    else none
  | .window k =>
    if a = c.controller ∧ 1 ≤ k ∧ k ≤ 1000000 then some ⟨[],{s with window := k},none⟩
    else none
  | .request id q _ =>
    if s.status = 1 ∧ (s.ticket id).isNone ∧ q > 0 ∧ s.reserved ≤ s.total ∧
        q ≤ s.total - s.reserved ∧ quote c q s.price > 0 then
      some (openTicket c s a slot id q (quote c q s.price) s.window)
    else none
  | .settle id =>
    (s.ticket id).bind fun r =>
      if a = c.controller ∧ r.status = 1 ∧ slot ≤ r.deadline ∧
          s.total ≥ s.reserved ∧ s.reserved ≥ r.shares then
        some (redeem c s a id r)
      else none
  | .cancel id =>
    (s.ticket id).bind fun r =>
      if r.status = 1 ∧ r.owner = a ∧ s.reserved ≥ r.shares then some (refund c s id r)
      else none

variable {x : Loaded} {z : Encoding} {c : Config n} {s : State n m}
  {a : Fin n} {slot : Nat} {op : Action m} {p : Proposal n m}

set_option maxHeartbeats 2500000

theorem proposed (ok : CodeRwaImage.Checked x) (layout : Accurate z c s) :
    preview x.file z c s a slot op = expected c s a slot op := by
  rw [preview,CodeRwaTrace.image ok,Option.bind_some]
  cases op with
  | report price total status =>
    simp only [select,CodeRwaSelect.report,expected]
    repeat' first | rfl | split | omega
  | window k =>
    simp only [select,CodeRwaSelect.window,expected]
    repeat' first | rfl | split | omega
  | request i q low =>
    simp only [select,CodeRwaSelect.request,expected,CodeRwaSelect.exact_quote layout]
    cases found : s.ticket i <;> simp only [Option.isSome_some,Option.isSome_none,
      Option.isNone_some,Option.isNone_none,Bool.false_eq_true,↓reduceIte,true_and,false_and,and_false]
    all_goals repeat' first | rfl | exact requested _ _ _ _ _ _ _ layout | split | omega
  | settle i =>
    simp only [select,CodeRwaSelect.settle,expected]
    cases found : s.ticket i with
    | none => rfl
    | some r =>
      simp only [Option.bind_some]
      repeat' first | rfl | exact settled _ _ _ _ _ _ found | split | omega
  | cancel i =>
    simp only [select,CodeRwaSelect.cancel,expected]
    cases found : s.ticket i with
    | none => rfl
    | some r =>
      simp only [Option.bind_some]
      repeat' first | rfl | exact cancelled _ _ _ _ _ _ found | split | omega

theorem payments (ok : CodeRwaImage.Checked x) (layout : Accurate z c s)
    (hit : preview x.file z c s a slot op = some p) :
    p.ops = RedemptionPosted.payments c s a op := by
  rw [proposed ok layout] at hit
  cases op with
  | report | window | request =>
    simp only [expected] at hit
    split at hit <;> cases hit <;> rfl
  | settle i | cancel i =>
    simp only [expected] at hit
    obtain ⟨r,found,eq⟩ := Option.bind_eq_some_iff.mp hit
    split at eq <;> cases eq <;> simp [RedemptionPosted.payments,found,redeem,refund]

end SoraSwap.CodeRwaBatch
