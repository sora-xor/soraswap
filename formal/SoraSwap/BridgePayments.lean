/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeFlow

/-!
Split each global balance change into the change in custody obligations
and the change in freely held units. A foreign burn or mint can affect
an unobserved partition. One visibility bit per event works for all
accounts and asset queries simultaneously.
-/
namespace SoraSwap.BridgePublic
open Ledger (Asset)
variable {n : Nat} {s t u : View n} {e : Event n} {es : List (Event n)}
  {r i j : Nat} {a x : Fin n} {q z : Int}

def View.reserveDelta (u : View n) (who : Fin n) (c : Asset) : Event n → Int
  | .send _ r _ _ q _ =>
    if (who = u.vault (u.key r) ∧ c = u.asset (u.key r)) ∧ u.home (u.key r) = 0 then q else 0
  | .receive _ r _ _ q =>
    if (who = u.vault (u.key r) ∧ c = u.asset (u.key r)) ∧ u.home (u.key r) = 0 then -q else 0
  | _ => 0

def View.freeDelta (u : View n) (who : Fin n) (c : Asset) (visible : Bool) : Event n → Int
  | .register a _ _ _ _ =>
    let fee := if u.fee > 0 then u.fee else 0
    (if who = u.treasury ∧ c = u.feeAsset then fee else 0) -
      (if who = a ∧ c = u.feeAsset then fee else 0)
  | .send a r _ _ q _ =>
    if (who = a ∧ c = u.asset (u.key r)) ∧ (u.home (u.key r) = 0 ∨ visible) then -q else 0
  | .receive _ r _ x q =>
    if (who = x ∧ c = u.asset (u.key r)) ∧ (u.home (u.key r) = 0 ∨ visible) then q else 0
  | _ => 0

def Paid (s t u : View n) (e : Event n) : Prop :=
  ∃ visible, ∀ who c, t.balance c who =
    s.balance c who + u.reserveDelta who c e + u.freeDelta who c visible e

theorem Send.paid (h : Send s t a r i j q z) (endRow : Resolved t u r) :
    Paid s t u (.send a r i j q z) := by
  by_cases home : t.home (t.key r) = 0
  · refine ⟨true,fun who c => ?_⟩
    have eq := (h.balances who c).resolve_right (fun bad => bad.1 home)
    simp [View.reserveDelta,View.freeDelta,endRow.asset,endRow.vault,endRow.domain,home,eq]
    split <;> split <;> omega
  have foreign := h.balances
  simp only [home,ne_eq,not_false_eq_true,and_false,↓reduceIte,Int.add_zero,true_and] at foreign
  rcases foreign a (t.coin r) with visible | hidden
  · refine ⟨true,fun who c => ?_⟩
    simp [View.reserveDelta,View.freeDelta,endRow.asset,endRow.vault,endRow.domain,home]
    split
    · next same =>
      obtain ⟨rfl,rfl⟩ := same
      simpa [Int.sub_eq_add_neg] using visible
    · next away => simpa [away] using foreign who c
  · refine ⟨false,fun who c => ?_⟩
    simp [View.reserveDelta,View.freeDelta,endRow.asset,endRow.domain,home]
    by_cases same : who = a ∧ c = t.coin r
    · obtain ⟨rfl,rfl⟩ := same
      exact hidden
    simpa [same] using foreign who c

theorem Receive.paid (h : Receive s t a r i x q) (endRow : Resolved t u r) :
    Paid s t u (.receive a r i x q) := by
  by_cases home : t.home (t.key r) = 0
  · refine ⟨true,fun who c => ?_⟩
    have eq := (h.balances who c).resolve_right (fun bad => bad.1 home)
    by_cases same : x = t.custody r
    · simp [View.reserveDelta,View.freeDelta,endRow.asset,endRow.vault,endRow.domain,home,eq,same]
      split <;> omega
    simp [View.reserveDelta,View.freeDelta,endRow.asset,endRow.vault,endRow.domain,home,eq,same]
    split <;> split <;> omega
  have foreign := h.balances
  simp only [home,ne_eq,not_false_eq_true,true_or,and_false,and_true,true_and] at foreign
  rcases foreign x (t.coin r) with visible | hidden
  · refine ⟨true,fun who c => ?_⟩
    simp [View.reserveDelta,View.freeDelta,endRow.asset,endRow.vault,endRow.domain,home]
    split
    · next same =>
      obtain ⟨rfl,rfl⟩ := same
      simpa using visible
    · next away => simpa [away] using foreign who c
  · refine ⟨false,fun who c => ?_⟩
    simp [View.reserveDelta,View.freeDelta,endRow.asset,endRow.domain,home]
    by_cases same : who = x ∧ c = t.coin r
    · obtain ⟨rfl,rfl⟩ := same
      exact hidden
    simpa [same] using foreign who c

theorem Step.paid (h : Step s t e) (ready : Ready s) (later : Permanent t u) : Paid s t u e := by
  have next := h.ready ready
  cases h with
  | send h => exact h.paid (next.resolve (ready.resolve h.active.1 h.toPermanent).present later)
  | receive h => exact h.paid (next.resolve (ready.resolve h.active.1 h.toPermanent).present later)
  | register h =>
    obtain ⟨⟨⟨⟨_,_⟩,coin⟩,treasury⟩,fee⟩ := later.constants
    refine ⟨true,fun who c => ?_⟩
    simp only [View.reserveDelta,View.freeDelta,fee,treasury,coin,h.balances]
    omega
  | _ =>
    rename_i h
    exact ⟨true, fun who c => by simp [h.balances,View.reserveDelta,View.freeDelta]⟩

theorem Trace.paid (h : Trace s es t) (ready : Ready s) (later : Permanent t u) :
    ∃ log : List (Event n × Bool), log.map Prod.fst = es ∧
    ∀ who c, t.balance c who = s.balance c who + (es.map (u.reserveDelta who c)).sum +
      (log.map fun row => u.freeDelta who c row.2 row.1).sum := by
  induction h with
  | nil => exact ⟨[],rfl,by simp⟩
  | @cons s m t e es head tail ih =>
    obtain ⟨visible,one⟩ := head.paid ready (tail.permanent.trans later)
    obtain ⟨log,order,rest⟩ := ih (head.ready ready) later
    refine ⟨(e,visible) :: log,by simp [order],fun who c => ?_⟩
    simp only [List.map_cons,List.sum_cons,rest,one]
    omega

end SoraSwap.BridgePublic
