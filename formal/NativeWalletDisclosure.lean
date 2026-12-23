/- SPDX-License-Identifier: Apache-2.0 -/
import NativeWalletSelection

/-! Exactly characterize the result of retaining only one wallet's
movements. The private decision and the full history stay local. -/
namespace SoraSwap.NativeWalletDisclosure
open Iroha (AssetKey LedgerEvent)
open NativeWalletSelection (Target view select matching)
open NativeWalletMovements (keep project)
open NativePortfolio (Plan key)
open NativeSeries (Settings)
open NativePortfolioProof (events)
open NativeCompact (Record)
open FundingPlan (Flow total close)
open WalletRows (answer)
open NativeFundingPrivacy (cell)

variable {n m : Nat} {d : Settings n} {plans : List (Plan n)} {t : Target}
  {b : Plan n} {result : Option (List Record)} {os : List Record} {k : AssetKey}

def allowed (d : Settings n) (plans : List (Plan n)) (t : Target)
    (result : Option (List Record)) := (select d plans t).isSome && result.isSome

def visible (t : Target) (result : Option (List Record)) :=
  project t.balance (events (result.getD []))

theorem output : view d plans t result =
    if allowed d plans t result then some (visible t result) else none := by
  rw [view,allowed,visible]
  cases select d plans t <;> cases result <;> simp [NativeWalletSelection.projected]

/-- Two withheld statements give the same answer, regardless of the cause.
    Accepted statements compare only the two lists of amounts. -/
theorem disclosure {d' : Settings m} {plans' : List (Plan m)} {t' : Target}
    {other : Option (List Record)} :
    view d plans t result = view d' plans' t' other ↔
      allowed d plans t result = allowed d' plans' t' other ∧
      (allowed d plans t result = true → visible t result = visible t' other) := by
  rw [output,output]
  cases allowed d plans t result <;> cases allowed d' plans' t' other <;> simp

theorem same {other : List Record} (picked : select d plans t = some b) :
    view d plans t (some os) = view d plans t (some other) ↔
      project t.balance (events os) = project t.balance (events other) := by
  simp [disclosure,allowed,picked,visible]

theorem insert {pre extra post : List LedgerEvent} (quiet : ∀ e ∈ extra, keep k e = false) :
    project k (pre ++ extra ++ post) = project k (pre ++ post) := by
  have gap : project k extra = [] := by
    induction extra with
    | nil => rfl
    | cons e tail ih =>
      rw [NativeWalletMovements.skip (quiet e List.mem_cons_self)]
      exact ih (fun x h => quiet _ (.tail _ h))
  simp only [NativeWalletMovements.append,gap,List.append_nil]

theorem same_rows {other : List Record} (picked : select d plans t = some b)
    (shape : os.map NativeOperationReadings.stream = other.map NativeOperationReadings.stream) :
    view d plans t (some os) = view d plans t (some other) := by
  have unfoldEvents (rs : List Record) :
      events rs = (rs.map NativeOperationReadings.stream).flatten := by
    induction rs with
    | nil => rfl
    | cons o rs ih =>
      rw [NativeOperationReadings.events_cons,List.map_cons,List.flatten_cons,ih]
  apply (same picked).mpr
  rw [unfoldEvents,shape,← unfoldEvents]

theorem reorder {other : List (Plan n)} (perm : plans.Perm other) :
    view d plans t result = view d other t result := by
  have eq : select d plans t = select d other t := by
    have same : (matching d plans t).Perm (matching d other t) := perm.filter _
    have agree (a : Plan n) : select d plans t = some a ↔ select d other t = some a := by
      rw [NativeWalletSelection.selection,NativeWalletSelection.selection]
      exact and_congr_left' (by
        constructor
        · intro one
          rw [one] at same
          exact List.perm_singleton.mp same.symm
        · intro one
          rw [one] at same
          exact List.perm_singleton.mp same)
    exact Option.ext (fun a => agree a)
  rw [view,view,eq]

/-- Forget order and keep the earlier minimum-opening summary for the
    same wallet. This comparison assumes the same underlying records. -/
theorem funding (picked : select d plans t = some b) {i : Nat}
    (position : plans[i]? = some b) (messages : List SigningFiles.Bytes) :
    (view d plans t (some os)).map (total id) =
      NativeFundingPrivacy.view d plans i (some (os,messages)) := by
  rw [NativeWalletSelection.result_of picked,Option.map_some,
    NativeWalletMovements.total_cell,NativeFundingPrivacy.view,position]
  rfl

theorem final (ys : List Flow) (q : Nat) :
    (answer (some ys) q ys.length).map Prod.fst =
      NativeFundingView.answer (some (total id ys)) q := by
  simp [answer,NativeFundingView.answer]

theorem queries {d' : Settings m} {plans' : List (Plan m)} {t' : Target}
    {other : Option (List Record)} :
    view d plans t result = view d' plans' t' other ↔
      ∀ q i, answer (view d plans t result) q i = answer (view d' plans' t' other) q i :=
  WalletRows.universal.symm

end SoraSwap.NativeWalletDisclosure
