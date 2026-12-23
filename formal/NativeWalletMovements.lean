/- SPDX-License-Identifier: Apache-2.0 -/
import NativeOperationReadings
import NativeFundingPrivacy

/-! Project the physical trace onto one exact asset key. A self-transfer
occupies one local row with two positive legs. Empty rows disappear. -/
namespace SoraSwap.NativeWalletMovements
open Iroha (LedgerEvent AssetKey)
open NativeWallet (paid received volume)
open NativePhysicalTrace (relevant)
open NativePortfolio (Plan key)
open NativeSeries (Settings)
open NativePortfolioProof (events)
open NativeFundingPrivacy (cell)
open NativeCompact (Record)
open FundingPlan (Flow total empty)

def delta (k : AssetKey) (e : LedgerEvent) : Flow := ⟨paid k e,received k e⟩
def keep (k : AssetKey) (e : LedgerEvent) : Bool := decide (delta k e ≠ empty)
def project (k : AssetKey) (es : List LedgerEvent) := (es.filter (keep k)).map (delta k)

variable {k : AssetKey} {e : LedgerEvent} {es pre post : List LedgerEvent}
  {x : Flow} {i : Nat} {n : Nat} {d : Settings n} {b : Plan n} {os : List Record}

theorem positive : keep k e = true ↔ 0 < paid k e ∨ 0 < received k e := by
  simp only [keep,delta,empty,decide_eq_true_eq,ne_eq,Flow.mk.injEq]
  omega

theorem active (yes : keep k e = true) : relevant e = true ∧ k ∈ e.touched := by
  rw [positive] at yes
  cases e <;> simp [paid,received,relevant,LedgerEvent.touched] at yes ⊢
  all_goals split at yes <;> simp_all
  all_goals split at yes <;> simp_all

theorem kinds (yes : keep k e = true) :
    (∃ q, 0 < q ∧ delta k e = ⟨q,0⟩) ∨
    (∃ q, 0 < q ∧ delta k e = ⟨0,q⟩) ∨
    (∃ q, 0 < q ∧ e = .move k k q ∧ delta k e = ⟨q,q⟩) := by
  rw [positive] at yes
  cases e <;> simp [delta,paid,received] at yes ⊢
  all_goals repeat' first | split at yes | split
  all_goals simp_all

theorem append (k : AssetKey) (as bs : List LedgerEvent) :
    project k (as ++ bs) = project k as ++ project k bs := by
  simp [project]

theorem skip (h : keep k e = false) : project k (e :: es) = project k es := by
  simp [project,h]

theorem take (h : keep k e = true) : project k (e :: es) = delta k e :: project k es := by
  simp [project,h]

theorem filtered (k : AssetKey) (es : List LedgerEvent) :
    project k (es.filter relevant) = project k es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases live : keep k e with
    | true => rw [List.filter_cons,ite_eq_left (active live).1,take live,take live,ih]
    | false =>
      rw [List.filter_cons,skip live]
      split
      · rw [skip live,ih]
      · exact ih

theorem movements (d : Settings n) (b : Plan n) (os : List Record) :
    project (key d b) (events os) = NativeFundingPrivacy.movements d b os := by
  unfold NativeFundingPrivacy.movements
  rw [List.filter_map]
  rfl

theorem amounts (k : AssetKey) (es : List LedgerEvent) :
    total id (project k es) = total (delta k) es ∧
    FundingPlan.paid id (project k es) = volume (paid k) es ∧
    FundingPlan.received id (project k es) = volume (received k) es := by
  induction es with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨t,p,r⟩ := ih
    cases live : keep k e with
    | true =>
      rw [take live]
      simp only [FundingPlan.paid,FundingPlan.received,volume] at *
      simp only [total,List.map_cons,List.sum_cons,t,p,r]
      exact ⟨rfl,rfl,rfl⟩
    | false =>
      have zero : delta k e = empty := by simpa [keep] using live
      have z : paid k e = 0 ∧ received k e = 0 := Flow.mk.inj zero
      rw [skip live,t,p,r,total,zero]
      simp [FundingPlan.join,empty,volume,z]

theorem row : (project k es)[i]? = some x ↔
    ∃ pre e post, RetainedEvent.At (keep k) es i pre e post ∧ delta k e = x := by
  rw [project,List.getElem?_map]
  constructor
  · intro hit
    obtain ⟨e,found,eq⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨l,r,whereAt⟩ := RetainedEvent.locate.mp found
    exact ⟨l,e,r,whereAt,eq⟩
  · rintro ⟨pre,e,post,hit,rfl⟩
    rw [hit.lookup]; rfl

theorem rank (hit : RetainedEvent.At (keep k) es i pre e post) :
    (project k pre).length = i := by simp only [project,List.length_map,hit.rank]

theorem split (hit : RetainedEvent.At (keep k) es i pre e post) :
    project k es = project k pre ++ delta k e :: project k post :=
  by rw [hit.cut,append,take hit.live]

theorem before (cut : es = pre ++ post) :
    (project k es).take (project k pre).length = project k pre := by
  rw [cut,append,List.take_left]

theorem boundary (bound : i ≤ (project k es).length) :
    ∃ pre post, es = pre ++ post ∧ (project k pre).length = i := by
  rcases Nat.eq_or_lt_of_le bound with eq | lt
  · exact ⟨es,[],(List.append_nil es).symm,eq.symm⟩
  have hit := List.getElem?_eq_getElem lt
  obtain ⟨l,x,r,atRow,_⟩ := row.mp hit
  exact ⟨l,x :: r,atRow.cut,rank atRow⟩

theorem total_cell (d : Settings n) (b : Plan n) (es : List LedgerEvent) :
    total id (project (key d b) es) = total (NativeFundingPeak.flow d.layout (cell b)) es :=
  (amounts _ es).1

end SoraSwap.NativeWalletMovements
