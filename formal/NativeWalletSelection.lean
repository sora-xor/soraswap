/- SPDX-License-Identifier: Apache-2.0 -/
import NativeWalletMovements
import SoraSwap.WalletRows

/-!
A retained statement for one local wallet. Restrict the projection to an
unambiguous protected balance with the selected public key. This checks
the selection against an enrolled plan. It does not authenticate a reader.
-/
namespace SoraSwap.NativeWalletSelection
open NativeWalletMovements (keep delta project)
open NativeOperationReadings (stream events_cons)
open NativeSeries (Settings)
open NativeCompact (Record)
open NativePortfolio (Plan key)
open NativePortfolioProof (events)
open SigningBoundary (Seed)
open Iroha (AssetKey LedgerEvent)
open FundingPlan (Flow)

structure Target where
  balance : AssetKey
  publicKey : Seed

variable {n : Nat}

def target (d : Settings n) (b : Plan n) : Target := ⟨key d b,b.wallet.key⟩

def matching (d : Settings n) (plans : List (Plan n)) (t : Target) :=
  plans.filter fun a => decide (key d a = t.balance)

def select (d : Settings n) (plans : List (Plan n)) (t : Target) : Option (Plan n) :=
  match matching d plans t with
  | [b] =>
    if d.protect t.balance.account ∧ t.balance.account = NativeOwnerRules.owner d.encoding t.publicKey ∧
       b.wallet.key = t.publicKey then some b else none
  | _ => none

/-- Build the local rows directly without consulting the opening snapshot
    or constructing one concatenated stream for all intervals. -/
def add (k : AssetKey) (e : LedgerEvent) (tail : List Flow) :=
  if keep k e then delta k e :: tail else tail

def rows (k : AssetKey) (os : List Record) :=
  os.foldr (fun o tail => (stream o).foldr (add k) tail) []

def view (d : Settings n) (plans : List (Plan n)) (t : Target)
    (result : Option (List Record)) : Option (List Flow) := do
  let _ ← select d plans t
  let os ← result
  pure (rows t.balance os)

variable {d : Settings n} {plans : List (Plan n)} {t : Target} {b : Plan n}
  {result : Option (List Record)} {ys : List Flow} {os : List Record} {k : AssetKey}

theorem selection : select d plans t = some b ↔
    matching d plans t = [b] ∧ d.protect t.balance.account = true ∧
    t.balance.account = NativeOwnerRules.owner d.encoding t.publicKey ∧ b.wallet.key = t.publicKey := by
  cases eq : matching d plans t with
  | nil => simp [select,eq]
  | cons a rest =>
    cases rest with
    | cons => simp [select,eq]
    | nil =>
      simp only [select,eq]
      split
      · rename_i ok
        simp only [Option.some.injEq,List.cons.injEq,and_true]
        exact ⟨fun h => h ▸ And.intro rfl ok, fun h => h.1⟩
      · rename_i bad
        simp only [reduceCtorEq,List.cons.injEq,and_true,false_iff]
        rintro ⟨rfl,good⟩
        exact bad good

theorem selected (hit : select d plans t = some b) :
    b ∈ plans ∧ key d b = t.balance ∧ b.wallet.key = t.publicKey ∧
      d.protect t.balance.account = true ∧
      t.balance.account = NativeOwnerRules.owner d.encoding t.publicKey ∧
      ∀ c ∈ plans, key d c = t.balance → c = b := by
  obtain ⟨one,guarded,owner,pk⟩ := selection.mp hit
  have included : b ∈ matching d plans t := by rw [one]; exact List.mem_cons_self
  obtain ⟨listed,eq⟩ := List.mem_filter.mp included
  refine ⟨listed,of_decide_eq_true eq,pk,guarded,owner,?_⟩
  intro c mem same
  have inside : c ∈ matching d plans t := List.mem_filter.mpr ⟨mem,decide_eq_true same⟩
  rw [one] at inside
  exact List.mem_singleton.mp inside

theorem covered (ok : NativeDebitCover.covered d.protect (plans.map (key d)) (events os) = true)
    (mem : b ∈ plans) (owner : (key d b).account = NativeOwnerRules.owner d.encoding b.wallet.key) :
    select d plans (target d b) = some b := by
  obtain ⟨nd,guarded,_⟩ := NativeDebitCover.covered_iff.mp ok
  have member : key d b ∈ plans.map (key d) := List.mem_map.mpr ⟨b,mem,rfl⟩
  refine selection.mpr ⟨?_,guarded _ member,owner,rfl⟩
  have unique : ∀ a ∈ matching d plans (target d b), a = b := by
    intro a hit
    obtain ⟨listed,eq⟩ := List.mem_filter.mp hit
    exact NativePortfolioProof.injective nd listed mem (of_decide_eq_true eq)
  have yes : b ∈ matching d plans (target d b) :=
    List.mem_filter.mpr ⟨mem,decide_eq_true rfl⟩
  have clean : (matching d plans (target d b)).Nodup := by
    have nd' : plans.Nodup := List.Pairwise.of_map (key d) (fun _ _ diff eq => diff (congrArg (key d) eq)) nd
    exact nd'.filter _
  cases eq : matching d plans (target d b) with
  | nil => rw [eq] at yes; contradiction
  | cons a rest =>
    rw [eq] at clean unique
    have h := unique a List.mem_cons_self
    subst a
    cases rest with
    | nil => rfl
    | cons c more =>
      have same := unique c (.tail _ List.mem_cons_self)
      subst c
      exact False.elim ((List.nodup_cons.mp clean).1 List.mem_cons_self)

theorem fold (k : AssetKey) (es : List LedgerEvent) (tail : List Flow) :
    es.foldr (add k) tail = project k es ++ tail := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases h : keep k e <;> simp [add,h,ih,project]

theorem projected (k : AssetKey) (os : List Record) : rows k os = project k (events os) := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rw [events_cons,NativeWalletMovements.append,← ih]
    exact fold k _ _

theorem present : view d plans t result = some ys ↔
    ∃ b os, select d plans t = some b ∧ result = some os ∧ project t.balance (events os) = ys := by
  cases picked : select d plans t <;> cases result <;> simp [view,picked,projected]

theorem withheld : view d plans t result = none ↔ select d plans t = none ∨ result = none := by
  cases picked : select d plans t <;> cases result <;> simp [view,picked]

theorem result_of (pick : select d plans t = some b) :
    view d plans t (some os) = some (project (key d b) (events os)) :=
  present.mpr ⟨b,os,pick,rfl,by rw [(selected pick).2.1]⟩

end SoraSwap.NativeWalletSelection
