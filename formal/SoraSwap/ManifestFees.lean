/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SigningFiles

/-!
FeeQuoteResponse::validate_for_draft specialized to the initial
authority-paid manifest transaction with no gas bound. IDs use faithful
equality. Amounts are in a common exact unit per asset. Quote admission
on the server and enforcement of the signed limits are separate.
-/
namespace SoraSwap.ManifestFees

open SigningFiles (Bytes)

inductive Kind where
  | nexus | pipelineGas
  deriving DecidableEq

structure Charge where
  kind : Kind
  asset : Bytes
  amount : Nat
  deriving DecidableEq

structure Intent where
  sponsor : Option (Bytes × Nat)
  gas : Option Nat
  limits : List Charge
  deriving DecidableEq

inductive Debit where
  | account (id : Bytes)
  | program (id : Bytes)
  deriving DecidableEq

structure Quote where
  intent : Intent
  nextHeight : Nat
  components : List Charge
  capacities : List Bytes
  source : Debit
  revision : Option Nat

def draft : Intent := ⟨none,none,[]⟩

def ordered : Option Kind → List Charge → Bool
  | _, [] => true
  | previous, x :: xs =>
    x.amount != 0 &&
      (previous.isNone || (previous == some .nexus && x.kind == .pipelineGas)) &&
      ordered (some x.kind) xs

def matchesLimits (cs ls : List Charge) :=
  cs.length == ls.length && (cs.zip ls).all fun (c,l) =>
    c.kind == l.kind && c.asset == l.asset && c.amount == l.amount

def validate (authority : Bytes) (q : Quote) :=
  q.intent.sponsor == draft.sponsor && q.intent.gas == draft.gas &&
  ordered none q.intent.limits && q.nextHeight != 0 &&
  matchesLimits q.components q.intent.limits &&
  q.source == .account authority && q.revision.isNone && q.capacities.isEmpty

def Canonical (xs : List Charge) :=
  (∀ x ∈ xs, 0 < x.amount) ∧
  xs.Pairwise (fun x y => x.kind = .nexus ∧ y.kind = .pipelineGas)

def Authorized (authority : Bytes) (q : Quote) :=
  q.intent = { draft with limits := q.components } ∧ Canonical q.components ∧
  0 < q.nextHeight ∧ q.source = .account authority ∧ q.revision = none ∧ q.capacities = []

variable {xs ys : List Charge} {authority : Bytes} {q : Quote}

theorem match_iff : matchesLimits xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [matchesLimits]
  | cons x xs ih =>
    cases ys with
    | nil => simp [matchesLimits]
    | cons y ys =>
      cases x
      cases y
      simp [matchesLimits] at ih ⊢
      grind

theorem order_iff (prev : Option Kind) :
    ordered prev xs = true ↔ Canonical xs ∧
      ∀ k, prev = some k → ∀ x ∈ xs, k = .nexus ∧ x.kind = .pipelineGas := by
  induction xs generalizing prev with
  | nil => simp [ordered,Canonical]
  | cons x xs ih =>
    rw [ordered,Bool.and_eq_true,ih]
    cases prev <;>
      simp [Canonical,List.pairwise_cons] <;> grind [Kind]

theorem exact : validate authority q = true ↔ Authorized authority q := by
  obtain ⟨⟨sp,gas,ls⟩,h,cs,cap,d,r⟩ := q
  simp [validate,draft,order_iff,match_iff,Authorized]
  grind

theorem shape (canonical : Canonical xs) :
    xs = [] ∨ (∃ x, xs = [x]) ∨
    ∃ x y, xs = [x,y] ∧ x.kind = .nexus ∧ y.kind = .pipelineGas := by
  match xs with
  | [] => exact .inl rfl
  | [x] => exact .inr (.inl ⟨x,rfl⟩)
  | [x,y] =>
    exact .inr (.inr ⟨x,y,rfl,(List.pairwise_cons.mp canonical.2).1 y (by simp)⟩)
  | a :: b :: c :: tail =>
    obtain ⟨h,t⟩ := List.pairwise_cons.mp canonical.2
    have gas := (h b List.mem_cons_self).2
    have nexus := ((List.pairwise_cons.mp t).1 c List.mem_cons_self).1
    rw [gas] at nexus
    contradiction

theorem unique (ok : validate authority q = true) {a b : Charge}
    (left : a ∈ q.intent.limits) (right : b ∈ q.intent.limits) (same : a.kind = b.kind) :
    a = b ∧ 0 < a.amount := by
  obtain ⟨intent,ordered,_⟩ := exact.mp ok
  rw [intent] at left right
  change a ∈ q.components at left
  change b ∈ q.components at right
  refine ⟨?_,ordered.1 a left⟩
  rcases shape ordered with empty | ⟨x,single⟩ | ⟨x,y,pair,h,t⟩ <;> grind

def total (asset : Bytes) : List Charge → Nat
  | [] => 0
  | x :: rest => (if x.asset = asset then x.amount else 0) + total asset rest

/-- One realized amount per signed component. A zero consumes no funds. -/
inductive Within : List Charge → List Charge → Prop where
  | nil : Within [] []
  | cons {k a n m paid limits} : n ≤ m → Within paid limits →
      Within (⟨k,a,n⟩ :: paid) (⟨k,a,m⟩ :: limits)

theorem total_le (asset : Bytes) (ok : Within xs ys) : total asset xs ≤ total asset ys := by
  induction ok with
  | nil => exact Nat.le_refl _
  | cons le _ ih => simp only [total]; split <;> omega

theorem ceiling (ok : validate authority q = true)
    (charged : Within xs q.intent.limits) (asset : Bytes) :
    total asset xs ≤ total asset q.components := by
  rw [(exact.mp ok).1] at charged
  exact total_le asset charged

/-- The draft permits replacement of all limits. Validation alone does
    not give the publisher a user-specified upper bound. -/
theorem arbitrary_limit (authority asset : Bytes) (n : Nat) :
    ∃ q, validate authority q = true ∧ total asset q.intent.limits > n := by
  let limits := [Charge.mk .nexus asset (n + 1)]
  refine ⟨⟨{ draft with limits },1,limits,[],.account authority,none⟩,exact.mpr ?_,?_⟩
  · simp [Authorized,Canonical,limits]
  · simp [total,limits]

end SoraSwap.ManifestFees
