/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeVaultShared

/-!
Registration order supplies a decreasing rank even when one vault
accepts another's shares as backing. The rank is proof data. Underlying
asset counts and the inverse share table are contract storage.
-/
namespace SoraSwap.CodeVaultRegistry
open Vault (Config)
open CodeVaultDirectory (Respects)
open Ledger (Asset)

variable {n v : Nat}

structure Terms (n : Nat) where
  underlying : Asset
  share : Asset
  custody : Fin n
  owner : Fin n
  strategy : Int
  asynchronous : Int

structure Registry (n v : Nat) where
  entry : Fin v → Option (Terms n)
  shares : Asset → Option (Fin v)
  count : Asset → Nat
  rank : Fin v → Nat
  next : Nat

def empty : Registry n v :=
  ⟨fun _ => none,fun _ => none,fun _ => 0,fun _ => 0,1⟩

def allowed (s : Registry n v) (i : Fin v) (t : Terms n) : Prop :=
  (s.entry i).isNone ∧ 0 ≤ t.strategy ∧ (t.asynchronous = 0 ∨ t.asynchronous = 1) ∧
  s.shares t.share = none ∧ t.share ≠ t.underlying ∧ s.count t.share = 0

instance (s : Registry n v) (i : Fin v) (t : Terms n) : Decidable (allowed s i t) := by
  unfold allowed
  infer_instance

def insert (s : Registry n v) (i : Fin v) (t : Terms n) : Registry n v :=
  ⟨fun j => if j = i then some t else s.entry j,
   fun coin => if coin = t.share then some i else s.shares coin,
   fun coin => if coin = t.underlying then s.count coin + 1 else s.count coin,
   fun j => if j = i then s.next else s.rank j,s.next+1⟩

def register (s : Registry n v) (i : Fin v) (t : Terms n) : Option (Registry n v) :=
  if allowed s i t then some (insert s i t) else none

structure Valid (s : Registry n v) : Prop where
  parameters : ∀ i t, s.entry i = some t → 0 ≤ t.strategy ∧
    (t.asynchronous = 0 ∨ t.asynchronous = 1) ∧ t.underlying ≠ t.share
  inverse : ∀ i t, s.entry i = some t → s.shares t.share = some i
  backed : ∀ i t, s.entry i = some t → 0 < s.count t.underlying
  bound : ∀ i t, s.entry i = some t → s.rank i < s.next
  order : ∀ i j t u, s.entry i = some t → s.entry j = some u →
    t.underlying = u.share → s.rank j < s.rank i

theorem initial : Valid (empty (n := n) (v := v)) := by
  constructor <;> simp [empty]

variable {s f : Registry n v} {i j : Fin v} {t u : Terms n}

theorem accepted : register s i t = some f ↔ allowed s i t ∧ f = insert s i t := by
  unfold register
  split <;> simp_all [eq_comm]

theorem unchanged (run : register s i t = some f) (row : s.entry j = some u) :
    f.entry j = some u ∧ f.rank j = s.rank j := by
  obtain ⟨ok,rfl⟩ := accepted.mp run
  have diff : j ≠ i := by
    intro h
    have free := ok.1
    simp [← h,row] at free
  simp [insert,diff,row]

theorem preserves (old : Valid s) (run : register s i t = some f) : Valid f := by
  obtain ⟨⟨_,strategy,mode,free,distinct,unused⟩,rfl⟩ := accepted.mp run
  have novel (j u) (row : s.entry j = some u) : u.underlying ≠ t.share := by
    have pos := old.backed j u row
    intro eq
    rw [eq,unused] at pos
    omega
  have fresh (j u) (row : s.entry j = some u) : u.share ≠ t.share := by
    have found := old.inverse j u row
    intro eq
    rw [eq,free] at found
    contradiction
  constructor
  · intro j u row
    by_cases h : j = i
    · simp [insert,h] at row
      subst u
      exact ⟨strategy,mode,Ne.symm distinct⟩
    · exact old.parameters j u (by simpa [insert,h] using row)
  · intro j u row
    by_cases h : j = i
    · simp [insert,h] at row
      subst u
      simp [insert,h]
    · simp [insert,h] at row
      simp [insert,fresh j u row,old.inverse j u row]
  · intro j u row
    by_cases h : j = i
    · simp [insert,h] at row
      subst u
      simp [insert]
    · simp [insert,h] at row
      have pos := old.backed j u row
      simp only [insert]
      split <;> omega
  · intro j u row
    by_cases h : j = i
    · simp [insert,h]
    · simp [insert,h] at row
      simpa [insert,h] using Nat.lt_succ_of_lt (old.bound j u row)
  · intro j k u w row other edge
    by_cases h : j = i <;> by_cases e : k = i <;> simp [insert,h,e] at row other ⊢
    · subst u w
      exact (distinct edge.symm).elim
    · exact old.bound k w other
    · subst w
      exact (novel j u row edge).elim
    · exact old.order j k u w row other edge

inductive Chain (s : Registry n v) : Fin v → Fin v → Prop where
  | edge {i j : Fin v} {t u : Terms n} (src : s.entry i = some t) (dst : s.entry j = some u)
      (same : t.underlying = u.share) : Chain s i j
  | join {i j k : Fin v} (left : Chain s i j) (right : Chain s j k) : Chain s i k

theorem decreasing (valid : Valid s) (path : Chain s i j) : s.rank j < s.rank i := by
  induction path with
  | edge src dst same => exact valid.order _ _ _ _ src dst same
  | join _ _ left right => exact Nat.lt_trans right left

theorem acyclic (valid : Valid s) (i : Fin v) : ¬ Chain s i i :=
  fun path => Nat.lt_irrefl _ (decreasing valid path)

theorem unique (valid : Valid s) (left : s.entry i = some t) (right : s.entry j = some u)
    (same : t.share = u.share) : i = j := by
  have l := valid.inverse i t left
  rw [same,valid.inverse j u right] at l
  exact (Option.some.inj l).symm

def matchesConfig (t : Terms n) (c : Config n) :=
  t.underlying = c.underlying ∧ t.share = c.share ∧ t.custody = c.custody ∧
  t.owner = c.owner ∧ (t.asynchronous = 1 ↔ c.asynchronous = true)

/-- Separate registration facts from the host policy on custody debits. -/
theorem respects {m : Nat} {cfg : Fin v → Config n} (valid : Valid s)
    (assigned : ∀ k, ∃ t, s.entry k = some t ∧ matchesConfig t (cfg k))
    (different : j ≠ i) (a : Fin n) (op : VaultExecution.Call m)
    (external : (cfg j).custody ≠ a)
    (separate : (cfg j).underlying = (cfg i).underlying → (cfg j).custody ≠ (cfg i).custody) :
    Respects (cfg i) (cfg j) a op := by
  obtain ⟨u,left,hu⟩ := assigned j
  obtain ⟨t,right,ht⟩ := assigned i
  have distinct : (cfg j).share ≠ (cfg i).share := by
    intro eq
    exact different (unique valid left right (hu.2.1.trans (eq.trans ht.2.1.symm)))
  cases op with
  | claim => exact separate
  | _ => exact ⟨distinct,fun _ => external⟩

inductive Reachable : Registry n v → Prop where
  | initial : Reachable empty
  | next {before after : Registry n v} {id : Fin v} {terms : Terms n}
      (prior : Reachable before) (admitted : register before id terms = some after) : Reachable after

theorem Reachable.valid (prior : Reachable s) : Valid s := by
  induction prior with
  | initial => exact CodeVaultRegistry.initial
  | next _ admitted old => exact preserves old admitted

theorem no_cycles (prior : Reachable s) (i : Fin v) : ¬ Chain s i i :=
  acyclic prior.valid i

theorem invariant {m : Nat} {cfg : Fin v → Config n}
    {d : CodeVaultDirectory.Directory n m v} {op : VaultExecution.Call m}
    {g : CodePolicy.Loaded} {z : CodeVaultSelect.Encoding}
    {a : Fin n} {auth : Ledger.Admit n}
    (prior : Reachable s)
    (assigned : ∀ k, ∃ t, s.entry k = some t ∧ matchesConfig t (cfg k))
    (ok : CodeVaultImage.Checked g)
    (layout : CodeVaultSelect.Accurate z (cfg (CodeVaultShared.target d i op))
      (CodeVaultDirectory.project d (CodeVaultShared.target d i op)))
    (index : CodeVaultDirectory.Valid d)
    (funded : ∀ k, VaultRelease.Valid (cfg k) (CodeVaultDirectory.project d k))
    (external : ∀ k, k ≠ CodeVaultShared.target d i op → (cfg k).custody ≠ a)
    (separate : ∀ k l, k ≠ l → (cfg k).underlying = (cfg l).underlying →
      (cfg k).custody ≠ (cfg l).custody) :
    let out := CodeVaultShared.commit g.file z cfg auth d i a op
    CodeVaultDirectory.Valid out ∧
    ∀ k, VaultRelease.Valid (cfg k) (CodeVaultDirectory.project out k) :=
  CodeVaultShared.invariant ok layout index funded fun j diff =>
    respects prior.valid assigned diff a op (external j diff) (separate j _ diff)

end SoraSwap.CodeVaultRegistry
