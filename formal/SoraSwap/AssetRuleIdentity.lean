/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetAlignment

/-!
A name determines an entire entry and rule for this generated table.
Prove uniqueness using adjacent comparisons in source inventory order.
No comparison of every pair of large syntax trees is needed.
-/
namespace SoraSwap.AssetRuleIdentity
open AssetPath (Rule Site)

def ordered : List String → Bool
  | x :: y :: xs => decide (x < y) && ordered (y :: xs)
  | _ => true

theorem increasing {xs : List String} (ok : ordered xs = true) : xs.Pairwise (· < ·) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [ordered,Bool.and_eq_true,decide_eq_true_eq] at ok
      have tail := ih ok.2
      refine List.pairwise_cons.mpr ⟨?_,tail⟩
      intro z mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact ok.1
      · exact Std.lt_trans ok.1 ((List.pairwise_cons.mp tail).1 _ later)

def name (r : Rule) := r.entry.name

def Unique (table : List Rule) := (table.map name).Nodup

variable {table : List Rule} {n : Nat} {x : AssetTrace.Invocation n}
  {first last : List (Ledger.Op n)} {o : Ledger.Op n}

theorem verified (ok : ordered (table.map name) = true) : Unique table :=
  (increasing ok).imp (S := Ne) (fun {_ b} lt eq => Std.lt_irrefl (a := b) (eq ▸ lt))

theorem Unique.identifies (unique : Unique table)
    (site : AssetPath.AtSite table x first o last) :
    ∀ r ∈ table, r.entry.name = x.entry.name → r.entry = x.entry := by
  obtain ⟨u,mem,here,_⟩ := site
  intro r seen eq
  have same : r = u := AssetABI.unique (key := name) unique seen mem
    (show r.entry.name = u.entry.name by rw [here,eq])
  exact same.symm ▸ here

/-- The exact site word is accepted by the rule for this invocation,
    including its admission role and entire expanded source plan. -/
theorem Unique.path {fs : List AssetBinding.Function} {ρ : AssetInstruction.Resolution n}
    {word : AssetIntent.Ticket → List Site} {t : AssetIntent.Ticket}
    (unique : Unique table) (site : AssetPath.AtSite table x first o last)
    (root : t.signature.root = x.entry.name)
    (loc : AssetAlignment.Located table fs ρ word t first o last) :
    ∃ r ∈ table, r.entry = x.entry ∧ AssetPath.Runs x.entry.name r.body (word t) ∧
      ∀ u ∈ table, u.entry.name = x.entry.name → u = r := by
  obtain ⟨r,mem,eq,path,_⟩ := loc
  have same := eq.trans root
  exact ⟨r,mem,unique.identifies site r mem same,by rw [← same]; exact path,
    fun _ seen nameEq => AssetABI.unique (key := name) unique seen mem (nameEq.trans same.symm)⟩

end SoraSwap.AssetRuleIdentity
