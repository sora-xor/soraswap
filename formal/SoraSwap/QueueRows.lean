/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueCache
import SoraSwap.SponsorCapacity

/-! The transaction identifier is the ordinal of the outer entrypoint
hash in a stable order. A balance slot denotes a fixed account and
scope. Revision numbers are absent from the resource identity. -/
namespace SoraSwap.QueueRows

open SigningFiles (Bytes)
open SponsorCapacity (Window)
open QueueCache (mark)

inductive Resource where
  | authority (asset : Bytes) (slot : Nat)
  | vault (program asset : Bytes)
  | window (program asset : Bytes) (key : Window)
  | lease (id : Bytes)
  deriving DecidableEq

abbrev Hold := List (Resource × Nat)
abbrev Rows := List (Nat × Hold)

def make (keys : List Resource) (f : Resource → Nat) : Hold :=
  keys.eraseDups.map fun k => (k,f k)

def keys (h : Hold) := h.map Prod.fst

def cost (h : Hold) (k : Resource) := (h.lookup k).getD 0

def ids (xs : Rows) := xs.map Prod.fst

def erase (i : Nat) (xs : Rows) := xs.filter fun x => i != x.1

def ordered (xs : Rows) := xs.mergeSort fun a b => decide (a.1 ≤ b.1)

def amounts (xs : Rows) (k : Resource) := (ordered xs).filterMap fun x => x.2.lookup k

def total (xs : Rows) (k : Resource) := (amounts xs k).sum

def count (xs : Rows) (k : Resource) := ((amounts xs k).map mark).sum

variable {h : Hold} {i : Nat} {xs ys : Rows} {k : Resource}

theorem contains (ks : List Resource) (f : Resource → Nat) :
    k ∈ keys (make ks f) ↔ k ∈ ks := by
  simp [keys,make]

theorem read (ks : List Resource) (f : Resource → Nat) :
    cost (make ks f) k = if k ∈ ks then f k else 0 := by
  have aux (rs : List Resource) :
      ((rs.map fun a => (a,f a)).lookup k).getD 0 = if k ∈ rs then f k else 0 := by
    induction rs with
    | nil => simp
    | cons a rs ih =>
      by_cases same : k = a
      · simp [same]
      · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr same,ih,same]
  simp [cost,make,aux]

theorem absent (away : k ∉ keys h) : cost h k = 0 := by
  have eq : h.lookup k = none := by
    rw [List.lookup_eq_none_iff]
    intro x mem
    exact bne_iff_ne.mpr (fun e => away (List.mem_map.mpr ⟨x,mem,e.symm⟩))
  simp [cost,eq]

theorem sorted (xs : Rows) : (ordered xs).Pairwise (fun a b => a.1 ≤ b.1) := by
  simpa [ordered] using List.pairwise_mergeSort
    (le := fun a b : Nat × Hold => decide (a.1 ≤ b.1))
    (by intros; simp_all; omega) (by intros; simp; omega) xs

theorem sum_perm {a b : List Nat} (perm : a.Perm b) : a.sum = b.sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ h t => exact h.trans t

theorem movement (perm : xs.Perm ((i,h) :: ys)) (k : Resource) :
    total xs k = total ys k + cost h k ∧
    count xs k = count ys k + mark (cost h k) := by
  have sortedPerm : (ordered xs).Perm ((i,h) :: ordered ys) :=
    (List.mergeSort_perm ..).trans (perm.trans (.cons _ (List.mergeSort_perm ..).symm))
  have mem := sortedPerm.filterMap fun x => x.2.lookup k
  have a := sum_perm mem
  have b := sum_perm (mem.map mark)
  unfold total count amounts cost
  rw [a,b]
  cases result : h.lookup k <;> simp [result,mark,Nat.add_comm]

theorem vacant (zero : count xs k = 0) : total xs k = 0 := by
  unfold count at zero
  unfold total
  generalize amounts xs k = ns at *
  induction ns with
  | nil => rfl
  | cons y ys ih =>
    simp [mark] at zero
    simp [ih zero.2]; grind

theorem erased (i : Nat) (xs : Rows) : i ∉ ids (erase i xs) := by
  simp [ids,erase]

theorem untouched (gone : i ∉ ids xs) : erase i xs = xs := by
  apply List.filter_eq_self.mpr
  intro x mem
  exact bne_iff_ne.mpr (fun e => gone (List.mem_map.mpr ⟨x,mem,e.symm⟩))

theorem miss : xs.lookup i = none ↔ i ∉ ids xs := by
  rw [List.lookup_eq_none_iff]
  simp [ids]; grind

theorem found (unique : (ids xs).Nodup) (read : xs.lookup i = some h) :
    xs.Perm ((i,h) :: erase i xs) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨j,v⟩ := x
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    by_cases same : i = j
    · subst j
      simp at read
      subst v
      rw [erase,List.filter_cons]
      simp only [bne_self_eq_false,ite_false,Bool.false_eq_true]
      rw [show xs.filter (fun x => i != x.1) = xs from untouched fresh]
    · have smaller : xs.lookup i = some h := by
        simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr same] using read
      have step := ih tail smaller
      rw [show erase i ((j,v) :: xs) = (j,v) :: erase i xs by simp [erase,same]]
      exact (step.cons _).trans (.swap ..)

theorem unique_after (unique : (ids xs).Nodup) (i : Nat) :
    (ids (erase i xs)).Nodup :=
  (List.filter_sublist.map Prod.fst).nodup unique

end SoraSwap.QueueRows
