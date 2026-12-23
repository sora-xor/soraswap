/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetClaims

/-! Match the ordered postcondition locations of each function to all its
    reported return groups. Location identifiers are source ordinals scoped
    by the qualified name. Group boundaries are determined by the declaration
    width. The report and the source extractor supply the two lists. This
    checks their correspondence, not the feasibility of the modeled paths. -/
namespace SoraSwap.AssetClauses
open AssetAccess
open AssetTrace (Mapped kind)
open SignedHistory (Call log)

structure Row where
  name : String
  declared : List Nat
  proved : List Nat

def Row.paths (r : Row) := r.proved.length / r.declared.length

def covers (counts : AssetClaims.Counts) (rows : List Row) : Bool :=
  counts.all fun (name, n) =>
    n == 0 || rows.any fun r =>
      r.name == name && r.proved.length == n && 0 < r.declared.length &&
      0 < r.paths && r.proved == (List.replicate r.paths r.declared).flatten

/-- Every return group has all the slots of the declaration, in order. -/
structure Complete (r : Row) : Prop where
  width : 0 < r.declared.length
  positive : 0 < r.paths
  ordered : r.proved = (List.replicate r.paths r.declared).flatten
  size : r.proved.length = r.paths * r.declared.length
  slot : ∀ group, group < r.paths → ∀ j, (hj : j < r.declared.length) →
    r.proved[group * r.declared.length + j]? = some r.declared[j]

private theorem repeated_slot (xs : List Nat) (groups i j : Nat)
    (hi : i < groups) (hj : j < xs.length) :
    (List.replicate groups xs).flatten[i * xs.length + j]? = some xs[j] := by
  induction groups generalizing i with
  | zero => omega
  | succ groups ih =>
    rw [List.replicate_succ, List.flatten_cons]
    cases i with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_add, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
    | succ i =>
      rw [Nat.succ_mul, List.getElem?_append_right (by omega),
        show i * xs.length + xs.length + j - xs.length = i * xs.length + j by omega]
      exact ih i (by omega)

/-- Conversely, no extra reported slot can hide between groups or at the end.
    Each index belongs to precisely the indicated group and source slot. -/
theorem Complete.index {r : Row} (ok : Complete r) {i : Nat} (hi : i < r.proved.length) :
    i / r.declared.length < r.paths ∧
    r.proved[i] = r.declared[i % r.declared.length]'(Nat.mod_lt i ok.width) ∧
    ∀ group j, j < r.declared.length → group * r.declared.length + j = i →
      i / r.declared.length = group ∧ i % r.declared.length = j := by
  have inside := (Nat.div_lt_iff_lt_mul ok.width).mpr (ok.size ▸ hi)
  refine ⟨inside, ?_, ?_⟩
  · have same := ok.slot _ inside _ (Nat.mod_lt i ok.width)
    rw [Nat.div_add_mod', List.getElem?_eq_getElem hi] at same
    exact Option.some.inj same
  · intro group j limit eq
    exact (Nat.div_mod_unique ok.width).mpr ⟨by rw [Nat.add_comm, Nat.mul_comm]; exact eq, limit⟩

theorem covered {counts : AssetClaims.Counts} {rows : List Row}
    (complete : covers counts rows = true) {name : String} {n : Nat}
    (member : (name, n) ∈ counts) (positive : 0 < n) :
    ∃ r ∈ rows, r.name = name ∧ r.proved.length = n ∧ Complete r := by
  have row := List.all_eq_true.mp complete _ member
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at row
  obtain ⟨r, found, ⟨⟨⟨same, len⟩, width⟩, paths⟩, order⟩ := row.resolve_left (by omega)
  refine ⟨r, found, same, len, width, paths, order, ?_, ?_⟩
  · rw [order, List.length_flatten, List.map_replicate, List.sum_replicate_nat]
  · intro group hi j hj
    rw [order]
    exact repeated_slot _ _ _ _ hi hj

def HasRow (rows : List Row) (name : String) : Prop :=
  ∃ r ∈ rows, r.name = name ∧ Complete r

/-- Retain the admission at this split, including when other log rows have
    identical amounts and tags. Only possible dispatches for this operation
    need a complete asset row. -/
def Journal (bundle : List Entry) (rows : List Row) : Prop :=
  ∀ {n : Nat} (s : Ledger.State n) (xs : List (Call n)),
    Mapped bundle (xs.map Call.inv) →
    ∀ before row after, log s xs = before ++ row :: after →
      AssetReplay.AdmittedAt s xs before row after ∧ HasRow rows row.entry.name ∧
      ∀ target, AssetClaims.Dispatch row.entry.plan target (kind row.op.action) → HasRow rows target

theorem journal {bundle : List Entry} {counts : AssetClaims.Counts} {rows : List Row}
    (claims : AssetClaims.Journal bundle counts) (complete : covers counts rows = true) :
    Journal bundle rows := by
  have lift (name : String) (proof : ∃ k, (name, k) ∈ counts ∧ 0 < k) : HasRow rows name := by
    obtain ⟨_, member, positive⟩ := proof
    obtain ⟨r, found, same, _, ok⟩ := covered complete member positive
    exact ⟨r, found, same, ok⟩
  intro n s xs mapped before row after split
  obtain ⟨admitted, own, dispatch⟩ := claims s xs mapped before row after split
  exact ⟨admitted, lift _ own, fun target path => lift _ (dispatch target path)⟩

/-- The middle three controls agree with their own positive reported counts.
    Order, truncation and duplication must still be detected. -/
theorem controls :
    let ok := fun (n : Nat) (proofs : List Nat) =>
      covers [("pool.pay", n)] [⟨"pool.pay", [3, 8, 12], proofs⟩]
    ok 6 [3, 8, 12, 3, 8, 12] = true ∧
    ok 6 [3, 8, 12, 8, 3, 12] = false ∧
    ok 5 [3, 8, 12, 3, 8] = false ∧
    ok 6 [3, 8, 12, 3, 8, 8] = false ∧
    ok 6 [3, 8, 12] = false ∧
    covers [("pool.pay", 1)] [⟨"pool.pay", [], [3]⟩] = false := by decide +kernel

end SoraSwap.AssetClauses
