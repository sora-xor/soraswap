/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetReplay
import SoraSwap.ComparedAssets

/-! Each public caller on the way to a principal write needs its own
    postcondition, even when the caller delegates the entire operation.
    The input counts come from checked Kotodama source certificates.
    This checks where claims exist. Their content is pinned separately. -/

namespace SoraSwap.AssetClaims
open AssetAccess

abbrev Counts := List (String × Nat)

def present (counts : Counts) (name : String) : Bool :=
  counts.any fun row => row.1 == name && 0 < row.2

theorem present_iff {counts : Counts} {name : String} :
    present counts name = true ↔ ∃ n, (name, n) ∈ counts ∧ 0 < n := by
  simp [present]
  grind

/-- Only dispatches whose continuation can write require an asset claim.
    A read-only quote may occur beside a dispatch that moves funds. -/
inductive Dispatch : Plan → String → Op → Prop where
  | here {name p op} : Reach p op → Dispatch (.via name p) name op
  | deeper {name outer p op} : Dispatch p name op → Dispatch (.via outer p) name op
  | left {name a b op} : Dispatch a name op → Dispatch (.both a b) name op
  | right {name a b op} : Dispatch b name op → Dispatch (.both a b) name op

theorem Dispatch.imported {p : Plan} {target : String} {op : Op}
    (path : Dispatch p target op) : Imported p target := by
  induction path with
  | here _ => exact .direct _ _
  | deeper _ ih => exact .nested ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

def nested (counts : Counts) : Plan → Bool
  | .none | .write _ => true
  | .both a b => nested counts a && nested counts b
  | .via target p => p.check (fun _ => present counts target) && nested counts p

theorem nested_ok {counts : Counts} {p : Plan} {target : String} {op : Op}
    (path : Dispatch p target op) (ok : nested counts p = true) :
    ∃ n, (target, n) ∈ counts ∧ 0 < n := by
  induction path <;> simp only [nested, Bool.and_eq_true] at ok
  case here reach =>
    exact present_iff.mp ((Plan.check_iff _ _).mp ok.1 _ reach)
  case deeper _ ih => exact ih ok.2
  case left _ ih => exact ih ok.1
  case right _ ih => exact ih ok.2

def covers (bundle : List Entry) (counts : Counts) : Bool :=
  bundle.all fun e => e.plan.check (fun _ => present counts e.name) && nested counts e.plan

def Checked (bundle : List Entry) (counts : Counts) : Prop :=
  ∀ e ∈ bundle, ∀ op,
    (Reach e.plan op → ∃ n, (e.name, n) ∈ counts ∧ 0 < n) ∧
    (∀ target, Dispatch e.plan target op → ∃ n, (target, n) ∈ counts ∧ 0 < n)

theorem checked {bundle : List Entry} {counts : Counts}
    (ok : covers bundle counts = true) : Checked bundle counts := by
  intro e member op
  simp only [covers, List.all_eq_true, Bool.and_eq_true] at ok
  have row := ok e member
  exact ⟨fun hit => present_iff.mp ((Plan.check_iff _ _).mp row.1 op hit),
    fun _ path => nested_ok path row.2⟩

open SignedHistory (Call log)
open AssetTrace (Mapped kind)

/-- Relate the public claims to each committed occurrence, including equal
    payments repeated at different positions. The dispatches are all possible
    targets for this operation in the originating plan. -/
def Journal (bundle : List Entry) (counts : Counts) : Prop :=
  ∀ {n : Nat} (s : Ledger.State n) (xs : List (Call n)),
    Mapped bundle (xs.map Call.inv) →
    ∀ before row after, log s xs = before ++ row :: after →
      AssetReplay.AdmittedAt s xs before row after ∧
      (∃ k, (row.entry.name, k) ∈ counts ∧ 0 < k) ∧
      ∀ target, Dispatch row.entry.plan target (kind row.op.action) →
        ∃ k, (target, k) ∈ counts ∧ 0 < k

theorem journal {bundle : List Entry} {counts : Counts}
    (claims : Checked bundle counts) (replay : AssetReplay.Checked bundle) :
    Journal bundle counts := by
  intro n s xs mapped before row after split
  obtain ⟨_,admitted⟩ := (replay s xs mapped).2.2 before row after split
  refine ⟨admitted, ?_⟩
  obtain ⟨call,member,_,_,_,same,paid,_⟩ := admitted
  have witness := mapped call.inv (List.mem_map.mpr ⟨call,member,rfl⟩)
  have covered := claims _ witness.1 (kind row.op.action)
  rw [same]
  exact ⟨covered.1 (witness.2 _ paid), covered.2⟩

/-- At the same committed position, the admitted operation has a compared
    and permitted caller with its own postcondition. All static imports
    appear in the report and were compared, even read-only dependencies.
    Each possible dispatch for this operation also has a postcondition.
    The overapproximating plan does not identify the runtime destination. -/
def ComparedJournal (bundle : List Entry) (counts : Counts) (compared : List String)
    (reported : List (String × String)) : Prop :=
  ∀ {n : Nat} (s : Ledger.State n) (xs : List (Call n)),
    Mapped bundle (xs.map Call.inv) →
    ∀ before row after, log s xs = before ++ row :: after →
      AssetReplay.AdmittedAt s xs before row after ∧
      AssetTrace.Attributed bundle row.entry row.op ∧
      Reach row.entry.plan (kind row.op.action) ∧
      row.entry.name ∈ compared ∧
      (∃ k, (row.entry.name, k) ∈ counts ∧ 0 < k) ∧
      (∀ target, Imported row.entry.plan target →
        (row.entry.name, target) ∈ reported ∧ target ∈ compared) ∧
      ∀ target, Dispatch row.entry.plan target (kind row.op.action) →
        (row.entry.name, target) ∈ reported ∧ target ∈ compared ∧
        ∃ k, (target, k) ∈ counts ∧ 0 < k

theorem comparedJournal {bundle : List Entry} {counts : Counts} {compared : List String}
    {reported : List (String × String)}
    (claims : Journal bundle counts) (code : ComparedAssets.Checked bundle compared)
    (imports : importsAgree bundle reported = true) :
    ComparedJournal bundle counts compared reported := by
  intro n s xs mapped before row after split
  obtain ⟨admitted, own, nested⟩ := claims s xs mapped before row after split
  refine ⟨admitted, ?_⟩
  obtain ⟨call, member, _, _, _, same, paid, _⟩ := admitted
  have witness := mapped call.inv (List.mem_map.mpr ⟨call, member, rfl⟩)
  rw [← same] at witness
  have path := witness.2 row.op paid
  obtain ⟨root, mutates, role, dependencies, issuer⟩ := code _ witness.1 _ path
  have origin := (origins_iff (entries := bundle) (op := kind row.op.action) row.entry.name).mpr
    ⟨row.entry, witness.1, rfl, path⟩
  have covered (target : String) (dep : Imported row.entry.plan target) :
      (row.entry.name, target) ∈ reported ∧ target ∈ compared :=
    ⟨((importsAgree_iff reported).mp imports _ _).mpr ⟨row.entry, witness.1, rfl, dep⟩,
      dependencies target dep⟩
  refine ⟨⟨witness.1, mutates, origin, role, issuer⟩, path, root, own, covered, ?_⟩
  intro target dispatch
  obtain ⟨listed, checkedCode⟩ := covered target dispatch.imported
  exact ⟨listed, checkedCode, nested target dispatch⟩

theorem missing_middle :
    let plan := Plan.both (.via "quote" .none) (.via "router" (.via "pool" (.write .transfer)))
    let root : Entry := ⟨"hook", true, .assetOps, plan⟩
    let ends := [("hook", 1), ("pool", 2)]
    covers [root] ends = false ∧
    covers [root] (("router", 0) :: ends) = false ∧
    covers [root] (("router", 1) :: ends) = true := by decide +kernel

end SoraSwap.AssetClaims
