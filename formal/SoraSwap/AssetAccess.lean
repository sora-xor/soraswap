/- SPDX-License-Identifier: Apache-2.0 -/
import Std

/-!
A plan overapproximates the principal writes of a function. A branch in a
plan includes **both** subplans even for mutually exclusive control flow.
The source projection substitutes the callee's entire plan at each call.
Cross-contract dispatch also records the callee's fully qualified name,
including views whose plans contain no writes.
-/
namespace SoraSwap.AssetAccess

inductive Op where
  | transfer | mint | burn | register
  deriving DecidableEq

inductive Plan where
  | none
  | write (op : Op)
  | both (left right : Plan)
  | via (target : String) (callee : Plan)

inductive Reach : Plan → Op → Prop where
  | here (op : Op) : Reach (.write op) op
  | left {a b op} : Reach a op → Reach (.both a b) op
  | right {a b op} : Reach b op → Reach (.both a b) op
  | via {target p op} : Reach p op → Reach (.via target p) op

def Plan.check (admit : Op → Bool) : Plan → Bool
  | .none => true
  | .write op => admit op
  | .both a b => a.check admit && b.check admit
  | .via _ p => p.check admit

theorem Plan.check_iff (p : Plan) (admit : Op → Bool) :
    p.check admit = true ↔ ∀ op, Reach p op → admit op = true := by
  induction p with
  | none =>
    constructor
    · intro _ _ h
      cases h
    · intro _
      rfl
  | write w =>
    constructor
    · intro h op r
      cases r
      exact h
    · exact fun h => h w (.here w)
  | both a b ha hb =>
    rw [check, Bool.and_eq_true, ha, hb]
    constructor
    · rintro ⟨l, r⟩ op path
      cases path with
      | left leaf => exact l op leaf
      | right leaf => exact r op leaf
    · intro h
      exact ⟨fun op path => h op (.left path), fun op path => h op (.right path)⟩
  | via target p ih =>
    rw [check, ih]
    constructor
    · intro h op path
      cases path with
      | via inner => exact h op inner
    · exact fun h op path => h op (.via path)

/-- A path crosses a contract boundary at the target, possibly after
    traversing other calls and either arm of each branch. -/
inductive Imported : Plan → String → Prop where
  | direct (name p) : Imported (.via name p) name
  | nested {name p target} : Imported p target → Imported (.via name p) target
  | left {a b target} : Imported a target → Imported (.both a b) target
  | right {a b target} : Imported b target → Imported (.both a b) target

def Plan.imports : Plan → List String
  | .none | .write _ => []
  | .both a b => a.imports ++ b.imports
  | .via name p => name :: p.imports

theorem Plan.imports_iff (p : Plan) (target : String) :
    target ∈ p.imports ↔ Imported p target := by
  induction p with
  | none | write _ =>
    simp only [imports, List.not_mem_nil, false_iff]
    intro path
    cases path
  | both a b ha hb =>
    rw [imports, List.mem_append, ha, hb]
    constructor
    · exact fun h => h.elim Imported.left Imported.right
    · intro h
      cases h with
      | left path => exact .inl path
      | right path => exact .inr path
  | via name p ih =>
    rw [imports, List.mem_cons, ih]
    constructor
    · rintro (rfl | path)
      · exact .direct _ _
      · exact .nested path
    · intro h
      cases h with
      | direct => exact .inl rfl
      | nested path => exact .inr path

inductive Role where
  | assetOps | admin | anyone | entry | oracle | initializer
  deriving DecidableEq

structure Entry where
  name : String
  mutable : Bool
  role : Role
  plan : Plan

/-- Review the supply and definition authorities independently of call extraction. -/
def issuers : Op → List String
  | .mint => ["n3x.n3x_hub.deposit_and_mint", "launchpad.sale_factory.create_token_sale",
              "bridge.sccp_bridge.finalize_inbound", "vaults.manager.deposit"]
  | .burn => ["n3x.n3x_hub.burn_and_redeem", "bridge.sccp_bridge.lock_to_remote",
              "vaults.manager.request_redeem"]
  | .register => ["launchpad.sale_factory.create_token_sale"]
  | .transfer => []

def stale := "dlmm_hooks.hook_manager.remove_stale_twamm"
def sync := "options.factory.sync_series"

def admit (e : Entry) (op : Op) : Bool :=
  e.mutable && match op with
    | .transfer => e.role == .assetOps || (e.role == .anyone && e.name == stale) ||
                    (e.role == .admin && e.name == sync)
    | _ => e.role == .assetOps && (issuers op).contains e.name

def approved (entries : List Entry) :=
  entries.all fun e => e.plan.check (admit e)

variable {entries : List Entry} {e : Entry} {op : Op}

def dependencies (entries : List Entry) : List (String × String) :=
  entries.flatMap fun entry => entry.plan.imports.map fun target => (entry.name, target)

theorem dependencies_iff (root target : String) :
    (root, target) ∈ dependencies entries ↔
      ∃ entry ∈ entries, entry.name = root ∧ Imported entry.plan target := by
  simp only [dependencies, List.mem_flatMap, List.mem_map, Prod.mk.injEq, Plan.imports_iff]
  grind

/-- Compare as sets. A repeated dispatch or two different paths to the
    same target have the same implications for bytecode coverage. -/
def importsAgree (entries : List Entry) (reported : List (String × String)) : Bool :=
  let actual := dependencies entries
  actual.all reported.contains && reported.all actual.contains

theorem importsAgree_iff (reported : List (String × String)) :
    importsAgree entries reported = true ↔ ∀ root target, (root, target) ∈ reported ↔
      ∃ entry ∈ entries, entry.name = root ∧ Imported entry.plan target := by
  simp only [importsAgree, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨forward, backward⟩ root target
    rw [← dependencies_iff]
    exact ⟨backward _, forward _⟩
  · intro h
    constructor
    · rintro ⟨root, target⟩ hit
      exact (h root target).mpr ((dependencies_iff root target).mp hit)
    · rintro ⟨root, target⟩ hit
      exact (dependencies_iff root target).mpr ((h root target).mp hit)

/-- Every public name whose expanded plan contains this operation, in
    declaration inventory order. A write in either branch is sufficient. -/
def origins (entries : List Entry) (op : Op) : List String :=
  (entries.filter fun entry => !(entry.plan.check (· != op))).map Entry.name

theorem origins_iff (name : String) :
    name ∈ origins entries op ↔
    ∃ entry ∈ entries, entry.name = name ∧ Reach entry.plan op := by
  have hit (p : Plan) : (!(p.check (· != op))) = true ↔ Reach p op := by
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Plan.check_iff, bne_iff_ne]
    constructor
    · intro h
      exact Classical.byContradiction fun absent =>
        h fun action path eq => absent (eq ▸ path)
    · exact fun path h => h op path rfl
  simp only [origins, List.mem_map, List.mem_filter, hit]
  grind

theorem approved_iff :
    approved entries = true ↔ ∀ entry ∈ entries, ∀ action,
      Reach entry.plan action → admit entry action = true := by
  simp only [approved, List.all_eq_true, Plan.check_iff]

theorem mutating (pass : approved entries = true) (member : e ∈ entries)
    (path : Reach e.plan op) : e.mutable = true := by
  have h := approved_iff.mp pass e member op path
  simp only [admit, Bool.and_eq_true] at h
  exact h.1

theorem supply (pass : approved entries = true) (member : e ∈ entries)
    (path : Reach e.plan op) (issue : op ≠ .transfer) :
    e.role = .assetOps ∧ e.name ∈ issuers op := by
  have h := approved_iff.mp pass e member op path
  cases op <;> simp_all [admit]

theorem exception (pass : approved entries = true) (member : e ∈ entries)
    (path : Reach e.plan op) (other : e.role ≠ .assetOps) :
    op = .transfer ∧ ((e.role = .anyone ∧ e.name = stale) ∨
                      (e.role = .admin ∧ e.name = sync)) := by
  have h := approved_iff.mp pass e member op path
  cases op <;> simp_all [admit]

end SoraSwap.AssetAccess
