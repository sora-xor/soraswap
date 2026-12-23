/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetPathBound

/-!
A separate action-order specification for every root that can change
supply or register a definition. Enumerate only the alphabet of that root
up to its proved length bound. Guards and amounts remain abstract.
-/
namespace SoraSwap.AssetPath
open AssetAccess (Op Plan Entry Reach)

def policy (name : String) : Option (List (List Op)) :=
  match name with
  | "bridge.sccp_bridge.finalize_inbound" => some [[], [.transfer], [.mint]]
  | "bridge.sccp_bridge.lock_to_remote" => some [[], [.transfer], [.burn]]
  | "launchpad.sale_factory.create_token_sale" =>
    some [[.register,.mint], [.register,.mint,.transfer]]
  | "n3x.n3x_hub.deposit_and_mint" =>
    some [[.mint], [.transfer,.mint], [.transfer,.transfer,.mint],
          [.transfer,.transfer,.transfer,.mint]]
  | "n3x.n3x_hub.burn_and_redeem" =>
    some [[.burn], [.burn,.transfer], [.burn,.transfer,.transfer],
          [.burn,.transfer,.transfer,.transfer]]
  | "vaults.manager.deposit" => some [[.transfer,.mint]]
  | "vaults.manager.request_redeem" => some [[.burn]]
  | _ => none

def Shape (root : String) (ops : List Op) : Prop :=
  match policy root with
  | some orders => ops ∈ orders
  | none => ∀ op ∈ ops, op = .transfer

def cap (root : String) : Nat :=
  if root = "dlmm_hooks.hook_manager.native_twamm_tick" then 512 else 8

def candidates (alphabet : List Op) : Nat → List (List Op)
  | 0 => [[]]
  | n+1 => [] :: (alphabet.flatMap fun op => (candidates alphabet n).map (op :: ·))

theorem covered {alphabet xs : List Op} (mem : ∀ x ∈ xs, x ∈ alphabet)
    {n : Nat} (le : xs.length ≤ n) : xs ∈ candidates alphabet n := by
  induction n generalizing xs with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero le)
    simp [candidates]
  | succ n ih =>
    cases xs with
    | nil => simp [candidates]
    | cons x xs =>
      apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨x,mem x (by simp),List.mem_map.mpr
        ⟨xs,ih (fun y h => mem y (by simp [h])) (Nat.le_of_succ_le_succ le),rfl⟩⟩

def reached (p : Plan) (op : Op) : Bool := !(p.check (· != op))

theorem reached_iff {p : Plan} {op : Op} : reached p op = true ↔ Reach p op := by
  let e : Entry := ⟨"",false,.anyone,p⟩
  have h := AssetAccess.origins_iff (entries := [e]) (op := op) ""
  simp only [AssetAccess.origins,List.mem_map,List.mem_filter,List.mem_singleton,
    and_assoc,exists_eq_left,e,true_and,and_true] at h
  exact h

structure Rule where
  entry : Entry
  body : Code

def Rule.alphabet (r : Rule) := ((r.body.sites [r.entry.name]).map Site.kind).eraseDups

def Rule.accept (r : Rule) (ops : List Op) := accepts Site.kind r.entry.name r.body ops

def Rule.language (r : Rule) : List (List Op) :=
  (candidates r.alphabet (r.body.bound (fun _ => 1))).filter r.accept

variable {r : Rule} {word : List Site} {ops : List Op}

theorem Rule.includes (h : Runs r.entry.name r.body word) :
    ∀ op ∈ word.map Site.kind, op ∈ r.alphabet := by
  intro op mem
  obtain ⟨s,seen,rfl⟩ := List.mem_map.mp mem
  exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨s,h.sites s seen,rfl⟩)

theorem Rule.language_iff : ops ∈ r.language ↔ r.accept ops = true := by
  rw [language,List.mem_filter,and_iff_right_iff_imp]
  intro h
  obtain ⟨w,run,rfl⟩ := (accepts_iff ..).mp h
  exact covered (includes run) (by rw [List.length_map]; exact run.length)

def Rule.order (r : Rule) : Bool :=
  match policy r.entry.name with
  | none => r.alphabet.all (· == .transfer)
  | some orders =>
    (r.language.all fun ops => orders.contains ops) && orders.all r.accept

def Rule.check (r : Rule) : Bool :=
  [Op.transfer,.mint,.burn,.register].all (fun k =>
    reached r.entry.plan k == r.alphabet.contains k) &&
  decide (r.body.bound (fun _ => 1) ≤ cap r.entry.name) &&
  [.mint,.burn,Op.register].all (fun k => decide (r.body.bound (indicator k) ≤ 1)) &&
  r.order

structure Certified (entries : List Entry) (table : List Rule) : Prop where
  inventory : table.map Rule.entry = entries
  checks : table.all Rule.check = true

theorem Rule.checked (ok : r.check = true) :
    (∀ op, Reach r.entry.plan op ↔ op ∈ r.alphabet) ∧
    r.body.bound (fun _ => 1) ≤ cap r.entry.name ∧
    (∀ op, op ≠ .transfer → r.body.bound (indicator op) ≤ 1) ∧ r.order = true := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨agree,bound⟩,once⟩,order⟩ := ok
  refine ⟨fun op => ?_,bound,fun op hn => once op ?_,order⟩
  · rw [← reached_iff,agree op (by cases op <;> simp),List.contains_iff_mem]
  · cases op <;> simp_all

theorem Rule.exact_order {orders : List (List Op)} (ok : r.check = true)
    (selected : policy r.entry.name = some orders) :
    r.accept ops = true ↔ ops ∈ orders := by
  have h := (checked ok).2.2.2
  rw [order,selected] at h
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at h
  exact ⟨fun g => h.1 _ (language_iff.mpr g),h.2 _⟩

structure Allowed (e : Entry) (ops : List Op) : Prop where
  mapped : ∀ op ∈ ops, Reach e.plan op
  length : ops.length ≤ cap e.name
  once : ∀ op, op ≠ .transfer → ops.count op ≤ 1
  shape : Shape e.name ops

theorem Rule.allowed (ok : r.check = true) (h : Runs r.entry.name r.body word) :
    Allowed r.entry (word.map Site.kind) := by
  obtain ⟨agree,bound,once,order⟩ := checked ok
  refine ⟨fun op mem => (agree op).mpr (includes h op mem),
    by rw [List.length_map]; exact Nat.le_trans h.length bound,
    fun op hn => Nat.le_trans (h.count op) (once op hn),?_⟩
  unfold Shape
  cases selected : policy r.entry.name with
  | some orders =>
    exact (exact_order ok selected).mp ((accepts_iff ..).mpr ⟨word,h,rfl⟩)
  | none =>
    rw [Rule.order,selected] at order
    exact fun op mem => eq_of_beq (List.all_eq_true.mp order op (includes h op mem))

end SoraSwap.AssetPath
