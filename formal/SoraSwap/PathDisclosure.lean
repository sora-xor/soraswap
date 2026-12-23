/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PathReceipt

/-!
How much of a reviewed receipt can be recovered from the method and
count? Only two bridge methods need a bit distinguishing mint or burn
from transfer. An empty view can hide success when zero is permitted.
-/
namespace SoraSwap.PathDisclosure
open AssetAccess (Op Entry)
open AssetPath (policy Shape Observation Rule)
open PathCounts (Checked permits permits_iff)
open PathReceipt (check review)

abbrev Mark := Nat × Bool

def mark (orders : List (List Op)) (ops : List Op) : Mark :=
  (ops.length, orders.contains [.transfer] && (ops == [.mint] || ops == [.burn]))

def code (root : String) (ops : List Op) := mark ((policy root).getD []) ops

def restore (root : String) (m : Mark) : List Op :=
  if m.1 = 0 then [] else
  match policy root with
    | none => List.replicate m.1 .transfer
    | some choices => (choices.find? fun xs => mark choices xs == m).getD []

def bridge (root : String) :=
  root == "bridge.sccp_bridge.finalize_inbound" || root == "bridge.sccp_bridge.lock_to_remote"

variable {root : String} {ops other : List Op} {orders : List (List Op)}
  {entries : List Entry} {table : List Rule} {v w : Observation} {a b : List Observation}

theorem lookup (p : policy root = some orders) :
    ∀ xs ∈ orders, (orders.find? fun ys => mark orders ys == mark orders xs).getD [] = xs := by
  unfold policy at p
  split at p <;> cases p <;> decide +kernel

theorem roundtrip (ok : ops = [] ∨ Shape root ops) :
    restore root (code root ops) = ops := by
  by_cases nil : ops = []
  · subst ops; simp [restore,code,mark]
  unfold restore code
  rw [ite_eq_right (show (mark _ ops).1 ≠ 0 from fun h => nil (List.length_eq_zero_iff.mp h))]
  have shape := ok.resolve_left nil
  unfold Shape at shape
  cases h : policy root with
  | none =>
    rw [h] at shape
    exact (List.eq_replicate_of_mem shape).symm
  | some choices =>
    rw [h] at shape
    exact lookup h _ shape

theorem flag (ok : ops = [] ∨ Shape root ops) :
    (code root ops).2 = true ↔ bridge root = true ∧ (ops = [.mint] ∨ ops = [.burn]) := by
  rcases ok with rfl|shape
  · simp [code,mark]
  unfold Shape at shape
  unfold code bridge
  unfold policy at shape ⊢
  split at shape <;> simp_all [mark]
  all_goals grind

theorem counts (left : ops = [] ∨ Shape root ops) (right : other = [] ∨ Shape root other)
    (simple : bridge root = false) : ops.length = other.length ↔ ops = other := by
  refine ⟨fun len => ?_,fun h => h ▸ rfl⟩
  have f : (code root ops).2 = false := by simp [Bool.eq_false_iff,flag left,simple]
  have g : (code root other).2 = false := by simp [Bool.eq_false_iff,flag right,simple]
  have eq : code root ops = code root other := Prod.ext len (f.trans g.symm)
  exact (roundtrip left).symm.trans ((congrArg (restore root) eq).trans (roundtrip right))

def disclose (v : Observation) := (v.1.name,code v.1.name v.2)

theorem shape (ok : check entries v = true) : v.2 = [] ∨ Shape v.1.name v.2 :=
  (PathReceipt.checked.mp ok).2.imp_right fun h => (permits_iff.mp h).2

theorem identifies (c : Checked entries table) (left : check entries v = true)
    (right : check entries w = true) (same : v.1.name = w.1.name) : v.1 = w.1 := by
  have one := (PathReceipt.checked.mp left).1
  have two := (PathReceipt.checked.mp right).1
  rw [← c.routes.inventory] at one two
  obtain ⟨r,mem,e⟩ := List.mem_map.mp one
  obtain ⟨s,seen,h⟩ := List.mem_map.mp two
  have eq := AssetABI.unique (key := AssetRuleIdentity.name) c.unique mem seen
    (show r.entry.name = s.entry.name by rw [e,h,same])
  exact e.symm.trans (eq ▸ h)

theorem recover (c : Checked entries table) (left : check entries v = true)
    (right : check entries w = true) (same : disclose v = disclose w) : v = w := by
  obtain ⟨name,labels⟩ := Prod.mk.inj same
  refine Prod.ext (identifies c left right name) ?_
  have first := roundtrip (shape left)
  rw [labels,name] at first
  exact first.symm.trans (roundtrip (shape right))

theorem transcript (c : Checked entries table) (left : review entries a = true)
    (right : review entries b = true) : a.map disclose = b.map disclose ↔ a = b := by
  refine ⟨?_,fun e => e ▸ rfl⟩
  unfold review at left right
  induction a generalizing b with
  | nil => simp
  | cons v a ih =>
    cases b with
    | nil => simp
    | cons w b =>
      rw [List.all_cons,Bool.and_eq_true] at left right
      rw [List.map_cons,List.map_cons,List.cons.injEq,List.cons.injEq]
      exact fun eq => ⟨recover c left.1 right.1 eq.1,ih left.2 right.2 eq.2⟩

end SoraSwap.PathDisclosure
