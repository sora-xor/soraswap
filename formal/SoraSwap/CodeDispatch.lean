/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePolicy
import SoraSwap.AssetPathAudit

/-!
Each hop must be a dispatch instruction in the parent and a declared
direct import with the exact child plan. Static alternatives need not
be feasible at the same time. Runtime binding of a call to that child
and preservation of its arguments are separate requirements.
-/
namespace SoraSwap.CodeDispatch
open AssetAccess (Entry Op Plan Reach Imported)
open CodePolicy (Loaded Match Verified inventory number localWrite)
open CodeImage (text)
open CodeFlow (Possible)

def children : Plan → List (String × Plan)
  | .via k sub => [(k,sub)]
  | .both l r => children l ++ children r
  | _ => []

def links (bundle : List Entry) :=
  bundle.all fun e => (children e.plan).all fun x =>
    bundle.any fun child => child.name == x.1 && decide (child.plan = x.2)

variable {bundle : List Entry} {files : List Loaded} {p sub : Plan} {op : Op}
  {e : Entry} {k : String}

theorem child (edge : (k,sub) ∈ children p) :
    Imported p k ∧ (Reach sub op → Reach p op) := by
  induction p with
  | none | write => contradiction
  | via name q =>
    simp [children] at edge
    obtain ⟨rfl,rfl⟩ := edge
    exact ⟨.direct _ _,fun h => .via h⟩
  | both l r left right =>
    rw [children,List.mem_append] at edge
    rcases edge with hl | hr
    · exact ⟨.left (left hl).1,fun h => .left ((left hl).2 h)⟩
    · exact ⟨.right (right hr).1,fun h => .right ((right hr).2 h)⟩

def Site (files : List Loaded) (e : Entry) (id : Nat) :=
  ∃ f r, (f,r) ∈ inventory files ∧ Match f r e ∧ Possible (text f) (r.address / 4) id

inductive Chain (files : List Loaded) (bundle : List Entry) (op : Op) : Entry → Prop
  | localSite {a} : Site files a (number op) → Chain files bundle op a
  | remote {a b} : b ∈ bundle → (b.name,b.plan) ∈ children a.plan →
      Site files a 0xa9 → Chain files bundle op b → Chain files bundle op a

theorem sound (path : Chain files bundle op e) : Reach e.plan op := by
  induction path with
  | localSite site =>
    obtain ⟨_,_,_,ok,call⟩ := site
    exact CodePolicy.reaches ((ok.writes op).mp call)
  | remote _ hop _ _ ih => exact (child hop).2 ih

theorem route (checked : Verified files bundle) (bound : links bundle = true)
    (path : Reach p op) (mem : e ∈ bundle)
    (localOk : localWrite op p = true → localWrite op e.plan = true)
    (edges : children p ⊆ children e.plan) : Chain files bundle op e := by
  induction path generalizing e with
  | here o =>
    obtain ⟨f,r,hit,ok⟩ := checked.entries e mem
    exact .localSite ⟨f,r,hit,ok,(ok.writes o).mpr (localOk (by simp [localWrite]))⟩
  | left _ ih =>
    exact ih mem (fun h => localOk (by simp [localWrite,h]))
      (fun _ hit => edges (List.mem_append_left _ hit))
  | right _ ih =>
    exact ih mem (fun h => localOk (by simp [localWrite,h]))
      (fun _ hit => edges (List.mem_append_right _ hit))
  | @via name q o _ ih =>
    have edge : (name,q) ∈ children e.plan := edges List.mem_cons_self
    have target := List.all_eq_true.mp (List.all_eq_true.mp bound e mem) _ edge
    simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at target
    obtain ⟨b,inb,rfl,rfl⟩ := target
    obtain ⟨f,r,hit,ok⟩ := checked.entries e mem
    exact .remote inb edge ⟨f,r,hit,ok,ok.imports.mpr ⟨_,(child (op := o) edge).1⟩⟩
      (ih inb id (fun _ h => h))

/-- The exclusions also apply to unreachable instructions. State and
    public inputs can still carry information. -/
def excluded := [0,3,0xf8,0xfd,0xfe,0xfe0002,0xfe0003,0xa0,0x17,0x18,
  0x21,0x24,0x25,0x26,0x28,0x29,0x2a,0x2b]

theorem disjoint : ∀ id ∈ CodeFlow.services, id ∉ excluded := by decide +kernel

theorem privateInputs (x : Loaded) (i : Nat) (live : i < (text x.file).size)
    {id : Nat} (fetched : CodeFlow.instruction (text x.file) i = .host id) : id ∉ excluded := by
  have checked := x.proof.every i live
  rw [fetched] at checked
  exact disjoint id (List.contains_iff_mem.mp checked)

structure Coverage (files : List Loaded) (bundle : List Entry) : Prop where
  direct : Verified files bundle
  exact : ∀ e ∈ bundle, ∀ op, Chain files bundle op e ↔ Reach e.plan op
  restricted : ∀ x ∈ files, ∀ i, i < (text x.file).size → ∀ id,
    CodeFlow.instruction (text x.file) i = .host id → id ∉ excluded

theorem coverage (checked : Verified files bundle) (bound : links bundle = true) :
    Coverage files bundle := by
  refine ⟨checked,?_,fun x _ i live _ => privateInputs x i live⟩
  intro a mem o
  exact ⟨sound, fun path => route checked bound path mem id (fun _ h => h)⟩

end SoraSwap.CodeDispatch
