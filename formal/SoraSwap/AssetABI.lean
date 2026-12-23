/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetAccess
import SoraSwap.BodyCodec

/-!
Ordered ABI fields of every public root that can write principal.
This is a caller schema, separate from the principal effect language.
-/
namespace SoraSwap.AssetABI
open AssetAccess (Entry Op Reach)

inductive Kind where
  | quantity | decimal | integer | account | asset | domain | name
  deriving DecidableEq, Repr

structure Param where
  key : String
  kind : Kind
  deriving DecidableEq, Repr

structure Signature where
  root : String
  params : List Param
  deriving DecidableEq, Repr

def Signature.keys (s : Signature) := s.params.map Param.key

def Signature.good (s : Signature) : Bool :=
  decide s.keys.Nodup && s.keys.all (fun k => decide (':' ∉ BodyCodec.quote k))

def writer (e : Entry) : Bool := !(e.plan.check fun _ => false)

theorem writer_iff {e : Entry} : writer e = true ↔ ∃ op, Reach e.plan op := by
  simp [writer,Bool.eq_false_iff,AssetAccess.Plan.check_iff]

def inventory (entries : List Entry) (sigs : List Signature) : Bool :=
  let names := sigs.map Signature.root
  decide (names = (entries.filter writer).map Entry.name) && decide names.Nodup &&
    sigs.all Signature.good

variable {entries : List Entry} {sigs : List Signature}

structure Complete (entries : List Entry) (sigs : List Signature) : Prop where
  origins : ∀ name, (∃ s ∈ sigs, s.root = name) ↔
    ∃ e ∈ entries, e.name = name ∧ ∃ op, Reach e.plan op
  distinct : (sigs.map Signature.root).Nodup
  safe : ∀ s ∈ sigs, s.keys.Nodup ∧ ∀ k ∈ s.keys, ':' ∉ BodyCodec.quote k

theorem checked (ok : inventory entries sigs = true) : Complete entries sigs := by
  simp only [inventory,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Signature.good] at ok
  obtain ⟨⟨names,distinct⟩,safe⟩ := ok
  refine ⟨fun name => ?_,distinct,safe⟩
  rw [← List.mem_map (f := Signature.root),names,List.mem_map]
  simp only [List.mem_filter,writer_iff]
  grind

theorem unique {α : Type} {xs : List α} {key : α → String} {x y : α}
    (distinct : (xs.map key).Nodup) (a : x ∈ xs) (b : y ∈ xs) (eq : key x = key y) :
    x = y := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp a with rfl | ha <;> rcases List.mem_cons.mp b with rfl | hb
    · rfl
    · exact False.elim (fresh (List.mem_map.mpr ⟨y,hb,eq.symm⟩))
    · exact False.elim (fresh (List.mem_map.mpr ⟨x,ha,eq⟩))
    · exact ih rest ha hb

theorem Complete.lookup (cert : Complete entries sigs) {e : Entry} {op : Op} (mem : e ∈ entries)
    (hit : Reach e.plan op) :
    ∃ s ∈ sigs, s.root = e.name ∧ s.keys.Nodup ∧
      (∀ k ∈ s.keys, ':' ∉ BodyCodec.quote k) ∧ ∀ t ∈ sigs, t.root = e.name → t = s := by
  obtain ⟨s,inside,name⟩ := (cert.origins e.name).mpr ⟨e,mem,rfl,op,hit⟩
  exact ⟨s,inside,name,(cert.safe s inside).1,(cert.safe s inside).2,
    fun t seen h => unique cert.distinct seen inside (h.trans name.symm)⟩

end SoraSwap.AssetABI
