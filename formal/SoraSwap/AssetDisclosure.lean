/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetIntent
import SoraSwap.AssetSignatures
import SoraSwap.NestedDisclosure

/-!
Inspect the exact payload strings of a valid asset ticket. Only argument
names are classified. Text values may contain arbitrary sensitive data.
-/
namespace SoraSwap.AssetDisclosure

open NestedDisclosure (Lower classify entries inspect decoded Occurs)
open Privacy (Tree SafeRequest)
open Privacy.Source (requestKeys)
open AssetIntent (Ticket Valid)
open AssetPayload (Fields)

def Compatible (lower : Lower) : Prop :=
  ∀ s ∈ AssetSignatures.all, ∀ k ∈ s.keys, lower k = k

theorem names :
    ∀ s ∈ AssetSignatures.all,
      (s.keys.map (classify id)).Nodup ∧
      ∀ k ∈ s.keys, (∀ c ∈ k.toList, c.toNat < 128 ∧ c.toLower = c) ∧
        classify id k ∉ requestKeys := by
  decide +kernel

theorem ascii_lower : Compatible String.toLower := by
  unfold Compatible
  decide +kernel

def classified (ps : Fields) : List (String × Tree) :=
  ps.map fun p => (classify id p.1, .text p.2)

/-- An object and its quoted leaves need two levels of inspection.
    Extra depth never reinterprets a string as another object. -/
theorem parse (lower : Lower) (depth : Nat) (enough : 2 ≤ depth) (ps : Fields) :
    decoded lower depth (AssetPayload.encode ps) =
      entries (ps.map fun p => (classify lower p.1, .text p.2)) := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le enough
    rw [Nat.add_comm]
    simp only [AssetPayload.encode,List.isEmpty_cons,Bool.false_eq_true,ite_false,decoded,
      Option.map_some,Option.getD_some,String.toList_ofList]
    rw [inspect,ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_left rfl,
      AssetPayload.split_object,List.map_map]
    apply congrArg entries
    apply List.map_congr_left
    intro pair _
    simp only [Function.comp_apply,AssetPayload.item,NestedDisclosure.read_pair]
    change (_,Tree.text (BodyCodec.unquote (BodyCodec.quote pair.2))) = _
    rw [BodyCodec.unquote_quote]

theorem member (ps : Fields) (k : String) (v : Tree) :
    Occurs k v (entries (classified ps)) ↔
      ∃ p ∈ ps, classify id p.1 = k ∧ Tree.text p.2 = v := by
  induction ps with
  | nil =>
    constructor
    · intro h; cases h
    · simp
  | cons p ps ih =>
    change Occurs k v (.entry (classify id p.1) false (.text p.2) (entries (classified ps))) ↔ _
    constructor
    · intro h
      cases h with
      | here => exact ⟨p,.head _,rfl,rfl⟩
      | child bad => cases bad
      | sibling rest =>
        obtain ⟨q,mem,eq⟩ := ih.mp rest
        exact ⟨q,.tail _ mem,eq⟩
    · rintro ⟨q,mem,eq,txt⟩
      rcases List.mem_cons.mp mem with rfl | tail
      · rw [← eq,← txt]; exact .here
      · exact .sibling (ih.mpr ⟨q,tail,eq,txt⟩)

theorem safe {tree : Tree} (missing : ∀ k ∈ requestKeys, ∀ v, ¬ Occurs k v tree) :
    SafeRequest tree := by
  induction tree with
  | entry name native value rest left right =>
    exact ⟨fun key => False.elim (missing name key value .here),
      left fun k h v found => missing k h v (.child found),
      right fun k h v found => missing k h v (.sibling found)⟩
  | _ => trivial

structure Checked (lower : Lower) (depth : Nat) (t : Ticket) : Prop where
  exactTree : decoded lower depth (t.fields "payload") = entries (classified t.args)
  present : ∀ s, t.fields "payload" = some s →
    inspect lower depth s.toList = entries (classified t.args)
  absent : t.fields "payload" = none ↔ t.signature.params = []
  distinct : ((classified t.args).map Prod.fst).Nodup
  occurs : ∀ k v, Occurs k v (decoded lower depth (t.fields "payload")) ↔
    ∃ p ∈ t.args, classify id p.1 = k ∧ Tree.text p.2 = v
  missing : ∀ k ∈ requestKeys, ∀ v, ¬ Occurs k v (decoded lower depth (t.fields "payload"))
  clean : SafeRequest (decoded lower depth (t.fields "payload"))

variable {bundle : List AssetAccess.Entry} {network : CanonicalRequest.Bytes}
  {users : MultiSigner.Directory} {t : Ticket} {lower : Lower}

theorem checked (cert : AssetABI.Complete bundle AssetSignatures.all)
    (valid : Valid network users AssetSignatures.all t) (compat : Compatible lower)
    (depth : Nat) (enough : 2 ≤ depth) : Checked lower depth t := by
  obtain ⟨spelling,shape,_,_,absent⟩ := valid.payload cert
  obtain ⟨distinct,keys⟩ := names _ valid.declared
  have declared (p : String × String) (mem : p ∈ t.args) : p.1 ∈ t.signature.keys :=
    shape.mem_iff.mp (List.mem_map.mpr ⟨p,mem,rfl⟩)
  have exactTree : decoded lower depth (t.fields "payload") = entries (classified t.args) := by
    rw [← spelling,parse lower depth enough,classified]
    apply congrArg entries
    apply List.map_congr_left
    intro p mem
    simp only [classify,compat _ valid.declared _ (declared p mem),id_eq]
  have occurs (k v) : Occurs k v (decoded lower depth (t.fields "payload")) ↔
      ∃ p ∈ t.args, classify id p.1 = k ∧ Tree.text p.2 = v := by
    rw [exactTree,member]
  have missing : ∀ k ∈ requestKeys, ∀ v, ¬ Occurs k v (decoded lower depth (t.fields "payload")) := by
    intro k secret v found
    obtain ⟨p,mem,rfl,_⟩ := (occurs k v).mp found
    exact (keys _ (declared p mem)).2 secret
  refine ⟨exactTree,?_,absent,?_,occurs,missing,safe missing⟩
  · intro s present
    rw [present] at exactTree
    exact exactTree
  · simpa only [classified,List.map_map,Function.comp_def] using
      (shape.map (classify id)).nodup_iff.mpr distinct

end SoraSwap.AssetDisclosure
