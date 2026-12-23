/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetIntent
import SoraSwap.ClientEcho

/-! Compact Norito argument bytes in the asset ABI's string-leaf fragment.
The HTTP payload can list fields in any order. A JSON object in the
native verifier iterates keys in ascending order. For an absent payload
the verifier hashes the empty byte sequence. -/
namespace SoraSwap.ArgumentObject

open AssetPayload (Fields encode unpack)
open ClientEcho (utf8)
open BodyCodec (quote)

def Good (ps : Fields) := (ps.map Prod.fst).Nodup ∧ ∀ k ∈ ps.map Prod.fst, ':' ∉ quote k

def insert (p : String × String) : Fields → Fields
  | [] => [p]
  | a :: rest => if utf8 p.1 ≤ utf8 a.1 then p :: a :: rest else a :: insert p rest

def ordered : Fields → Fields
  | [] => []
  | p :: rest => insert p (ordered rest)

def render (ps : Fields) := (encode (ordered ps)).getD ""
def bytes (ps : Fields) := utf8 (render ps)

/-- Reject unsupported spellings, repeated names and non-string leaves. -/
def read (raw : Option String) : Option Fields :=
  let ps := unpack raw
  if encode ps = raw ∧ (ps.map Prod.fst).Nodup ∧
      (ps.map Prod.fst).all (fun k => decide (':' ∉ quote k)) then some ps else none

variable {ps qs : Fields} {raw : Option String}

private theorem inserts (p : String × String) (ps : Fields) :
    (insert p ps).Perm (p :: ps) := by
  induction ps with
  | nil => exact .refl _
  | cons a rest ih =>
    rw [insert]
    split
    · exact .refl _
    · exact (List.Perm.cons _ ih).trans (.swap ..)

theorem ordered_perm (ps : Fields) : (ordered ps).Perm ps := by
  induction ps with
  | nil => exact .refl _
  | cons a rest ih => exact (inserts ..).trans (.cons _ ih)

private theorem placed (p : String × String) (ps : Fields)
    (ok : ps.Pairwise (fun a b => utf8 a.1 ≤ utf8 b.1)) :
    (insert p ps).Pairwise (fun a b => utf8 a.1 ≤ utf8 b.1) := by
  induction ps with
  | nil => simp [insert]
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ok
    rw [insert]
    split
    next le =>
      refine List.pairwise_cons.mpr ⟨?_,ok⟩
      intro y mem
      rcases List.mem_cons.mp mem with rfl | seen
      · exact le
      · exact Std.le_trans le (head y seen)
    next gt =>
      refine List.pairwise_cons.mpr ⟨?_,ih tail⟩
      intro y mem
      rcases List.mem_cons.mp ((inserts ..).mem_iff.mp mem) with rfl | seen
      · exact Std.le_total.resolve_left gt
      · exact head y seen

theorem sorted (ps : Fields) : (ordered ps).Pairwise (fun a b => utf8 a.1 ≤ utf8 b.1) := by
  induction ps with
  | nil => exact .nil
  | cons a rest ih => exact placed a _ ih

theorem Good.order (good : Good ps) : Good (ordered ps) := by
  have perm := (ordered_perm ps).map Prod.fst
  exact ⟨perm.nodup_iff.mpr good.1,fun k mem => good.2 k (perm.mem_iff.mp mem)⟩

private theorem utf8_injective {x y : String} (same : utf8 x = utf8 y) : x = y := by
  have recover (s : String) : String.fromUTF8? ⟨(utf8 s).toArray⟩ = some s := by
    simp [utf8,String.fromUTF8?]
    exact s.isValidUTF8
  exact Option.some.inj (by rw [← recover x,same,recover])

theorem same_order (good : Good ps) (perm : ps.Perm qs) : ordered ps = ordered qs := by
  apply List.Perm.eq_of_pairwise _ (sorted ps) (sorted qs)
    ((ordered_perm ps).trans (perm.trans (ordered_perm qs).symm))
  intro a b ha hb ab ba
  exact AssetABI.unique good.1 ((ordered_perm ps).mem_iff.mp ha)
    (perm.mem_iff.mpr ((ordered_perm qs).mem_iff.mp hb)) (utf8_injective (Std.le_antisymm ab ba))

theorem fields (good : Good ps) : unpack (encode ps) = ps := by
  let s : AssetABI.Signature := ⟨"",ps.map (fun x => ⟨x.1,.name⟩)⟩
  have keys : s.keys = ps.map Prod.fst := by simp [s,AssetABI.Signature.keys,Function.comp_def]
  exact AssetPayload.round_trip (s := s) (by rw [keys]; exact good.2) (by rw [keys])

theorem read_iff : read raw = some ps ↔ Good ps ∧ encode ps = raw := by
  unfold read
  simp only [List.all_eq_true,decide_eq_true_eq]
  constructor
  · split
    · rename_i ok
      rintro ⟨⟩
      exact ⟨ok.2,ok.1⟩
    · intro h; contradiction
  · rintro ⟨good,rfl⟩
    rw [fields good]
    exact ite_eq_left ⟨rfl,good⟩

def recover (s : String) := unpack (if s = "" then none else some s)

theorem recovered (good : Good ps) : recover (render ps) = ordered ps := by
  have nonempty : ∀ s, encode (ordered ps) = some s → s ≠ "" := by
    intro s eq
    unfold encode at eq
    split at eq
    · contradiction
    cases Option.some.inj eq
    intro bad
    have := congrArg String.toList bad
    simp at this
  rw [recover,render]
  conv => rhs; rw [← fields good.order]
  cases h : encode (ordered ps) with
  | none => rfl
  | some s => simp [nonempty s h]

theorem canonical (first : Good ps) (second : Good qs) :
    bytes ps = bytes qs ↔ ps.Perm qs := by
  constructor
  · intro same
    have eq := congrArg recover (utf8_injective same)
    rw [recovered first,recovered second] at eq
    exact (ordered_perm ps).symm.trans (eq.symm ▸ ordered_perm qs)
  · intro perm
    rw [bytes,bytes,render,render,same_order first perm]

theorem absent (good : Good ps) : bytes ps = [] ↔ ps = [] := by
  have none : Good [] := by simp [Good]
  have empty : bytes [] = [] := by decide +kernel
  rw [← empty,canonical good none,List.perm_nil]

theorem ticket {entries signatures network users t} (abi : AssetABI.Complete entries signatures)
    (valid : AssetIntent.Valid network users signatures t) :
    Good t.args ∧ read (t.fields "payload") = some t.args ∧
      (bytes t.args = [] ↔ t.signature.params = []) := by
  obtain ⟨encoded,shape,unique,_,zero⟩ := valid.payload abi
  have good : Good t.args := ⟨unique,fun k mem =>
    (abi.safe _ valid.declared).2 k (shape.mem_iff.mp mem)⟩
  refine ⟨good,read_iff.mpr ⟨good,encoded⟩,?_⟩
  rw [absent good,← zero,← encoded]
  cases t.args <;> simp [encode]

end SoraSwap.ArgumentObject
