/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PayloadHash

/-! Physical state-map commitments. The hash is the same marked
    BLAKE2b-256 used by Iroha Hash::new_from_chunks. A raw prefix is
    exactly 32 bytes and must not be marked. -/
namespace SoraSwap.StateRoot
abbrev Bytes := List UInt8
abbrev Word := { xs : Bytes // xs.length = 32 }

def hash (bs : Bytes) : Word := ⟨PayloadHash.signing bs,PayloadHash.signing_length bs⟩
def utf8 (s : String) := s.toUTF8.toList
def domain (s : String) := utf8 s ++ [0]
def keyFrame (path : Bytes) := domain "iroha:contract-state:key:v1" ++ path
def valueFrame (value : Bytes) := domain "iroha:contract-state:value:v1" ++ value
def key (path : Bytes) := hash (keyFrame path)
def value (bytes : Bytes) := hash (valueFrame bytes)
def empty := domain "iroha:merkle-map:empty:v1"
def leaf (k v : Word) := domain "iroha:merkle-map:leaf:v1" ++ (k.val ++ v.val)
def branch (i : UInt8) (shared l r : Word) :=
  domain "iroha:merkle-map:branch:v1" ++ ([i,0] ++ (shared.val ++ (l.val ++ r.val)))
def root (n : Nat) (node : Word) :=
  domain "iroha:merkle-map:root:v1" ++ ((SeedHash.encode 8 n).reverse ++ node.val)

def right (k : Word) (i : UInt8) : Bool :=
  let byte := k.val.getD (i.toNat / 8) 0
  decide ((byte &&& (128 >>> (i % 8))) ≠ 0)

def sharedBits (k : Word) (i : UInt8) : Word :=
  ⟨(List.range 32).map fun j =>
    let byte := k.val.getD j 0
    if j < i.toNat / 8 then byte
    else if j = i.toNat / 8 ∧ i % 8 ≠ 0 then byte &&& (255 <<< (8 - i % 8))
    else 0,by simp⟩

variable {i j : UInt8} {u v l r a b : Word} {x y : Bytes} {m n : Nat}

theorem key_inj (h : keyFrame x = keyFrame y) : x = y :=
  List.append_cancel_left h
theorem value_inj (h : valueFrame x = valueFrame y) : x = y :=
  List.append_cancel_left h

theorem leaf_inj (h : leaf a b = leaf u v) : a = u ∧ b = v := by
  obtain ⟨one,two⟩ := List.append_inj (List.append_cancel_left h) (a.property.trans u.property.symm)
  exact ⟨Subtype.ext one,Subtype.ext two⟩

theorem branch_inj (h : branch i u l r = branch j v a b) :
    i = j ∧ u = v ∧ l = a ∧ r = b := by
  obtain ⟨bits,rest⟩ := List.append_inj (List.append_cancel_left h) (by rfl)
  obtain ⟨pre,children⟩ := List.append_inj rest (u.property.trans v.property.symm)
  obtain ⟨one,two⟩ := List.append_inj children (l.property.trans a.property.symm)
  exact ⟨(List.cons.inj bits).1,Subtype.ext pre,Subtype.ext one,Subtype.ext two⟩

theorem root_inj (hm : m < 2^64) (hn : n < 2^64) (h : root m a = root n b) :
    m = n ∧ a = b := by
  obtain ⟨counts,body⟩ := List.append_inj (List.append_cancel_left h)
    (by simp only [List.length_reverse,SeedHash.encode_length])
  have same := congrArg (fun xs => SeedHash.decode xs.reverse) counts
  simp only [List.reverse_reverse,SeedHash.decode_encode (show m < 256^8 from hm),
    SeedHash.decode_encode (show n < 256^8 from hn)] at same
  exact ⟨same,Subtype.ext body⟩

theorem leaf_width (k v : Word) : (leaf k v).length = 89 := by
  rw [leaf,List.length_append,List.length_append,k.property,v.property]
  decide +kernel

theorem branch_width (i : UInt8) (p l r : Word) : (branch i p l r).length = 125 := by
  simp only [branch,List.length_append,List.length_cons,List.length_nil,p.property,l.property,r.property]
  decide +kernel

theorem separate (i : UInt8) (p l r k v : Word) : branch i p l r ≠ leaf k v := by
  intro h
  have len := congrArg List.length h
  rw [branch_width,leaf_width] at len
  contradiction

/-- A conflicting pair among the actual frames in two traces. No global
    injectivity assumption about the finite digest space is needed. -/
def Conflict (xs ys : List Bytes) :=
  ∃ x ∈ xs, ∃ y ∈ ys, x ≠ y ∧ hash x = hash y

theorem bind {xs ys : List Bytes} (safe : ¬ Conflict xs ys)
    (a : x ∈ xs) (b : y ∈ ys) (same : hash x = hash y) : x = y := by
  exact Classical.byContradiction fun ne => safe ⟨x,a,y,b,ne,same⟩

theorem restrict {ws xs ys zs : List Bytes} (safe : ¬ Conflict xs ys)
    (a : ws ⊆ xs) (b : zs ⊆ ys) : ¬ Conflict ws zs := by
  rintro ⟨x,one,y,two,bad⟩
  exact safe ⟨x,a one,y,b two,bad⟩

theorem marked_collision (same : hash x = hash y) :
    PayloadHash.digest x = PayloadHash.digest y ∨
      DetachedSigning.LastBit (PayloadHash.digest x) (PayloadHash.digest y) :=
  (PayloadHash.pair x y).mp (congrArg Subtype.val same)

end SoraSwap.StateRoot
