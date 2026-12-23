/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SeedBlocks
import SoraSwap.CurlPrefixes

/-! Binary views used in the output scan. Discard ASCII whitespace
and fold the two URL-safe substitutions. All other bytes, including
invalid UTF-8, remain in their original order. -/
namespace SoraSwap.SeedCompact
open Privacy (Bytes)
open SeedEcho.Projection (base64)
open SignatureEncoding (emit digit)

def keep (b : UInt8) : Bool := !(b == 32 || (9 ≤ b && b ≤ 13))

def fold (b : UInt8) : UInt8 :=
  if b == 45 then 43 else if b == 95 then 47 else b

def url (b : UInt8) : UInt8 :=
  if b == 43 then 45 else if b == 47 then 95 else b

def compact (bs : Bytes) := (bs.filter keep).map fold

def Spells (wire raw : Bytes) :=
  ∃ pad : Bytes, (∀ b ∈ pad, b = 61) ∧ compact wire ++ pad = base64 raw

variable {x l r w bs wire raw rest : Bytes}

theorem append (l r : Bytes) : compact (l ++ r) = compact l ++ compact r := by
  simp [compact]

theorem inside (h : List.IsInfix w bs) : List.IsInfix (compact w) (compact bs) := by
  obtain ⟨l,r,rfl⟩ := h
  exact ⟨compact l,compact r,by simp only [append]⟩

theorem size (x : Bytes) : (compact x).length ≤ x.length := by
  rw [compact,List.length_map]
  exact List.length_filter_le _ _

def stable (b : UInt8) : Prop :=
  keep b = true ∧ fold b = b ∧ keep (url b) = true ∧ fold (url b) = b

private theorem symbols (i : Nat) : stable (digit i).toNat.toUInt8 := by
  by_cases small : i < 63
  · exact (show ∀ j : Fin 63, stable (digit j.val).toNat.toUInt8 by
      unfold stable; decide +kernel) ⟨i,small⟩
  · simp only [digit,ite_eq_right (by omega : ¬ i < 26),
      ite_eq_right (by omega : ¬ i < 52),ite_eq_right (by omega : ¬ i < 62),
      ite_eq_right (by omega : i ≠ 62)]
    unfold stable
    decide

theorem alphabet (x : Bytes) : ∀ b ∈ base64 x, stable b := by
  have pad : stable '='.toNat.toUInt8 := by unfold stable; decide
  unfold base64 SignatureEncoding.encode
  rw [String.toList_ofList]
  induction x using emit.induct <;>
    simp only [emit,List.map_cons,List.map_nil,List.forall_mem_cons,List.not_mem_nil,
      false_implies,implies_true,and_true,true_and,symbols,pad] <;>
    assumption

theorem unchanged (ok : ∀ b ∈ x, stable b) : compact x = x ∧ compact (x.map url) = x := by
  induction x with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨⟨k,f,l,g⟩,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨u,v⟩ := ih rest
    unfold compact at *
    simp only [List.map_cons,List.filter_cons,k,l,ite_true,f,g,u,v,and_self]

theorem canonical (x : Bytes) : Spells (base64 x) x ∧ Spells ((base64 x).map url) x := by
  have eq := unchanged (alphabet x)
  exact ⟨⟨[],by simp,by simp [eq.1]⟩,⟨[],by simp,by simp [eq.2]⟩⟩

theorem stripped (h : Spells (wire ++ rest) raw) (padding : ∀ b ∈ rest, b = 61) :
    Spells wire raw := by
  obtain ⟨pad,same,eq⟩ := h
  have fixed : compact rest = rest := by
    apply (unchanged _).1
    intro b mem
    rw [padding b mem]
    unfold stable
    decide
  rw [append,fixed,List.append_assoc] at eq
  exact ⟨rest ++ pad,by intro b h; exact (List.mem_append.mp h).elim (padding b) (same b),eq⟩

theorem wrap (h : Spells (l ++ r) raw) (space : ∀ b ∈ w, keep b = false) :
    Spells (l ++ w ++ r) raw := by
  have empty : compact w = [] := by simpa [compact] using space
  simpa only [Spells,append,empty,List.append_nil] using h

theorem retained (spelling : Spells wire raw) (unpadded : (61 : UInt8) ∉ w)
    (h : List.IsInfix w (base64 raw)) : List.IsInfix w (compact wire) := by
  obtain ⟨pad,same,eq⟩ := spelling
  rw [← eq,List.infix_append_iff] at h
  rcases h with done | suffix | ⟨a,b,rfl,tail,head⟩
  · exact done
  · cases w with
    | nil => simp
    | cons x xs =>
      have m := same x (suffix.subset List.mem_cons_self)
      exact False.elim (unpadded (m ▸ List.mem_cons_self))
  · cases b with
    | nil => simpa using tail.isInfix
    | cons x xs =>
      have m := same x (head.subset List.mem_cons_self)
      exact False.elim (unpadded (List.mem_append_right _ (by simp [m])))

end SoraSwap.SeedCompact
