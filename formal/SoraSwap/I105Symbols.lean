/- SPDX-License-Identifier: Apache-2.0 -/
import Std

/-!
I105 digit spelling and the six Bech32m values over the original account
bytes. The chain sentinel is outside the checksum. Character positions
count Unicode scalars, including the two historical kana ヰ and ヱ.
-/
namespace SoraSwap.I105Symbols
namespace Projection

def alphabet : List Char :=
  "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toList ++
  "ｲﾛﾊﾆﾎﾍﾄﾁﾘﾇﾙｦﾜｶﾖﾀﾚｿﾂﾈﾅﾗﾑｳヰﾉｵｸﾔﾏｹﾌｺｴﾃｱｻｷﾕﾒﾐｼヱﾋﾓｾｽ".toList

/-- The total encoder marks out-of-domain digits with a rejected character. -/
def symbol (d : Nat) : Char := if h : d < alphabet.length then alphabet[d] else '?'

def symbols (ds : List Nat) : List Char := ds.map symbol

def read : List Char → Option (List Nat)
  | [] => some []
  | c :: cs =>
    let d := alphabet.idxOf c
    if d < alphabet.length then (read cs).map (d :: ·) else none

/-- BytesToValues with a residual buffer of fewer than five bits between
    bytes. A byte can complete one or two groups, high bits first. -/
def values (buffer bits : Nat) : List UInt8 → List Nat
  | [] => if bits = 0 then [] else [(buffer <<< (5 - bits)) &&& 0x1f]
  | b :: bs =>
    let full := (buffer <<< 8) ||| b.toNat
    let remaining := bits + 8 - 5
    let first := (full >>> remaining) &&& 0x1f
    let tail := full &&& ((1 <<< remaining) - 1)
    if remaining < 5 then first :: values tail remaining bs
    else
      let left := remaining - 5
      first :: ((tail >>> left) &&& 0x1f) :: values (tail &&& ((1 <<< left) - 1)) left bs

def generators : List Nat := [0x3b6a57b2, 0x26508e6d, 0x1ea119fa, 0x3d4233dd, 0x2a1462b3]

def input (state value : Nat) : Nat :=
  let top := state >>> 25
  let next := ((state &&& 0x01ffffff) <<< 5) ^^^ value
  generators.zipIdx.foldl (fun acc (g, i) =>
    if ((top >>> i) &&& 1) = 1 then acc ^^^ g else acc) next

def checksum (bs : List UInt8) : List Nat :=
  let hrp := "snx".toList.map Char.toNat
  let expanded := hrp.map (· >>> 5) ++ [0] ++ hrp.map (· &&& 0x1f)
  let data := expanded ++ values 0 0 bs ++ List.replicate 6 0
  let residue := data.foldl input 1 ^^^ 0x2bc830a3
  (List.range 6).map fun i => (residue >>> (5 * (5 - i))) &&& 0x1f

end Projection
export Projection (symbols read checksum)
open Projection (alphabet symbol values)

theorem alphabet_length : alphabet.length = 105 := by decide +kernel
theorem distinct : alphabet.Nodup := by decide +kernel

theorem symbols_length (ds : List Nat) : (symbols ds).length = ds.length :=
  List.length_map symbol

theorem symbols_append (ds es : List Nat) : symbols (ds ++ es) = symbols ds ++ symbols es :=
  List.map_append

theorem read_symbols (ds : List Nat) (bound : ∀ d ∈ ds, d < 105) :
    read (symbols ds) = some ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have h : d < alphabet.length := alphabet_length.symm ▸ bound d (.head _)
    have idx : alphabet.idxOf (symbol d) = d := by
      rw [symbol, dite_eq_left h, distinct.idxOf_getElem d h]
    change read (symbol d :: symbols ds) = _
    simp only [read, idx, ite_eq_left h, ih (fun x hx => bound x (.tail d hx))]
    rfl

/-- Every successful decoding has bounded digits and preserves exact spelling. -/
theorem read_ok {cs : List Char} {ds : List Nat} (ok : read cs = some ds) :
    (∀ d ∈ ds, d < 105) ∧ symbols ds = cs := by
  induction cs generalizing ds with
  | nil => simp [read] at ok; subst ds; exact ⟨by simp, rfl⟩
  | cons c cs ih =>
    simp only [read] at ok
    split at ok
    · rename_i h
      obtain ⟨tail, rest, rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨bounded, same⟩ := ih rest
      refine ⟨List.forall_mem_cons.mpr ⟨by rwa [← alphabet_length], bounded⟩, ?_⟩
      change symbol (alphabet.idxOf c) :: symbols tail = _
      rw [symbol, dite_eq_left h, List.getElem_idxOf h, same]
    · contradiction

theorem values_length (bs : List UInt8) (buffer bits : Nat) (small : bits < 5) :
    (values buffer bits bs).length = (8 * bs.length + bits + 4) / 5 := by
  induction bs generalizing buffer bits with
  | nil => simp only [values, List.length_nil]; split <;> simp <;> omega
  | cons b bs ih =>
    simp only [values, List.length_cons]
    split <;> simp only [List.length_cons] <;> rw [ih _ _ (by omega)] <;> omega

theorem checksum_length (bs : List UInt8) : (checksum bs).length = 6 := by
  simp [checksum]

theorem checksum_five_bits (bs : List UInt8) : ∀ d ∈ checksum bs, d < 32 := by
  intro d mem
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
  exact Nat.lt_succ_of_le Nat.and_le_right

theorem checksum_lt (bs : List UInt8) : ∀ d ∈ checksum bs, d < 105 :=
  fun d mem => Nat.lt_trans (checksum_five_bits bs d mem) (by decide)

end SoraSwap.I105Symbols
