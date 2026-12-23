/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Privacy

/-! One scan over mixed binary diagnostics. A quoted field can follow
    arbitrary header bytes, or span several successful reads. -/
namespace SoraSwap.OutputEscapes

open Privacy (Bytes)

def digit (b : UInt8) : Option Nat :=
  let n := b.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 65 ≤ n && n ≤ 70 then some (n - 55)
  else if 97 ≤ n && n ≤ 102 then some (n - 87)
  else none

def unit : Bytes → Option Nat
  | 117 :: a :: b :: c :: d :: _ => do
    return (← digit a)*4096 + (← digit b)*256 + (← digit c)*16 + (← digit d)
  | _ => none

def short : UInt8 → Option UInt8
  | 34 => some 34
  | 47 => some 47
  | 92 => some 92
  | 98 => some 8
  | 102 => some 12
  | 110 => some 10
  | 114 => some 13
  | 116 => some 9
  | _ => none

def scalar (n : Nat) : Bytes := (String.singleton (Char.ofNat n)).toUTF8.data.toList

def combine (hi lo : Nat) := 65536 + (hi - 55296) * 1024 + (lo - 56320)

def unicode (xs : Bytes) : Nat × Bytes :=
  match unit xs with
  | none => (0,[92])
  | some n =>
    if n < 55296 ∨ 57344 ≤ n then (5, scalar n)
    else
      match xs.drop 5 with
      | 92 :: rest =>
        match unit rest with
        | some lo =>
          if n < 56320 ∧ 56320 ≤ lo ∧ lo < 57344 then (11, scalar (combine n lo))
          else (5,92 :: xs.take 5)
        | none => (5,92 :: xs.take 5)
      | _ => (5,92 :: xs.take 5)

-- The only recognized escape containing a quote ends at that quote.
-- The count is the number of additional bytes consumed after b.
def next (b : UInt8) (xs : Bytes) : Nat × Bytes :=
  if b = 92 then
    match xs.head?.bind short with
    | some v => (1,[v])
    | none => unicode xs
  else (0,[b])

def run : Nat → Bytes → Bytes
  | 0, _ | _, [] => []
  | n+1, b :: rest =>
    let r := next b rest
    r.2 ++ run n (rest.drop r.1)

def decode (bs : Bytes) := run bs.length bs

private theorem digit_bounds {d n} (ok : digit d = some n) :
    34 ≠ d ∧ n < 16 := by
  constructor
  · intro eq
    subst d
    simp [digit] at ok
  · unfold digit at ok
    dsimp at ok
    split at ok
    · simp_all only [Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq]
      omega
    · split at ok
      · simp_all only [Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq]
        omega
      · split at ok
        · simp_all only [Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq]
          omega
        · contradiction

private theorem unit_facts {xs v} (ok : unit xs = some v) :
    34 ∉ xs.take 5 ∧ v < 65536 ∧ 5 ≤ xs.length := by
  unfold unit at ok
  split at ok
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨a,ha,b,hb,c,hc,d,hd,eq⟩ := ok
    have A := digit_bounds ha
    have B := digit_bounds hb
    have C := digit_bounds hc
    have D := digit_bounds hd
    exact ⟨by simp [A.1,B.1,C.1,D.1], by omega, by simp⟩
  · contradiction

theorem single_scalar {xs n} (ok : unit xs = some n) (bmp : n < 55296 ∨ 57344 ≤ n) :
    (Char.ofNat n).toNat = n := by
  have bound := (unit_facts ok).2.1
  have good : n.isValidChar := by unfold Nat.isValidChar; omega
  rw [Char.ofNat, dite_eq_left good]
  rfl

theorem pair_scalar {hi lo : Nat} (first : 55296 ≤ hi ∧ hi < 56320)
    (last : 56320 ≤ lo ∧ lo < 57344) :
    (Char.ofNat (combine hi lo)).toNat = combine hi lo := by
  have good : (combine hi lo).isValidChar := by unfold Nat.isValidChar combine; omega
  rw [Char.ofNat, dite_eq_left good]
  rfl

private theorem scalar_bound (n : Nat) : (scalar n).length ≤ 4 := by
  rw [scalar, Array.length_toList, ByteArray.size_data]
  change (String.singleton (Char.ofNat n)).utf8ByteSize ≤ 4
  rw [String.utf8ByteSize_singleton]
  exact Char.utf8Size_le_four _

private theorem unicode_size (xs : Bytes) :
    (unicode xs).2.length + (xs.drop (unicode xs).1).length ≤ xs.length + 1 := by
  unfold unicode
  split
  · simp [Nat.add_comm]
  · rename_i n ok
    have len := (unit_facts ok).2.2
    split
    · simp only [List.length_drop]
      have := scalar_bound n
      omega
    · split
      · rename_i rest eq
        split
        · rename_i lo low
          split
          · simp only [List.length_drop]
            have := scalar_bound (combine n lo)
            omega
          · simp only [List.length_cons,List.length_take,List.length_drop]
            omega
        · simp only [List.length_cons,List.length_take,List.length_drop]
          omega
      · simp only [List.length_cons,List.length_take,List.length_drop]
        omega

private theorem next_size (b : UInt8) (xs : Bytes) :
    (next b xs).2.length + (xs.drop (next b xs).1).length ≤ xs.length + 1 := by
  unfold next
  split
  · split
    · simp only [List.length_cons,List.length_nil,List.length_drop]
      omega
    · exact unicode_size _
  · simp [Nat.add_comm]

/-- The extra search buffer is bounded by the raw diagnostic limit,
    including for malformed or truncated escapes. -/
theorem run_size (fuel : Nat) (xs : Bytes) : (run fuel xs).length ≤ xs.length := by
  induction fuel generalizing xs with
  | zero => simp [run]
  | succ n ih =>
    cases xs with
    | nil => simp [run]
    | cons b bs =>
      simp only [run,List.length_append,List.length_cons]
      exact Nat.le_trans (Nat.add_le_add_left (ih _) _) (next_size b bs)

theorem decode_size (xs : Bytes) : (decode xs).length ≤ xs.length := run_size _ _

theorem unicode_boundary (xs : Bytes) : 34 ∉ xs.take (unicode xs).1 := by
  unfold unicode
  split
  · simp
  · rename_i n ok
    have single := (unit_facts ok).1
    split
    · exact single
    · split
      · rename_i rest eq
        split
        · rename_i lo low
          split
          · change 34 ∉ xs.take (5 + 6)
            rw [List.take_add, eq]
            simp [single, (unit_facts low).1]
          · exact single
        · exact single
      · exact single

theorem boundary (b : UInt8) (xs tail : Bytes) :
    (next b (xs ++ 34 :: tail)).1 ≤ xs.length + 1 := by
  unfold next
  split
  · split
    · simp
    · apply Nat.le_of_not_lt
      intro too
      apply unicode_boundary (xs ++ 34 :: tail)
      rw [List.take_append,List.take_cons (by omega)]
      simp
  · simp

theorem reach (n : Nat) (xs tail : Bytes) (enough : xs.length + 1 + tail.length ≤ n) :
    ∃ pre fuel, tail.length ≤ fuel ∧
      run n (xs ++ 34 :: tail) = pre ++ run fuel tail := by
  induction n generalizing xs with
  | zero => omega
  | succ n ih =>
    cases xs with
    | nil =>
      refine ⟨[34],n,by omega,?_⟩
      rw [List.nil_append,run]
      rfl
    | cons b bs =>
      simp only [List.length_cons] at enough
      let r := next b (bs ++ 34 :: tail)
      have h : r.1 ≤ bs.length + 1 := boundary b bs tail
      rw [List.cons_append,run]
      change ∃ pre fuel, tail.length ≤ fuel ∧
        r.2 ++ run n ((bs ++ 34 :: tail).drop r.1) = pre ++ run fuel tail
      by_cases k : r.1 ≤ bs.length
      · obtain ⟨pre,fuel,bound,eq⟩ := ih (bs.drop r.1) (by simp; omega)
        refine ⟨r.2 ++ pre,fuel,bound,?_⟩
        rw [List.drop_append_of_le_length k,eq,List.append_assoc]
      · refine ⟨r.2,n,by omega,?_⟩
        rw [show r.1 = bs.length + 1 by omega,List.drop_append]
        simp [List.drop_of_length_le (l := bs) (i := bs.length + 1) (by omega)]

/-- Each piece has an unambiguous end independent of the following
    bytes. A literal may be an individual byte of a UTF-8 sequence. -/
inductive Encoded : Bytes → Bytes → Prop
  | nil : Encoded [] []
  | cons {b : UInt8} {extra value wire plain : Bytes}
      (step : ∀ t : Bytes, next b (extra ++ t) = (extra.length, value))
      (rest : Encoded wire plain) :
      Encoded (b :: (extra ++ wire)) (value ++ plain)

variable {wire plain : Bytes} {a b c d e f g h : UInt8}

theorem literal (x : UInt8) (ok : x ≠ 92) (rest : Encoded wire plain) :
    Encoded (x :: wire) (x :: plain) :=
  Encoded.cons (extra := []) (value := [x]) (fun _ => by simp [next,ok]) rest

theorem simple (code v : UInt8) (ok : short code = some v) (rest : Encoded wire plain) :
    Encoded (92 :: code :: wire) (v :: plain) :=
  Encoded.cons (extra := [code]) (value := [v]) (fun _ => by simp [next,ok]) rest

def Hex (a b c d : UInt8) (n : Nat) :=
  unit [117,a,b,c,d] = some n

private theorem read_hex {n} (digits : Hex a b c d n) (rest : Bytes) :
    unit (117 :: a :: b :: c :: d :: rest) = some n := digits

theorem single {n} (digits : Hex a b c d n) (valid : n < 55296 ∨ 57344 ≤ n)
    (rest : Encoded wire plain) :
    Encoded (92 :: 117 :: a :: b :: c :: d :: wire) (scalar n ++ plain) := by
  apply Encoded.cons (extra := [117,a,b,c,d]) _ rest
  intro t
  simp [next,short,unicode,read_hex digits,valid]

theorem surrogate {hi lo} (high : Hex a b c d hi) (low : Hex e f g h lo)
    (first : 55296 ≤ hi ∧ hi < 56320) (last : 56320 ≤ lo ∧ lo < 57344)
    (rest : Encoded wire plain) :
    Encoded (92 :: 117 :: a :: b :: c :: d :: 92 :: 117 :: e :: f :: g :: h :: wire)
      (scalar (combine hi lo) ++ plain) := by
  apply Encoded.cons (extra := [117,a,b,c,d,92,117,e,f,g,h]) _ rest
  intro t
  have pair : ¬ (hi < 55296 ∨ 57344 ≤ hi) := by omega
  simp [next,short,unicode,read_hex high,read_hex low,pair,first.2,last.1,last.2]

theorem emitted (ok : Encoded wire plain) (n : Nat) (tail : Bytes)
    (enough : wire.length ≤ n) :
    ∃ suffix, run n (wire ++ tail) = plain ++ suffix := by
  induction ok generalizing n with
  | nil => exact ⟨_,rfl⟩
  | @cons x extra value wire plain step _ ih =>
    simp only [List.length_cons,List.length_append] at enough
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨suffix,eq⟩ := ih n (by omega)
      refine ⟨suffix,?_⟩
      rw [List.cons_append,List.append_assoc,run,step]
      simp [eq]

theorem quoted (ok : Encoded wire plain) (raw : Bytes)
    (field : List.IsInfix (34 :: wire) raw) :
    List.IsInfix plain (decode raw) := by
  obtain ⟨pre,post,rfl⟩ := field
  unfold decode
  rw [List.append_assoc,List.cons_append]
  obtain ⟨front,fuel,le,eq⟩ := reach (pre ++ 34 :: (wire ++ post)).length pre (wire ++ post)
    (by simp; omega)
  rw [eq]
  obtain ⟨suffix,h⟩ := emitted ok fuel post (by simp at le; omega)
  exact ⟨front,suffix,by rw [h,List.append_assoc]⟩

end SoraSwap.OutputEscapes
