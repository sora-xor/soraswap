/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.LineDecoding

/-!
A write can stop inside an escape. When the decoder restarts on just
the emitted bytes it copies that unfinished escape literally. All
earlier steps are unchanged, even for malformed input.
-/
namespace SoraSwap.OutputCuts
open Privacy (Bytes)
open OutputEscapes (decode next unit unicode short digit)
open LineDecoding (decode_cons)

variable {x y : Bytes} {n : Nat}

private theorem unit_prefix (x y : Bytes) (len : 5 ≤ x.length) :
    unit (x ++ y) = unit x := by
  rcases x with _ | ⟨u,_ | ⟨_,_ | ⟨_,_ | ⟨_,_ | ⟨_,_⟩⟩⟩⟩⟩ <;> try contradiction
  by_cases h : u = 117
  · subst u; rfl
  · simp [unit,h]

private theorem digits (ok : unit x = some n) :
    5 ≤ x.length ∧ 92 ∉ x.take 5 ∧ x.head? = some 117 := by
  unfold unit at ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨a,ha,b,hb,c,hc,d,hd,_⟩ := ok
    have neq {u k} (h : digit u = some k) : 92 ≠ u := by rintro rfl; contradiction
    simp [neq ha, neq hb, neq hc, neq hd]
  · contradiction

private theorem too_short (few : x.length < 5) : unit x = none := by
  cases h : unit x with
  | none => rfl
  | some n => exact False.elim (Nat.not_le_of_gt few (digits h).1)

private theorem unchanged (plain : 92 ∉ x) : decode x = x := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.mem_cons,not_or] at plain
    rw [decode_cons]
    simp [next,Ne.symm plain.1,ih plain.2]

private theorem unfinished (complete : unit (x ++ y) = some n) (few : x.length < 5) :
    decode (92 :: x) = 92 :: x := by
  obtain ⟨_,no,head⟩ := digits complete
  have literal : 92 ∉ x := by
    rw [List.take_append,List.take_of_length_le (by omega : x.length ≤ 5)] at no
    exact fun h => no (List.mem_append_left _ h)
  have a : x.head?.bind short = none := by
    cases x with
    | nil => rfl
    | cons b bs =>
      simp at head
      subst b
      rfl
  rw [decode_cons]
  simp [next,a,unicode,too_short few,unchanged literal]

private theorem unicode_cut (x y : Bytes) :
    let r := unicode (x ++ y)
    (r.1 ≤ x.length ∧ r = unicode x) ∨
    (x.length < r.1 ∧ r.1 ≤ 11 ∧ decode (92 :: x) = 92 :: x) := by
  by_cases size : 5 ≤ x.length
  · unfold unicode
    rw [unit_prefix x y size,List.take_append_of_le_length size,List.drop_append_of_le_length size]
    cases high : unit x with
    | none => exact .inl ⟨Nat.zero_le _,rfl⟩
    | some n =>
      dsimp only
      split
      · exact .inl ⟨size,rfl⟩
      · rename_i surrogate
        have len := congrArg List.length (List.take_append_drop 5 x)
        rw [List.length_append,List.length_take,Nat.min_eq_left size] at len
        cases tail : x.drop 5 with
        | nil =>
          rw [tail] at len
          have seen : decode (92 :: x) = 92 :: x := by
            rw [decode_cons]
            simp only [next,ite_true,(digits high).2.2,Option.bind_some]
            change (unicode x).2 ++ decode (x.drop (unicode x).1) = _
            simp [unicode,high,surrogate,tail,List.take_of_length_le (show x.length ≤ 5 by simp at len;omega),decode,OutputEscapes.run]
          simp only [List.nil_append]
          split
          · split
            · split
              · exact .inr ⟨by simp at len; simp [len.symm],Nat.le_refl _,seen⟩
              · exact .inl ⟨size,rfl⟩
            · exact .inl ⟨size,rfl⟩
          · exact .inl ⟨size,rfl⟩
        | cons u rest =>
          rw [tail,List.length_cons] at len
          by_cases slash : u = 92
          · subst u
            simp only [List.cons_append]
            by_cases enough : 5 ≤ rest.length
            · rw [unit_prefix rest y enough]
              cases unit rest with
              | none => exact .inl ⟨size,rfl⟩
              | some k =>
                dsimp only
                split
                · exact .inl ⟨by simp;omega,rfl⟩
                · exact .inl ⟨size,rfl⟩
            · have few := Nat.lt_of_not_le enough
              rw [too_short few]
              cases low : unit (rest ++ y) with
              | none => exact .inl ⟨size,rfl⟩
              | some k =>
                dsimp only
                split
                · refine .inr ⟨by simp; omega,Nat.le_refl _,?_⟩
                  rw [decode_cons]
                  simp only [next,ite_true,(digits high).2.2,Option.bind_some]
                  change (unicode x).2 ++ decode (x.drop (unicode x).1) = _
                  simp only [unicode,high,ite_eq_right surrogate,tail,too_short few,
                    unfinished low few,List.cons_append]
                  rw [← tail,List.take_append_drop]
                · exact .inl ⟨size,rfl⟩
          · simp [slash,size]
  · have few := Nat.lt_of_not_le size
    cases found : unit (x ++ y) with
    | none => simp [unicode,found,too_short few]
    | some n =>
      right
      refine ⟨?_,?_,unfinished found few⟩ <;>
        simp only [unicode,found] <;> repeat' split
      all_goals simp only; omega

theorem cut (b : UInt8) (x y : Bytes) :
    let r := next b (x ++ y)
    (r.1 ≤ x.length ∧ r = next b x) ∨
    (b = 92 ∧ x.length < r.1 ∧ r.1 ≤ 11 ∧ decode (b :: x) = b :: x) := by
  by_cases slash : b = 92
  · subst b
    cases x with
    | nil =>
      cases y with
      | nil => exact .inl ⟨Nat.le_refl _,rfl⟩
      | cons u rest =>
        simp only [next,ite_true,List.nil_append,List.head?_cons,Option.bind_some,
          List.head?_nil,Option.bind_none,true_and]
        cases short u with
        | some v => exact .inr ⟨by simp,by simp,rfl⟩
        | none => exact unicode_cut [] (u :: rest)
    | cons u rest =>
      simp only [next,ite_true,List.cons_append,List.head?_cons,Option.bind_some,true_and]
      cases short u with
      | some v => exact .inl ⟨by simp,rfl⟩
      | none => exact unicode_cut (u :: rest) y
  · exact .inl (by simp [next,slash])

/-- Check the longest proper prefix of the current escape, which includes
    every shorter cut. No additional byte can be exposed by a shorter cut. -/
def scan (test : Bytes → Bytes → Bool) (prior : Bytes) : Bytes → Bool
  | [] => true
  | b :: xs =>
    let step := next b xs
    (step.1 == 0 || test prior ((b :: xs).take step.1)) &&
      scan test (prior ++ step.2) (xs.drop step.1)
termination_by xs => xs.length
decreasing_by simp; omega

def separates (f : UInt8 → UInt8) (word l r : Bytes) :=
  ∀ a z : Bytes, a ≠ [] → z ≠ [] → word = a ++ z →
    List.IsSuffix a (l.map f) → ¬ List.IsPrefix z (r.map f)

def absent (f : UInt8 → UInt8) (word raw : Bytes) :=
  ¬ List.IsInfix word (raw.map f)

variable {test : Bytes → Bytes → Bool} {f : UInt8 → UInt8} {word l r : Bytes}

theorem append (left : absent f word l) (right : absent f word r)
    (sep : separates f word l r) : absent f word (l ++ r) := by
  unfold absent
  rw [List.map_append,List.infix_append_iff]
  rintro (h | h | ⟨a,z,eq,tail,front⟩)
  · exact left h
  · exact right h
  · by_cases empty : a = []
    · rw [empty,List.nil_append] at eq
      exact right (eq.symm ▸ front.isInfix)
    by_cases last : z = []
    · rw [last,List.append_nil] at eq
      exact left (eq.symm ▸ tail.isInfix)
    exact sep a z empty last eq tail front

theorem restrict (ok : absent f word y) (small : List.IsInfix x y) : absent f word x :=
  fun found => ok (found.trans (small.map f))

/-- A passing boundary check plus both complete scans protects a
    freshly decoded prefix, regardless of the number of short writes. -/
theorem prefix_safe (boundary : ∀ a z, z.head? = some 92 → z.length ≤ 11 →
      test a z = true → separates f word a z)
    (prior x y : Bytes) (raw : absent f word (x ++ y))
    (complete : absent f word (prior ++ decode (x ++ y)))
    (checked : scan test prior (x ++ y) = true) :
    absent f word (prior ++ decode x) := by
  cases hx : x with
  | nil =>
    change absent f word (prior ++ [])
    rw [List.append_nil]
    exact restrict complete (List.prefix_append _ _).isInfix
  | cons b xs =>
    rw [hx] at raw complete checked
    rw [List.cons_append, scan, Bool.and_eq_true] at checked
    rw [List.cons_append,decode_cons,← List.append_assoc] at complete
    rcases cut b xs y with ⟨fits,same⟩ | ⟨rfl,less,bound,unchanged⟩
    · have tail := checked.2
      rw [List.drop_append_of_le_length fits] at tail complete
      have suffix : List.IsInfix (xs.drop (next b (xs ++ y)).1 ++ y) ((b :: xs) ++ y) := by
        rw [List.cons_append,← List.drop_append_of_le_length fits]
        exact ((List.drop_suffix _ _).trans (List.suffix_cons _ _)).isInfix
      rw [decode_cons,← same,← List.append_assoc]
      exact prefix_safe boundary _ _ _ (restrict raw suffix) complete tail
    · rw [unchanged]
      have base := restrict complete
        ((List.prefix_append prior _).trans (List.prefix_append _ _)).isInfix
      refine append base (restrict raw (List.prefix_append _ _).isInfix) ?_
      have size : (92 :: xs).length ≤ (next 92 (xs ++ y)).1 := less
      have useful := checked.1
      rw [Bool.or_eq_true,beq_iff_eq] at useful
      let z := (92 :: (xs ++ y)).take (next 92 (xs ++ y)).1
      have first : List.IsPrefix (92 :: xs) z := by
        unfold z
        rw [← List.cons_append,List.take_append,List.take_of_length_le size]
        exact List.prefix_append _ _
      have ok := boundary prior z (by
        obtain ⟨t,e⟩ := first
        rw [← e];rfl) (by simp only [z,List.length_take]; omega)
        (useful.resolve_left (by omega))
      exact fun a u ha hu e s right => ok a u ha hu e s (right.trans (first.map f))
termination_by x.length
decreasing_by simp [hx]; omega

/-- A cut inside a recognized escape starts with a backslash and is
    at most eleven bytes long. Only nonempty splits need checking. -/
def candidates (needle : Bytes) := (List.range 11).filterMap fun i =>
  let pos := needle.length - (i+1)
  let right := needle.drop pos
  if 0 < pos && right.head? == some 92 then some (needle.take pos,right) else none

theorem candidate {a z : Bytes} :
    (a,z) ∈ candidates word ↔ word = a ++ z ∧ a ≠ [] ∧ z.head? = some 92 ∧ z.length ≤ 11 := by
  simp only [candidates,List.mem_filterMap,List.mem_range]
  constructor
  · rintro ⟨i,bound,hit⟩
    split at hit <;> try contradiction
    rename_i guard
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at guard
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
    exact ⟨(List.take_append_drop ..).symm,by
      intro h
      have len := congrArg List.length h
      simp at len
      omega,guard.2,by simp; omega⟩
  · rintro ⟨rfl,left,head,bound⟩
    have len : 0 < z.length := by cases z <;> simp_all
    refine ⟨z.length-1,by omega,?_⟩
    have pos : (a ++ z).length - (z.length - 1 + 1) = a.length := by
      rw [List.length_append]; omega
    have nonzero := List.length_pos_iff.mpr left
    simp only [pos,List.take_left,List.drop_left]
    simp [nonzero,head]

def crosses (l r : Bytes) (p : Bytes × Bytes) :=
  decide (List.IsSuffix p.1 l ∧ List.IsPrefix p.2 r)

def clear (words : List Bytes) (l r : Bytes) :=
  !(words.flatMap candidates).any (crosses l r)

theorem clear_iff {words : List Bytes} :
    clear words l r = true ↔
      ∀ w ∈ words, ∀ a z : Bytes, w = a ++ z → a ≠ [] → z.head? = some 92 → z.length ≤ 11 →
        List.IsSuffix a l → ¬ List.IsPrefix z r := by
  simp only [clear,Bool.not_eq_true',List.any_eq_false, List.mem_flatMap]
  constructor
  · intro ok w hw a z eq left slash len tail front
    have no := ok (a,z) ⟨w,hw,candidate.mpr ⟨eq,left,slash,len⟩⟩
    simp [crosses,tail,front] at no
  · rintro ok ⟨a,z⟩ ⟨w,hw,hit⟩
    obtain ⟨eq,left,slash,len⟩ := candidate.mp hit
    simpa [crosses] using ok w hw a z eq left slash len

theorem checked {words : List Bytes} (mem : word ∈ words)
    (slash : r.head? = some 92) (size : r.length ≤ 11)
    (ok : clear words l r = true) : separates id word l r := by
  intro a z left right eq tail front
  rw [List.map_id] at tail front
  have h : z.head? = some 92 := by
    obtain ⟨xs,rfl⟩ := front
    cases z <;> simp_all
  exact clear_iff.mp ok word mem _ _ eq left h (Nat.le_trans front.length_le size) tail front

theorem ordinary (stable : f 92 = 92) (avoids : 92 ∉ word)
    (slash : r.head? = some 92) : separates f word l r := by
  intro a z _ right eq _ front
  apply avoids
  rw [eq]
  apply List.mem_append_right
  have h : z.head? = some 92 := by
    have whole : (r.map f).head? = some 92 := by simp [slash,stable]
    obtain ⟨xs,eq⟩ := front
    rw [← eq] at whole
    cases z with
    | nil => contradiction
    | cons => exact whole
  cases z with
  | nil => contradiction
  | cons b bs => simp at h; simp [h]

theorem consumed (b : UInt8) (xs : Bytes) : (next b xs).1 ≤ xs.length := by
  unfold next
  split
  · split
    · rename_i some
      cases xs <;> simp_all
    · unfold unicode
      cases h : unit xs with
      | none => exact Nat.zero_le _
      | some val =>
        have fit := (digits h).1
        dsimp only
        split
        · exact fit
        · split
          · rename_i rest eq
            split
            · rename_i v found
              have enough := (digits found).1
              have len := congrArg List.length eq
              simp only [List.length_drop,List.length_cons] at len
              split <;> simp only <;> omega
            · exact fit
          · exact fit
  · exact Nat.zero_le _

/-- The additional checks never reject a stream if all decoded
    prefixes exclude the specified complete byte strings. -/
theorem sufficient {words : List Bytes} (prior x : Bytes)
    (safe : ∀ p, List.IsPrefix p x → ∀ w ∈ words, ¬ List.IsInfix w (prior ++ decode p)) :
    scan (clear words) prior x = true := by
  cases hx : x with
  | nil => simp [scan]
  | cons b bs =>
    rw [hx] at safe
    let n := (next b bs).1
    have fits : n ≤ bs.length := consumed b bs
    rw [scan,Bool.and_eq_true]
    constructor
    · rw [Bool.or_eq_true,beq_iff_eq]
      by_cases zero : n = 0
      · exact Or.inl zero
      right
      apply clear_iff.mpr
      intro w hw a z eq _ _ _ tail front
      let p := bs.take (n-1)
      have short : p.length < n := by simp [p];omega
      have split : p ++ bs.drop (n-1) = bs := List.take_append_drop ..
      have cases' := cut b p (bs.drop (n-1))
      rw [split] at cases'
      have literal := (cases'.resolve_left (fun h => Nat.not_le_of_gt short h.1)).2.2.2
      have no := safe (b::p) ⟨bs.drop (n-1),by rw [List.cons_append,split]⟩ w hw
      rw [literal,List.infix_append_iff] at no
      have length : n = (n-1)+1 := by omega
      change List.IsPrefix z (List.take n (b::bs)) at front
      rw [length,List.take_succ_cons] at front
      exact no (.inr (.inr ⟨a,z,eq,tail,front⟩))
    · apply sufficient
      rintro p ⟨ys,eq⟩ w hw
      have split : bs.take n ++ p ++ ys = bs := by rw [List.append_assoc,eq,List.take_append_drop]
      have cases' := cut b (bs.take n ++ p) ys
      rw [split] at cases'
      have long : n ≤ (bs.take n ++ p).length := by simp; omega
      have same := (cases'.resolve_right (fun h => Nat.not_lt_of_ge long h.2.1)).2
      have no := safe (b :: (bs.take n ++ p)) ⟨ys,by rw [List.cons_append,split]⟩ w hw
      rw [decode_cons,← same,← List.append_assoc] at no
      have rest : (bs.take n ++ p).drop n = p := by
        rw [List.drop_append_of_le_length (by simp [fits]),List.drop_take_self,List.nil_append]
      rw [show (next b bs).1 = n from rfl,rest] at no
      exact no
termination_by x.length
decreasing_by simp [hx]; omega

end SoraSwap.OutputCuts
