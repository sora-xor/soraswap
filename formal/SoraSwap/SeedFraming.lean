/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SeedBlocks

/-! Derive the complete Base64 fragments of a known signer seed when
the encoded payload may contain other bytes before and after the seed.
The edge digits depend on a bounded number of neighboring bits. -/
namespace SoraSwap.SeedFraming
open Privacy (Bytes)
open SigningBoundary (Seed)
open SeedEcho.Projection (base64)
open SignatureEncoding (emit)

def piece (k : Seed) (r p s : Nat) :=
  ((base64 (List.replicate r p.toUInt8 ++ k.val ++
    [(s * (if r = 0 then 64 else 16)).toUInt8])).drop r).take (if r = 2 then 44 else 43)

def patterns (k : Seed) : List Bytes :=
  [0,1,2].flatMap fun r => (List.range (if r = 0 then 1 else if r = 1 then 4 else 16)).flatMap
    fun p => (List.range (if r = 0 then 4 else if r = 1 then 1 else 16)).map fun s => piece k r p s

private def slot (n : Nat) : UInt8 := (SignatureEncoding.digit n).toNat.toUInt8

private theorem one (x : UInt8) : base64 [x] =
    [slot (x.toNat / 4),slot (x.toNat % 4 * 16),61,61] := by
  simp only [base64,SignatureEncoding.encode,String.toList_ofList]
  rfl

private theorem two (x y : UInt8) : base64 [x,y] = [slot (x.toNat / 4),
    slot (x.toNat % 4 * 16 + y.toNat / 16),slot (y.toNat % 16 * 4),61] := by
  simp only [base64,SignatureEncoding.encode,String.toList_ofList]
  rfl

private theorem three (x y z : UInt8) (xs : Bytes) :
    base64 (x::y::z::xs) =
      slot (x.toNat / 4) :: slot (x.toNat % 4 * 16 + y.toNat / 16) ::
      slot (y.toNat % 16 * 4 + z.toNat / 64) :: slot (z.toNat % 64) :: base64 xs := by
  simp only [base64,SignatureEncoding.encode,String.toList_ofList]
  rfl

private theorem alphabet {v : UInt8} (hv : v = 61 ∨ v = 92) (n : Nat) : v ≠ slot n := by
  by_cases small : n < 63
  · exact (show ∀ j : Fin 63, (61 : UInt8) ≠ slot j.val ∧ (92 : UInt8) ≠ slot j.val by
      decide +kernel) ⟨n,small⟩ |>.elim fun a b => hv.elim (· ▸ a) (· ▸ b)
  · have last : slot n = 47 := by
      simp only [slot,SignatureEncoding.digit,ite_eq_right (by omega : ¬ n < 26),
        ite_eq_right (by omega : ¬ n < 52),ite_eq_right (by omega : ¬ n < 62),
        ite_eq_right (by omega : n ≠ 62)]
      decide
    rw [last]
    rcases hv with rfl | rfl <;> decide

private theorem shorter {v : UInt8} {n m : Nat} {x : Bytes} (h : n ≤ m)
    (no : v ∉ x.take m) : v ∉ x.take n := by
  intro hit
  apply no
  apply (List.take_prefix n _).subset
  rwa [List.take_take,Nat.min_eq_left h]

private theorem body {v : UInt8} (hv : v = 61 ∨ v = 92) (x : Bytes) (n : Nat)
    (h : 3*n ≤ 4*x.length+2) : v ∉ (base64 x).take n := by
  induction x using emit.induct generalizing n with
  | case1 => simp [base64,SignatureEncoding.encode,emit]
  | case2 x =>
    simp only [List.length_cons,List.length_nil] at h
    apply shorter (m := 2) (by omega)
    rw [one]
    simp [alphabet hv]
  | case3 x y =>
    simp only [List.length_cons,List.length_nil] at h
    apply shorter (m := 3) (by omega)
    rw [two]
    simp [alphabet hv]
  | case4 x y z xs ih =>
    simp only [List.length_cons] at h
    rw [three]
    have step (a b c d : Nat) : v ∉ ([slot a,slot b,slot c,slot d] ++ base64 xs).take n := by
      rw [List.take_append,List.mem_append]
      rintro (hit | hit)
      · have mem := (List.take_prefix _ _).subset hit
        simp [alphabet hv] at mem
      · exact ih (n-4) (by omega) hit
    exact step _ _ _ _

variable {k : Seed} {raw w : Bytes}

private theorem exclusion {v : UInt8} (hv : v = 61 ∨ v = 92)
    (h : w ∈ patterns k) : v ∉ w := by
  obtain ⟨r,hr,ok⟩ := List.mem_flatMap.mp h
  obtain ⟨p,_,mem⟩ := List.mem_flatMap.mp ok
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
  unfold piece
  rw [List.take_drop]
  intro hit
  apply body hv _ _ _ ((List.drop_suffix _ _).subset hit)
  simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil,k.property]
  simp at hr
  split <;> omega

theorem slash (h : w ∈ patterns k) : (92 : UInt8) ∉ w := by
  exact exclusion (.inr rfl) h

theorem unpadded (h : w ∈ patterns k) : (61 : UInt8) ∉ w := by
  exact exclusion (.inl rfl) h

theorem width (h : w ∈ patterns k) : 43 ≤ w.length := by
  obtain ⟨r,hr,ok⟩ := List.mem_flatMap.mp h
  simp at hr
  obtain ⟨p,_,mem⟩ := List.mem_flatMap.mp ok
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
  simp only [piece,List.length_take,List.length_drop,base64,List.length_map,
    String.length_toList,(SignatureEncoding.shape _).1,List.length_append,List.length_replicate,
    k.property,List.length_cons,List.length_nil]
  split <;> omega

private theorem part {x : Bytes} (r n : Nat) : List.IsInfix ((x.drop r).take n) x := by
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

private theorem firstEdge (x y : UInt8) (rest : Bytes) :
    (base64 [x,y,(((rest.headD 0).toNat / 64)*64).toUInt8]).take 3 =
      (base64 (x::y::rest)).take 3 := by
  cases rest with
  | nil =>
    simp only [List.headD_nil,three,two,List.take_succ_cons,List.take_zero]
    rfl
  | cons z zs =>
    have trim : (z.toNat / 64 * 64).toUInt8.toNat / 64 = z.toNat / 64 := by
      have := z.toNat_lt
      simp
      omega
    simp only [List.headD_cons,three,List.take_succ_cons,List.take_zero,trim]

private theorem lastEdge (x : UInt8) (rest : Bytes) :
    (base64 [x,(((rest.headD 0).toNat / 16)*16).toUInt8]).take 2 =
      (base64 (x::rest)).take 2 := by
  cases rest with
  | nil =>
    simp only [List.headD_nil,two,one,List.take_succ_cons,List.take_zero]
    rfl
  | cons z zs =>
    have trim : (z.toNat / 16 * 16).toUInt8.toNat / 16 = z.toNat / 16 := by
      have := z.toNat_lt
      simp
      omega
    cases zs <;> simp only [List.headD_cons,two,three,List.take_succ_cons,List.take_zero,trim]

private theorem thirty {xs : Bytes} (h : xs.length = 30) (ys : Bytes) (n : Nat) :
    (base64 (xs ++ ys)).take (40+n) = base64 xs ++ (base64 ys).take n := by
  have size : (base64 xs).length = 40 := by
    simp only [base64,List.length_map,String.length_toList,(SignatureEncoding.shape xs).1,h]
  rw [SeedBlocks.append (by rw [h]),List.take_append,
    List.take_of_length_le (by omega),size,Nat.add_sub_cancel_left]

private theorem splitTwo (k : Seed) :
    ∃ xs : Bytes, ∃ x y, k.val = xs ++ [x,y] ∧ xs.length = 30 := by
  have n : (k.val.drop 30).length = 2 := by rw [List.length_drop,k.property]
  have both : ∃ x y, k.val.drop 30 = [x,y] := by
    generalize k.val.drop 30 = zs at *
    match zs with
    | [x,y] => exact ⟨x,y,rfl⟩
    | [] | [_] | _::_::_::_ => simp at n
  obtain ⟨x,y,eq⟩ := both
  exact ⟨k.val.take 30,x,y,by rw [← eq,List.take_append_drop],by simp [k.property]⟩

private theorem aligned (k : Seed) (rest : Bytes) :
    ∃ w ∈ patterns k, List.IsInfix w (base64 (k.val ++ rest)) := by
  let s := (rest.headD 0).toNat / 64
  have limit : s < 4 := by have := (rest.headD 0).toNat_lt; unfold s; omega
  have mem : piece k 0 0 s ∈ patterns k :=
    List.mem_flatMap.mpr ⟨0,by simp,List.mem_flatMap.mpr
      ⟨0,by simp,List.mem_map.mpr ⟨s,by simpa using limit,rfl⟩⟩⟩
  refine ⟨_,mem,?_⟩
  have eq : piece k 0 0 s = (base64 (k.val ++ rest)).take 43 := by
    obtain ⟨xs,x,y,split,size⟩ := splitTwo k
    change (base64 (k.val ++ [(s*64).toUInt8])).take 43 = _
    simp only [split,List.append_assoc,List.cons_append,List.nil_append]
    rw [thirty size _ 3,thirty size _ 3]; exact congrArg (base64 xs ++ ·) (firstEdge x y rest)
  rw [eq]
  exact (List.take_prefix _ _).isInfix

private theorem afterOne (k : Seed) (a : UInt8) (rest : Bytes) :
    ∃ w ∈ patterns k, List.IsInfix w (base64 (a::k.val ++ rest)) := by
  let p := a.toNat % 4
  have limit : p < 4 := Nat.mod_lt _ (by decide)
  have mem : piece k 1 p 0 ∈ patterns k :=
    List.mem_flatMap.mpr ⟨1,by simp,List.mem_flatMap.mpr
      ⟨p,by simpa using limit,List.mem_map.mpr ⟨0,by simp,rfl⟩⟩⟩
  refine ⟨_,mem,?_⟩
  have eq : piece k 1 p 0 = ((base64 (a::k.val ++ rest)).drop 1).take 43 := by
    have low : p.toUInt8.toNat % 4 = a.toNat % 4 := by simp [p]
    have len := k.property
    change ((base64 (p.toUInt8::k.val ++ [0])).drop 1).take 43 = _
    generalize k.val = xs at len ⊢
    match xs with
    | [] | [_] => simp at len
    | x::y::tail =>
      have size : tail.length = 30 := by simpa using len
      simp only [List.cons_append,three,List.drop_succ_cons,List.drop_zero,low,List.take_succ_cons]
      rw [thirty size _ 0,thirty size _ 0,List.take_zero,List.take_zero]
  rw [eq]
  exact part _ _

private theorem splitEnds (k : Seed) :
    ∃ x y, ∃ xs : Bytes, k.val = x::(xs ++ [y]) ∧ xs.length = 30 := by
  have len := k.property
  generalize k.val = ys at *
  cases ys with
  | nil => contradiction
  | cons x tail =>
    have size : tail.length = 31 := by simpa using len
    have one : (tail.drop 30).length = 1 := by rw [List.length_drop,size]
    obtain ⟨y,eq⟩ := List.length_eq_one_iff.mp one
    exact ⟨x,y,tail.take 30,by rw [← eq,List.take_append_drop],by simp [size]⟩

private theorem afterTwo (k : Seed) (a b : UInt8) (rest : Bytes) :
    ∃ w ∈ patterns k, List.IsInfix w (base64 (a::b::k.val ++ rest)) := by
  let p := b.toNat % 16
  let s := (rest.headD 0).toNat / 16
  have lowBound : p < 16 := Nat.mod_lt _ (by decide)
  have highBound : s < 16 := by have := (rest.headD 0).toNat_lt; unfold s; omega
  have mem : piece k 2 p s ∈ patterns k :=
    List.mem_flatMap.mpr ⟨2,by simp,List.mem_flatMap.mpr
      ⟨p,by simpa using lowBound,List.mem_map.mpr ⟨s,by simpa using highBound,rfl⟩⟩⟩
  refine ⟨_,mem,?_⟩
  have eq : piece k 2 p s = ((base64 (a::b::k.val ++ rest)).drop 2).take 44 := by
    have low : p.toUInt8.toNat % 16 = b.toNat % 16 := by simp [p]
    obtain ⟨x,y,tail,split,size⟩ := splitEnds k
    change ((base64 (p.toUInt8::p.toUInt8::k.val ++ [(s*16).toUInt8])).drop 2).take 44 = _
    simp only [split,List.cons_append,List.append_assoc,List.nil_append,three,
      List.drop_succ_cons,List.drop_zero,low,List.take_succ_cons]
    rw [thirty size _ 2,thirty size _ 2]
    unfold s
    rw [lastEdge y rest]
  rw [eq]
  exact part _ _

theorem embedded (inside : List.IsInfix k.val raw) :
    ∃ w ∈ patterns k, List.IsInfix w (base64 raw) := by
  obtain ⟨left,right,rfl⟩ := inside
  induction left using emit.induct with
  | case1 => exact aligned k right
  | case2 x => exact afterOne k x right
  | case3 x y => exact afterTwo k x y right
  | case4 a b c xs ih =>
    obtain ⟨w,hit,seen⟩ := ih
    refine ⟨w,hit,?_⟩
    change List.IsInfix w (base64 ([a,b,c] ++ (xs ++ k.val ++ right)))
    rw [SeedBlocks.append (by simp)]
    exact seen.trans (List.suffix_append _ _).isInfix

end SoraSwap.SeedFraming
