/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StatementMessage

/-! The private reader builds a vector by calling raw once per block.
Keep these boundaries even for empty blocks. Allocation may fail on
any append, including an individual continuation byte. Lengths use
the 64-bit reader profile. Only the completed vector is returned. -/
namespace SoraSwap.EmissionBuffer
open StateRoot (Bytes)
open StatementMessage (uleb)

abbrev Program := List Bytes

def raw (b : Bytes) : Program := [b]

def byte (tag : UInt8) : Program := raw [tag]

def continuation (n : Nat) : UInt8 := 0x80 ||| (n &&& 0x7f).toUInt8

def nat (n : Nat) : Program :=
  if 128 ≤ n then byte (continuation n) ++ nat (n >>> 7)
  else byte n.toUInt8
termination_by n
decreasing_by
  rw [Nat.shiftRight_eq_div_pow]
  omega

def size (n : Nat) : Option Program :=
  if n < 2^64 then some (nat n) else none

theorem raw_flat (b : Bytes) : (raw b).flatten = b := by
  simp [raw]

theorem byte_flat (x : UInt8) : (byte x).flatten = [x] := by
  exact raw_flat [x]

theorem continuation_eq (n : Nat) : continuation n = (128 + n % 128).toUInt8 := by
  change UInt8.ofNat (2^7) ||| UInt8.ofNat (n &&& 2^7 - 1) = _
  rw [← UInt8.ofNat_or,Nat.and_two_pow_sub_one_eq_mod,Nat.or_comm,
    Nat.or_two_pow_eq_add_of_lt (Nat.mod_lt n (by decide : 0 < 2^7)),Nat.add_comm]

theorem nat_chunks (n : Nat) : nat n = (uleb n).map (fun x => [x]) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [nat,uleb]
    by_cases low : n < 128
    · rw [ite_eq_right (by omega),ite_eq_left low]
      rfl
    · rw [ite_eq_left (by omega),ite_eq_right low,continuation_eq,Nat.shiftRight_eq_div_pow,ih _ (by omega)]
      rfl

theorem nat_flat (n : Nat) : (nat n).flatten = uleb n := by
  rw [nat_chunks]
  induction uleb n with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.flatten_cons,ih,List.singleton_append]

theorem size_ok {n : Nat} (width : n < 2^64) : size n = some (nat n) := by
  rw [size,ite_eq_left width]

theorem size_iff {n : Nat} {p : Program} : size n = some p ↔ n < 2^64 ∧ p = nat n := by
  unfold size
  by_cases h : n < 2^64
  · rw [ite_eq_left h,Option.some.injEq,eq_comm]
    simp only [h,true_and]
  · simp only [h,ite_false,false_and,reduceCtorEq]

theorem size_overflow {n : Nat} : size n = none ↔ 2^64 ≤ n := by
  simp [size]

theorem size_flat (n : Nat) :
    (size n).map List.flatten = some (uleb n) ↔ n < 2^64 := by
  by_cases width : n < 2^64
  · rw [size_ok width,Option.map_some,nat_flat]
    exact ⟨fun _ => width,fun _ => rfl⟩
  · rw [size_overflow.mpr (Nat.le_of_not_lt width)]
    simp only [Option.map_none,reduceCtorEq,width]

/-- The reservation oracle sees the prior output length and additional
length. Its result can reject an allocation even under the budget. -/
def checkedAdd (used more : Nat) : Option Nat :=
  if used + more < 2^64 then some (used + more) else none

def write (limit : Nat) (reserve : Nat → Nat → Bool) (out block : Bytes) : Option Bytes := do
  let total ← checkedAdd out.length block.length
  if total > limit then none
  else if reserve out.length block.length then some (out ++ block)
  else none

def runFrom (limit : Nat) (reserve : Nat → Nat → Bool) (out : Bytes) : Program → Option Bytes
  | [] => some out
  | block :: rest => (write limit reserve out block).bind fun next =>
      runFrom limit reserve next rest

def run (limit : Nat) (reserve : Nat → Nat → Bool) (p : Program) : Option Bytes :=
  runFrom limit reserve [] p

variable {limit : Nat} {reserve : Nat → Nat → Bool} {out block b : Bytes} {p q : Program}

def Fits (limit : Nat) (reserve : Nat → Nat → Bool) (used more : Nat) :=
  used + more < 2^64 ∧ used + more ≤ limit ∧ reserve used more = true

theorem write_iff :
    write limit reserve out block = some b ↔
      Fits limit reserve out.length block.length ∧ b = out ++ block := by
  unfold write checkedAdd Fits
  by_cases width : out.length + block.length < 2^64
  · simp only [width,ite_true,Option.bind_eq_bind,Option.bind_some,true_and]
    by_cases budget : out.length + block.length ≤ limit
    · rw [ite_eq_right (Nat.not_lt.mpr budget)]
      cases h : reserve out.length block.length <;> simp [budget,eq_comm]
    · rw [ite_eq_left (Nat.lt_of_not_le budget)]
      simp only [budget,false_and,reduceCtorEq]
  · simp only [width,ite_false,Option.bind_eq_bind,Option.bind_none,false_and,reduceCtorEq]

theorem refused :
    write limit reserve out block = none ↔
      2^64 ≤ out.length + block.length ∨ limit < out.length + block.length ∨
        reserve out.length block.length = false := by
  rw [← Option.not_isSome_iff_eq_none,Option.isSome_iff_exists]
  cases h : reserve out.length block.length <;> simp [write_iff,Fits,h]
  omega

theorem conserve (ok : runFrom limit reserve out p = some b) :
    b = out ++ p.flatten ∧ (out.length ≤ limit → b.length ≤ limit) := by
  induction p generalizing out with
  | nil =>
    have eq : out = b := Option.some.inj ok
    simp [eq]
  | cons x xs ih =>
    rw [runFrom,Option.bind_eq_some_iff] at ok
    obtain ⟨next,w,rest⟩ := ok
    obtain ⟨fit,rfl⟩ := write_iff.mp w
    obtain ⟨eq,h⟩ := ih rest
    exact ⟨by rw [eq,List.flatten_cons,List.append_assoc],
      fun _ => h (by rw [List.length_append]; exact fit.2.1)⟩

theorem sound (ok : run limit reserve p = some b) : b = p.flatten ∧ b.length ≤ limit := by
  obtain ⟨eq,h⟩ := conserve ok
  exact ⟨eq,h (Nat.zero_le _)⟩

theorem append (limit : Nat) (reserve : Nat → Nat → Bool) (out : Bytes) (p q : Program) :
    runFrom limit reserve out (p ++ q) = (runFrom limit reserve out p).bind
      (fun middle => runFrom limit reserve middle q) := by
  induction p generalizing out with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,runFrom]
    cases write limit reserve out x with
    | none => rfl
    | some next => exact ih next

/-- Every completed prefix is the exact initial byte sequence in the result. -/
theorem prefix_ok (ok : run limit reserve (p ++ q) = some b) :
    run limit reserve p = some p.flatten ∧ p.flatten.length ≤ limit ∧
      b = p.flatten ++ q.flatten := by
  rw [run,append,Option.bind_eq_some_iff] at ok
  obtain ⟨middle,prior,rest⟩ := ok
  obtain ⟨rfl,bound⟩ := sound (p := p) prior
  exact ⟨prior,bound,(conserve rest).1⟩

/-- Once a write fails, no suffix can cause a partial vector to escape. -/
theorem stopped (bad : run limit reserve p = none) :
    run limit reserve (p ++ q) = none := by
  rw [run,append]
  rw [run] at bad
  rw [bad]
  rfl

theorem failure_from (bad : runFrom limit reserve out p = none) :
    ∃ pre block post prior, p = pre ++ block :: post ∧
      runFrom limit reserve out pre = some prior ∧ write limit reserve prior block = none := by
  induction p generalizing out with
  | nil => contradiction
  | cons x xs ih =>
    rw [runFrom] at bad
    cases step : write limit reserve out x with
    | none => exact ⟨[],x,xs,out,rfl,rfl,step⟩
    | some next =>
      rw [step] at bad
      obtain ⟨pre,block,post,prior,eq,before,failed⟩ := ih (out := next) bad
      exact ⟨x :: pre,block,post,prior,by rw [eq]; rfl,by rw [runFrom,step]; exact before,failed⟩

theorem first_failure :
    run limit reserve p = none ↔
      ∃ pre block post, p = pre ++ block :: post ∧ run limit reserve pre = some pre.flatten ∧
        (2^64 ≤ pre.flatten.length + block.length ∨ limit < pre.flatten.length + block.length ∨
          reserve pre.flatten.length block.length = false) := by
  constructor
  · intro bad
    obtain ⟨pre,x,post,prior,eq,before,failed⟩ := failure_from bad
    have same := (sound before).1
    subst prior
    exact ⟨pre,x,post,eq,before,refused.mp failed⟩
  · rintro ⟨pre,x,post,rfl,before,failed⟩
    rw [run,append]
    rw [run] at before
    rw [before,Option.bind_some,runFrom,refused.mpr failed]
    rfl

theorem accepted :
    run limit reserve p = some p.flatten ↔
      ∀ pre block post, p = pre ++ block :: post →
        Fits limit reserve pre.flatten.length block.length := by
  constructor
  · intro ok pre x post eq
    rw [eq,run,append,Option.bind_eq_some_iff] at ok
    obtain ⟨prior,before,rest⟩ := ok
    have same := (sound before).1
    subst prior
    rw [runFrom,Option.bind_eq_some_iff] at rest
    obtain ⟨_,step,_⟩ := rest
    exact (write_iff.mp step).1
  · intro fits
    cases h : run limit reserve p with
    | none =>
      obtain ⟨pre,x,post,eq,_,failed⟩ := first_failure.mp h
      have yes : write limit reserve pre.flatten x = some (pre.flatten ++ x) :=
        write_iff.mpr ⟨fits _ _ _ eq,rfl⟩
      rw [refused.mpr failed] at yes
      contradiction
    | some result => exact congrArg some (sound h).1

theorem exact (limit : Nat) (reserve : Nat → Nat → Bool) (p : Program)
    (width : limit < 2^64) (mem : ∀ n m, n + m ≤ limit → reserve n m = true) :
    run limit reserve p = some p.flatten ↔ p.flatten.length ≤ limit := by
  constructor
  · intro ok
    exact (sound ok).2
  · intro bound
    apply accepted.mpr
    intro pre x post eq
    rw [eq,List.flatten_append,List.flatten_cons,List.length_append,List.length_append] at bound
    exact ⟨by omega,by omega,mem _ _ (by omega)⟩

end SoraSwap.EmissionBuffer
