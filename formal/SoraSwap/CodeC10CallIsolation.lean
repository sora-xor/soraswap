/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10CallData

/-! Vary any private bytes in the caller's memory at a fixed dispatch.
Every accepted argument capture still yields the same decoded fields,
even when several slots reference the same pointer. -/
namespace SoraSwap.CodeC10CallIsolation
open CodeC10CallData (slots inspect Checked word)
open CodeC10CallInspect (span Outside)
open CodeC10MemoryPort (Space single fetch)
open CodeC10WordMemory (window sameLoad)
open CodeC10Region (Region inside)
open CodeC10ReturnAccess (Public)
open CodeC10ChildCapture (Tape capture pointer collect boolean)
open CodeC10ChildSchema (Spec)
open CodeC10BytePC (Word)
open CodeC10Image (File)
open NumericScalar (Scalar Kind)
open NumericFrame (envelope)

variable {f : File} {a h i n : Nat} {zs : List Region} {p q : Space}
    {xs : List Scalar} {x : Scalar} {s : Spec} {t : Tape} {w : Word} {k : Kind}
    {ps : List (String × Kind)}

theorem byte (same : Outside zs p q) (pub : Public zs (span a n)) (lo : a ≤ i) (hi : i < a+n) :
    single p i = single q i := by
  have hit : inside (span a n) i :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true lo,decide_eq_true hi⟩
  rw [single,single,same.frames,same.on pub i hit]

theorem read (same : Outside zs p q) (pub : Public zs (span a 8)) :
    fetch p a = fetch q a := by
  have bytes := sameLoad (a := a) (same.on pub)
  rw [fetch,fetch,same.frames,bytes]

theorem value (same : Outside zs p q) (pub : Public zs (span w.toNat (envelope x).length))
    (ok : pointer (single p) w k = some x) : pointer (single q) w k = some x := by
  simp only [pointer,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok ⊢
  obtain ⟨nz,first,raw,original,can,bounds,y,valid,kind,test,rfl⟩ := ok
  obtain ⟨_,rfl⟩ := NumericFrame.exact.mp valid
  refine ⟨nz,first,_,CodeC10ArgumentBytes.unchanged original ?_,can,?_,_,valid,kind,test,rfl⟩
  · intro i lo hi
    rw [byte same pub lo hi]
  · have eq : (List.range (envelope y).length).all
        (fun i => (single p (w.toNat+i)).isSome) =
        (List.range (envelope y).length).all (fun i => (single q (w.toNat+i)).isSome) := by
      rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
      apply forall_congr'
      intro i
      apply forall_congr'
      intro hit
      have lt := List.mem_range.mp hit
      rw [byte same pub (Nat.le_add_right _ i) (Nat.add_lt_add_left lt _)]
    rwa [← eq]

theorem collect_eq (same : Outside zs p q)
    (table : ∀ i, i < ps.length → Public zs (span (a+8*i) 8))
    (ok : collect (single p) (fetch p) a ps = some xs) (vis : slots f h zs p a xs) :
    collect (single q) (fetch q) a ps = some xs ∧ slots f h zs q a xs := by
  induction ps generalizing a xs with
  | nil => cases Option.some.inj ok; exact ⟨rfl,rfl⟩
  | cons pair ps ih =>
    rcases pair with ⟨name,k⟩
    simp only [collect,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨w,pos,x,num,tail,next,rfl⟩ := ok
    have start := read same (table 0 (by simp))
    change fetch p a = fetch q a at start
    simp only [slots,pos,Option.any_some,Bool.and_eq_true] at vis
    have pub := (CodeC10CallOwner.address vis.1).1.2.2.2
    have received := value same pub num
    have rest : ∀ i, i < ps.length → Public zs (span (a+8+8*i) 8) := by
      intro i hit
      rw [show a+8+8*i = a+8*(i+1) by omega]
      exact table _ (by simpa using hit)
    obtain ⟨collected,clear⟩ := ih rest next vis.2
    simp only [slots,collect,← start,pos,Option.any_some,← same.frames,vis.1,clear,
      bind,pure,Option.bind_some,received,collected,Bool.and_self, and_self]

theorem captured (same : Outside zs p q)
    (ok : capture s (single p) (fetch p) a = some t)
    (vis : inspect f h zs p a s t) :
    capture s (single q) (fetch q) a = some t ∧ inspect f h zs q a s t := by
  have input := CodeC10ChildCapture.exact ok
  have clear := CodeC10CallData.checked input vis
  simp only [capture,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨u,guarded,xs,original,flag,last,rfl⟩ := ok
  have pub : ∀ i, i < s.pointers.length → Public zs (span (a+8*i) 8) := by
    intro i hit
    exact clear.words _ (by unfold Spec.width; omega)
  obtain ⟨tab,entries⟩ := Bool.and_eq_true_iff.mp vis
  obtain ⟨new,ready⟩ := collect_eq same pub original entries
  have flagEq : boolean (fetch q) (a+8*xs.length) s.flag = some flag := by
    cases hflag : s.flag with
    | none => rw [hflag] at last; exact last
    | some name =>
      have width : xs.length = s.pointers.length :=
        by simpa using congrArg List.length (CodeC10ChildCapture.numbers original).1
      have lt : xs.length < s.width := by simp [Spec.width,hflag,width]
      rw [hflag,boolean,read same (clear.words _ lt)] at last
      exact last
  constructor
  · simp only [capture,bind,pure,Option.bind_eq_some_iff,Option.some.injEq]
    exact ⟨u,guarded,xs,new,flag,flagEq,rfl⟩
  · exact Bool.and_eq_true_iff.mpr ⟨by rw [← same.frames]; exact tab,ready⟩

end SoraSwap.CodeC10CallIsolation
