/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ReverseWindow

/-! One transition for an escape or a batch of literal bytes. The
invariant quantifies over every previously decoded context. -/
namespace SoraSwap.ReverseCursor
open Privacy (Bytes)
open ResponseTokens (Codecs)
open ClientEcho (Credentials)
open SeedCompact (compact)
open CurlPrefixes (words)
open OutputEscapes (decode next)
open SeedApproval (guard)
open ReverseWindow (width Clean)
open OutputCuts (scan)

open ReverseCuts (avoid permitted push)

structure Cursor where
  plain : Bytes
  packed : Bytes
  pending : List Bytes

def empty : Cursor := ⟨[],[],[]⟩

def prepend (c : Codecs) (k : Credentials) (n : Nat)
    (piece cut : Bytes) (q : Cursor) : Option Cursor :=
  let plain := piece ++ q.plain
  let packed := compact piece ++ q.packed
  if ReverseWindow.clear c k n plain packed && permitted piece q.pending then
    some ⟨plain.take (width c k n),packed.take 44,push (words c k) piece cut q.pending⟩
  else none

def Raw (c : Codecs) (k : Credentials) (n : Nat) (raw : Bytes) :=
  raw.length ≤ n ∧ raw.length ≤ ClientEcho.Projection.maximum ∧ Clean c k raw

structure Valid (c : Codecs) (k : Credentials) (n : Nat) (raw : Bytes) (q : Cursor) : Prop where
  plain : q.plain = (decode raw).take (width c k n)
  packed : q.packed = (compact (decode raw)).take 44
  clean : Clean c k (decode raw)
  cuts : ∀ prior, avoid q.pending prior ↔ scan (OutputCuts.clear (words c k)) prior raw = true
  closed : avoid q.pending []

def Step (c : Codecs) (k : Credentials) (raw tail piece cut : Bytes) :=
  decode raw = piece ++ decode tail ∧
  ∀ prior, scan (OutputCuts.clear (words c k)) prior raw = true ↔
    OutputCuts.clear (words c k) prior cut = true ∧
    scan (OutputCuts.clear (words c k)) (prior ++ piece) tail = true

variable {c : Codecs} {k : Credentials} {n : Nat} {q r : Cursor}
  {raw tail piece cut : Bytes}

theorem Raw.sub (h : Raw c k n raw) (sub : List.IsInfix tail raw) : Raw c k n tail := by
  exact ⟨Nat.le_trans sub.length_le h.1,Nat.le_trans sub.length_le h.2.1,
    ReverseWindow.sub h.2.2 sub⟩

theorem Valid.pass (h : Valid c k n raw q) (base : Raw c k n raw) : guard c k raw = true := by
  exact ReverseWindow.passes.mpr ⟨base.2,h.clean,(h.cuts _).mp h.closed⟩

theorem initial (h : Raw c k n []) : Valid c k n [] empty := by
  refine ⟨by simp [empty,decode,OutputEscapes.run],by simp [empty,decode,OutputEscapes.run,compact],h.2.2,?_,?_⟩
  · simp [empty,avoid,scan]
  · simp [empty,avoid]

theorem single (b : UInt8) (xs : Bytes) :
    Step c k (b :: xs) (xs.drop (next b xs).1) (next b xs).2
      ((b :: xs).take (next b xs).1) := by
  refine ⟨LineDecoding.decode_cons ..,?_⟩
  intro prior
  rw [scan]
  by_cases h : (next b xs).1 = 0
  · simp [h,ReverseCuts.unused]
  · simp [h]

theorem gap (h : 92 ∉ piece) : Step c k (piece ++ tail) tail piece [] := by
  induction piece with
  | nil => simp [Step,ReverseCuts.unused]
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at h
    have diff := Ne.symm h.1
    obtain ⟨dec,cuts⟩ := ih h.2
    rw [List.cons_append]
    refine ⟨?_,?_⟩
    · rw [LineDecoding.decode_cons]
      simp [next,diff,dec]
    · intro prior
      rw [scan]
      simpa [next,diff,ReverseCuts.unused] using cuts (prior ++ [x])

theorem trunc : (piece ++ raw.take n).take n = (piece ++ raw).take n := by
  rw [List.take_append,List.take_take,Nat.min_eq_left (Nat.sub_le _ _),← List.take_append]

theorem ready (step : Step c k raw tail piece cut)
    (base : Raw c k n raw) (v : Valid c k n tail q) :
    (ReverseWindow.clear c k n (piece ++ q.plain) (compact piece ++ q.packed) &&
      permitted piece q.pending) = true ↔ guard c k raw = true := by
  have sz := Nat.le_trans (OutputEscapes.decode_size raw) base.1
  have smaller : (decode tail).length ≤ n := by
    rw [step.1,List.length_append] at sz
    omega
  have past := (ReverseWindow.full smaller).mpr v.clean
  have yes : OutputCuts.clear (words c k) [] cut = true :=
    ReverseCuts.need.mp ReverseCuts.empty
  rw [Bool.and_eq_true,v.plain,v.packed,ReverseWindow.sufficient past,← SeedCompact.append,
    ← step.1,ReverseWindow.full sz,ReverseCuts.accepts,v.cuts,ReverseWindow.passes,step.2,
    List.nil_append,and_iff_right yes,and_iff_right base.2]

theorem valid (step : Step c k raw tail piece cut)
    (base : Raw c k n raw) (v : Valid c k n tail q)
    (ok : prepend c k n piece cut q = some r) : Valid c k n raw r := by
  simp only [prepend] at ok
  split at ok
  · rename_i pass
    cases Option.some.inj ok
    have permit := (Bool.and_eq_true_iff.mp pass).2
    have good := ReverseWindow.passes.mp ((ready step base v).mp pass)
    refine ⟨?_,?_,good.2.1,?_,ReverseCuts.pushedEmpty permit⟩
    · simp only [v.plain,trunc,step.1]
    · simp only [v.packed,trunc,step.1,SeedCompact.append]
    · intro prior
      simp only [ReverseCuts.pushed permit,v.cuts,step.2]
  · contradiction

theorem accepts (step : Step c k raw tail piece cut)
    (base : Raw c k n raw) (v : Valid c k n tail q) (ok : guard c k raw = true) :
    ∃ r, prepend c k n piece cut q = some r := by
  simp only [prepend]
  rw [ite_eq_left ((ready step base v).mpr ok)]
  exact ⟨_,rfl⟩

end SoraSwap.ReverseCursor
