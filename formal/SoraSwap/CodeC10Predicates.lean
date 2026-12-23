/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ControlPrivacy
import SoraSwap.CodeC10Policy

/-! Check a per-image upper bound on the predicates used by conditional
branches. No branch may use x1. Link validation is handled separately. -/
namespace SoraSwap.CodeC10Predicates
open CodeC10Policy (Loaded)
open CodeC10Image (File text raw)
open CodeC10BytePC (fits index align)
open CodeC10Word (decode opcode format rd rs1)
open CodeC10ControlStep (Bank fetchAt taken read)
open CodeC10ByteTrace (Trail bank replayFrom)
open CodeC10ControlPrivacy (choose advance record)

structure Mask where
  zeros : Nat
  signed : List (Nat × Nat)

def allowed (m : Mask) (op x y : Nat) : Bool :=
  2 ≤ x && (if op == 0x40 || op == 0x41 then y == 0 && m.zeros.testBit x
    else op == 0x43 && 2 ≤ y && m.signed.contains (x,y))

def checkWord (m : Mask) (w : Nat) :=
  match format (opcode w) with
  | some .branch => allowed m (opcode w) (rd w) (rs1 w)
  | _ => true

def scan (m : Mask) (t : CodeFlow.Text) : Nat → Nat → Bool
  | 0,i => i >= t.size || checkWord m (CodeFlow.fetch t i)
  | d+1,i => scan m t d i && scan m t d (i + (1 <<< d))

def check (x : Loaded) (m : Mask) (depth : Nat) : Bool :=
  (text x.file).size ≤ (1 <<< depth) && scan m (text x.file) depth 0

def Bounded (f : File) (m : Mask) :=
  ∀ pc op a b k, fetchAt f pc = some (.branch op a b k) → allowed m op a b

variable {m : Mask} {x : Loaded} {f : File} {i pos depth : Nat} {t : CodeFlow.Text}

theorem covers (h : scan m t depth pos) (lo : pos ≤ i)
    (hi : i < pos + (1 <<< depth)) (live : i < t.size) : checkWord m (CodeFlow.fetch t i) := by
  induction depth generalizing pos with
  | zero =>
    have eq : pos = i := by simp only [Nat.shiftLeft_zero] at hi; omega
    subst pos
    simpa [scan,Nat.not_le.mpr live] using h
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    rw [Nat.shiftLeft_eq,Nat.pow_succ] at hi
    by_cases side : i < pos + (1 <<< n)
    · exact ih h.1 lo side
    · exact ih h.2 (by omega) (by simp only [Nat.shiftLeft_eq]; omega)

theorem bounded (h : check x m depth) : Bounded x.file m := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  intro pc op a b k hit
  rw [fetchAt] at hit
  obtain ⟨i,idx,dec⟩ := Option.bind_eq_some_iff.mp hit
  have live := ((CodeC10BytePC.lookup (fits x.proof)).mp idx).1
  have good := covers h.2 (Nat.zero_le i) (by omega) live
  rw [CodeImage.fetch_eq] at good
  obtain ⟨_,fmt,eq,_,unpack⟩ := CodeC10Word.accepted.mp dec
  cases fmt <;> cases unpack
  simp only [raw] at eq ⊢
  simpa only [checkWord,eq] using good

/-- Zero predicates and signed comparisons have Boolean results. Equality
of the raw operands is unnecessary. -/
structure Same (m : Mask) (b c : Bank) : Prop where
  zero : ∀ i, m.zeros.testBit i → (b i == 0) = (c i == 0)
  order : ∀ i j, (i,j) ∈ m.signed → ((b i).toInt ≥ (b j).toInt ↔ (c i).toInt ≥ (c j).toInt)

inductive Match (m : Mask) (extra : Bank → Bank → Prop) : List Bank → List Bank → Prop
  | nil : Match m extra [] []
  | cons {b c bs cs} : Same m b c → extra b c → Match m extra bs cs → Match m extra (b::bs) (c::cs)

def links (f : File) (b c : Bank) := align f (b 1) = align f (c 1)

variable {u v w : Trail} {b c : Bank} {bs cs : List Bank} {op a d : Nat}

theorem operand (bound : 2 ≤ i) (u : Trail) (b : Bank) : read (bank u b) i = b i := by
  simp [CodeC10ControlStep.read,CodeC10ByteTrace.bank,show i ≠ 1 by omega,show i ≠ 0 by omega]

theorem compare (ok : allowed m op a d) (same : Same m b c) (u : Trail) :
    taken op (read (bank u b) a) (read (bank u b) d) =
    taken op (read (bank u c) a) (read (bank u c) d) := by
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at ok
  rw [operand ok.1,operand ok.1]
  obtain ⟨_,check⟩ := ok
  split at check
  · rename_i equality
    simp only [Bool.and_eq_true,beq_iff_eq] at check
    obtain ⟨rfl,mask⟩ := check
    have zero := same.zero a mask
    rcases equality with rfl | rfl
    · exact zero
    · change (!(b a == 0)) = (!(c a == 0))
      rw [zero]
  · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.contains_iff_mem] at check
    obtain ⟨⟨rfl,bound⟩,mem⟩ := check
    rw [operand bound,operand bound]
    exact decide_eq_decide.mpr (same.order a d mem)

theorem conditional (bound : Bounded f m) (same : Same m b c)
    (hit : CodeC10ControlPrivacy.branch (fetchAt f u.frame.pc) = true) :
    choose f u b = choose f u c := by
  unfold choose
  cases atPC : fetchAt f u.frame.pc with
  | none => rw [atPC] at hit; contradiction
  | some inst =>
    rw [atPC] at hit
    cases inst with
    | branch => exact compare (bound _ _ _ _ _ atPC) same u
    | _ => contradiction

theorem successful (bound : Bounded f m) (inputs : Match m (fun _ _ => True) bs cs)
    (left : replayFrom f u bs = some v) (right : replayFrom f u cs = some w) : v = w := by
  induction inputs generalizing u with
  | nil => exact Option.some.inj (left.symm.trans right)
  | @cons b c bs cs same _ _ ih =>
    rw [replayFrom,CodeC10ControlPrivacy.decision] at left right
    obtain ⟨l,stepL,restL⟩ := Option.bind_eq_some_iff.mp left
    obtain ⟨r,stepR,restR⟩ := Option.bind_eq_some_iff.mp right
    have eq : l = r := by
      cases fixed : CodeC10ControlPrivacy.branch (fetchAt f u.frame.pc) with
      | true =>
        rw [conditional bound same fixed] at stepL
        exact Option.some.inj (stepL.symm.trans stepR)
      | false =>
        have a := CodeC10ControlPrivacy.redundant stepL fixed
        have z := CodeC10ControlPrivacy.redundant stepR fixed
        exact Option.some.inj (a.symm.trans z)
    subst r
    exact ih restL restR

theorem linked (bound : Bounded f m) (same : Same m b c) (link : links f b c) (u : Trail) :
    choose f u b = choose f u c := by
  have aligned : align f (read (bank u b) 1) = align f (read (bank u c) 1) := by
    simp only [CodeC10ControlStep.read,CodeC10ByteTrace.bank,↓reduceIte]
    cases u.link with
    | none => exact link
    | some => rfl
  unfold choose
  cases atPC : fetchAt f u.frame.pc with
  | none => rfl
  | some inst =>
    cases inst with
    | branch => exact compare (bound _ _ _ _ _ atPC) same u
    | immediate =>
      simp only [Option.any_some,CodeC10ControlStep.vote]
      split <;> first | rfl | rw [aligned] | contradiction
    | _ => rfl

theorem failures (bound : Bounded f m) (inputs : Match m (links f) bs cs) (u : Trail) :
    record f u bs = record f u cs ∧ replayFrom f u bs = replayFrom f u cs := by
  suffices h : record f u bs = record f u cs from ⟨h,CodeC10ControlPrivacy.noninterference h⟩
  induction inputs generalizing u with
  | nil => rfl
  | @cons b c bs cs same link _ ih =>
    simp only [record,← linked bound same link]
    cases eq : advance f u (choose f u b) with
    | none => rfl
    | some next => exact congrArg (List.cons (choose f u b)) (ih next)

abbrev Bounds := List (Mask × Nat)

def checkAll : List Loaded → Bounds → Bool
  | [],[] => true
  | x::xs,(m,d)::ms => check x m d && checkAll xs ms
  | _,_ => false

theorem combine {p : Mask × Nat} {files : List Loaded} {ms : Bounds}
    (head : checkAll [x] [p]) (tail : checkAll files ms) : checkAll (x::files) (p::ms) := by
  obtain ⟨m,d⟩ := p
  rw [checkAll,Bool.and_eq_true] at head ⊢
  exact ⟨head.1,tail⟩

structure Private (f : File) (m : Mask) : Prop where
  bound : Bounded f m
  accepted : ∀ bs cs u v w, Match m (fun _ _ => True) bs cs →
    replayFrom f u bs = some v → replayFrom f u cs = some w → v = w
  rejected : ∀ bs cs u, Match m (links f) bs cs →
    record f u bs = record f u cs ∧ replayFrom f u bs = replayFrom f u cs

def Catalog (files : List Loaded) (ms : Bounds) :=
  files.length = ms.length ∧
  ∀ (i : Nat) (x : Loaded), files[i]? = some x → ∃ m d, ms[i]? = some (m,d) ∧ Private x.file m

theorem catalog {files : List Loaded} {ms : Bounds} (ok : checkAll files ms) :
    Catalog files ms := by
  induction files generalizing ms with
  | nil =>
    cases ms
    · simp [Catalog]
    · contradiction
  | cons x xs ih =>
    cases ms with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨m,d⟩ := p
      rw [checkAll,Bool.and_eq_true] at ok
      obtain ⟨len,tail⟩ := ih ok.2
      refine ⟨by simp [len],?_⟩
      intro i y pos
      cases i with
      | zero =>
        cases Option.some.inj pos
        have bound := bounded ok.1
        exact ⟨m,d,rfl,bound,fun _ _ _ _ _ => successful bound,
          fun _ _ u inputs => failures bound inputs u⟩
      | succ i => exact tail i y pos

end SoraSwap.CodeC10Predicates
