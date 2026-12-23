/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ReturnAccess

/-! Read permissions and effective byte labels at a strict CALL_CONTRACT
boundary. Check the full heap window for implicit register probes, even
when the live heap ceiling is lower. Typed values use allocated bytes.
We require a readable seven-byte header to be public even when its
declared extent cannot be read. -/
namespace SoraSwap.CodeC10CallInspect
open CodeC10Region (Region Memory inside EqualOn)
open CodeC10ReturnAccess (Target clear Public clean)
open CodeC10MemoryView (Frames legal allowed)
open CodeC10MemoryPort (Space Same)
open CodeC10ArgumentBytes (slice)
open CodeC10GuestHistory (Occurrence)

structure Bounds where
  code : Nat
  top : Nat

def span (a n : Nat) : Region := ⟨a,a+n⟩

def ordinary (b : Bounds) (heap a n : Nat) :=
  n < 2^32 ∧ a+n < 2^64 ∧
    (a+n ≤ b.code ∨ (0x100000 ≤ a ∧ a+n ≤ heap) ∨
     (0x200000 ≤ a ∧ a+n ≤ 0x210000) ∨ (0x210000 ≤ a ∧ a+n ≤ 0x218000) ∨
     (0x300000 ≤ a ∧ a+n ≤ b.top))

instance (b : Bounds) (heap a n : Nat) : Decidable (ordinary b heap a n) := by
  unfold ordinary; infer_instance

def permitted (fs : Frames) (a n : Nat) : Bool :=
  match fs with
  | [] => false
  | s::ss => legal s ss (span a n) true false

def readable (b : Bounds) (fs : Frames) (a n : Nat) :=
  decide (ordinary b 0x200000 a n) && permitted fs a n

def extent (m : Memory) (a : Nat) := 39 + SeedHash.decode (slice m (a+3) 4)

def probe (b : Bounds) (zs : List Region) (p : Space) (a : Nat) :=
  (!readable b p.frames a 8 || clear zs (span a 8)) &&
  (!readable b p.frames a 7 ||
    (clear zs (span a 7) && (!readable b p.frames a (extent p.mem a) ||
      clear zs (span a (extent p.mem a)))))

def check (b : Bounds) (t : Target) (p : Space) (v : Occurrence) :=
  (List.range 6).all fun i =>
    decide (10+i ∉ t.tags) && probe b t.labels p (v.regs (10+i)).toNat

def Safe (b : Bounds) (zs : List Region) (p : Space) (a : Nat) :=
  ∀ h, h ≤ 0x200000 →
    (ordinary b h a 8 → permitted p.frames a 8 → Public zs (span a 8)) ∧
    (ordinary b h a 7 → permitted p.frames a 7 →
      Public zs (span a 7) ∧ (let n := extent p.mem a
        ordinary b h a n → permitted p.frames a n → Public zs (span a n)))

def Inputs (b : Bounds) (t : Target) (p : Space) (v : Occurrence) :=
  ∀ i, 10 ≤ i → i ≤ 15 → i ∉ t.tags ∧ Safe b t.labels p (v.regs i).toNat

structure Outside (zs : List Region) (p q : Space) : Prop where
  frames : p.frames = q.frames
  bytes : ∀ i, (∀ zone ∈ zs, inside zone i = false) → p.mem i = q.mem i

variable {b : Bounds} {zs : List Region} {p q : Space} {a n h : Nat} {t : Target}
    {v : Occurrence} {fs : Frames}

theorem widen (limit : h ≤ 0x200000) (access : ordinary b h a n) (permit : permitted fs a n) :
    readable b fs a n := by
  have broad : ordinary b 0x200000 a n := by unfold ordinary at *; omega
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true broad,permit⟩

theorem safe (ok : probe b zs p a) : Safe b zs p a := by
  simp only [probe,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at ok
  intro h limit
  constructor
  · intro o r
    exact clean (ok.1.resolve_left (by rw [widen limit o r]; decide))
  · intro o r
    have more := ok.2.resolve_left (by rw [widen limit o r]; decide)
    refine ⟨clean more.1,?_⟩
    intro n access permit
    exact clean (more.2.resolve_left (by rw [widen limit access permit]; decide))

theorem checked (ok : check b t p v) : Inputs b t p v := by
  intro i lo hi
  have hit := List.all_eq_true.mp ok (i-10) (List.mem_range.mpr (by omega))
  simp only [show 10+(i-10) = i by omega,Bool.and_eq_true,decide_eq_true_eq] at hit
  exact ⟨hit.1,safe hit.2⟩

theorem Outside.on (same : Outside zs p q) {r : Region} (visible : Public zs r) :
    EqualOn r p.mem q.mem :=
  fun i hit => same.bytes i (visible i hit)

theorem Outside.symm (same : Outside zs p q) : Outside zs q p :=
  ⟨same.frames.symm,fun i pub => (same.bytes i pub).symm⟩

theorem exposed (same : Same p q) (access : readable b p.frames a n) :
    EqualOn (span a n) p.mem q.mem := by
  have mem := same.memory
  have permit := (Bool.and_eq_true_iff.mp access).2
  cases f : p.frames with
  | nil => rw [f] at permit; contradiction
  | cons s tail =>
    rw [f] at permit mem
    exact allowed mem permit

theorem extent_eq (same : EqualOn (span a 7) p.mem q.mem) :
    extent p.mem a = extent q.mem a := by
  have eq : slice p.mem (a+3) 4 = slice q.mem (a+3) 4 := by
    apply List.map_congr_left
    intro i pos
    have small := List.mem_range.mp pos
    have hit : inside (span a 7) (a+3+i) := by
      exact Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true (show a ≤ a+3+i by omega),decide_eq_true (show a+3+i < a+7 by omega)⟩
    rw [same _ hit]
  rw [extent,extent,eq]

theorem probe_eq (frames : p.frames = q.frames) (ok : probe b zs p a)
    (bytes : readable b p.frames a 7 → Public zs (span a 7) →
      EqualOn (span a 7) p.mem q.mem) : probe b zs q a := by
  unfold probe at *
  rw [← frames]
  by_cases exposed : readable b p.frames a 7
  · have pub : clear zs (span a 7) := by
      simp only [exposed,Bool.not_true,Bool.false_or,Bool.and_eq_true] at ok
      exact ok.2.1
    rwa [← extent_eq (bytes exposed (clean pub))]
  · simpa [exposed] using ok

theorem preserved (frames : p.frames = q.frames) (ok : check b t p v)
    (bytes : ∀ a, readable b p.frames a 7 → Public t.labels (span a 7) →
      EqualOn (span a 7) p.mem q.mem) : check b t q v := by
  apply List.all_eq_true.mpr
  intro i hit
  have good := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i hit)
  exact Bool.and_eq_true_iff.mpr ⟨good.1,probe_eq frames good.2 (bytes _)⟩

theorem insensitive (same : Outside t.labels p q) : check b t p v = check b t q v :=
  Bool.eq_iff_iff.mpr
    ⟨fun ok => preserved same.frames ok (fun _ _ pub => same.on pub),
     fun ok => preserved same.frames.symm ok (fun _ _ pub => same.symm.on pub)⟩

theorem unchanged (same : Same p q) : check b t p v = check b t q v :=
  Bool.eq_iff_iff.mpr
    ⟨fun ok => preserved same.frames ok (fun _ r _ => exposed same r),
     fun ok => preserved same.frames.symm ok (fun _ r _ => exposed (CodeC10MemoryPort.symm same) r)⟩

end SoraSwap.CodeC10CallInspect
