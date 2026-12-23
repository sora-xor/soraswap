/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10InputTransport
import SoraSwap.CodeC10TagWords

/-! Host register validation also interprets public scalars as possible
addresses. Prove that a usable index or kind cannot address a private
word or TLV at any point in the captured history. Frame permissions
may further restrict the owner's map. -/
namespace SoraSwap.CodeC10InputSelector
open CodeC10ScrubState (Image)
open CodeC10TagStage (Stage Sound)
open CodeC10ScrubHistory (Edit replay)
open CodeC10ScrubRanges (Covered Canonical)
open CodeC10OwnerMap (Map Valid allow)
open CodeC10TagMemory (permit publicRead)
open CodeC10InputTransport (Packet Bounded)

abbrev Access := Nat → Nat → Bool

def inspect (s : Image) (frame : Access) (a n : Nat) : Bool :=
  allow s.layout ⟨a,a+n⟩ false && decide (a+n ≤ s.size) && frame a n

def total (s : Image) (a : Nat) :=
  7 + (((s.mem (a+3)).toNat * 256 + (s.mem (a+4)).toNat) * 256 +
    (s.mem (a+5)).toNat) * 256 + (s.mem (a+6)).toNat + 32

def references (s : Image) (frame : Access) (a : Nat) :=
  !s.labels.isEmpty &&
    ((inspect s frame a 8 && !publicRead true s.labels a 8) ||
     (inspect s frame a 7 && inspect s frame a (total s a) && !publicRead true s.labels a (total s a)))

def index (s : Image) := (s.regs.words 10).toNat
def nominal (s : Image) := (s.regs.words 11).toNat
def clear (s : Image) := permit true s.regs.tags [10,11]

def admissible (s : Image) (frame : Access) :=
  s.zk && clear s && !references s frame (index s) && !references s frame (nominal s)

structure Safe (s : Image) : Prop where
  layout : Valid s.layout
  ordered : Canonical s.labels
  low : ∀ i, i < 0x100000 → ¬Covered s.labels i

variable {s t : Image} {p q : Stage} {a i n : Nat} {frame : Access}

private theorem kept {xs ys es} (ordered : Canonical xs)
    (off : ¬Covered xs i) (go : replay xs es = some ys)
    (outside : ∀ e ∈ es, i < e.write.range.start) : ¬Covered ys i := by
  induction es generalizing ys with
  | nil =>
    cases Option.some.inj go
    exact off
  | cons e es ih =>
    obtain ⟨_,prior,last⟩ := Option.bind_eq_some_iff.mp go
    have h := (CodeC10ScrubHistory.admitted
      (CodeC10ScrubHistory.canonical ordered prior) last).2.2 i
    have lt := outside _ List.mem_cons_self
    have miss : CodeC10Region.inside e.write.range i = false := by
      simp [CodeC10Region.inside,Nat.not_le.mpr lt]
    rw [h,miss,ite_eq_right (by decide)]
    exact ih prior fun _ mem => outside _ (List.mem_cons_of_mem _ mem)

theorem sound (h : Sound s p) : Safe p.vm ∧ p.vm.zk = s.zk := by
  have ok := h.valid
  have ran := h.ran
  simp only [CodeC10ScrubHistory.apply,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ran
  obtain ⟨ys,go,eq⟩ := ran
  rw [← eq]
  refine ⟨⟨ok.1,CodeC10ScrubHistory.canonical ok.2.2.2.2 go,?_⟩,rfl⟩
  intro j lt
  refine kept ok.2.2.2.2 ?_ go ?_
  · rintro ⟨r,mem,le,_⟩
    have place := (h.prior r mem).2.1
    omega
  · intro e mem
    have place := (h.writes e mem).2.1
    omega

theorem lowRead (h : Safe s) (small : a < 64) (view : inspect s frame a n) :
    publicRead true s.labels a n := by
  have perm := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp view).1).1
  obtain ⟨check,room⟩ := CodeC10OwnerMap.read_iff.mp perm
  apply (CodeC10TagMemory.inspected h.ordered).mpr
  refine .inr ⟨check.2.1,?_⟩
  have code := h.layout.code
  intro j _ hi
  apply h.low
  simp only [CodeC10OwnerMap.Readable] at room
  omega

theorem safe (h : Safe s) (small : a < 64) (frame : Access) : references s frame a = false := by
  have no (n : Nat) : (inspect s frame a n && !publicRead true s.labels a n) = false := by
    cases e : inspect s frame a n with
    | false => rfl
    | true => rw [lowRead h small e]; rfl
  simp only [references,Bool.and_assoc,no,Bool.and_false,Bool.or_false]

theorem selectors (h : clear s) : s.regs.tags 10 = false ∧ s.regs.tags 11 = false := by
  have off := CodeC10TagMemory.permitted.mp h
  exact ⟨off _ (by simp),off _ (by simp)⟩

theorem approved {rs : Packet} {x : NumericScalar.Scalar}
    (h : Safe s) (mode : s.zk) (bound : Bounded rs)
    (read : CodeC10InputTransport.read rs (index s) (nominal s) = some x) :
    admissible s frame = clear s := by
  obtain ⟨l,r⟩ := CodeC10InputTransport.indices bound read
  simp [admissible,mode,safe h l frame,safe h (Nat.lt_trans r (by decide : 3 < 64)) frame]

theorem same (h : CodeC10TagStage.Pair p q) (off : clear p.vm) :
    index p.vm = index q.vm ∧ nominal p.vm = nominal q.vm := by
  obtain ⟨a,b⟩ := selectors off
  have one := h.same.words 10 (by simp [CodeC10ScrubRegisters.secret,a])
  have two := h.same.words 11 (by simp [CodeC10ScrubRegisters.secret,b])
  exact ⟨congrArg BitVec.toNat one,congrArg BitVec.toNat two⟩

end SoraSwap.CodeC10InputSelector
