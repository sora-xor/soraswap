/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10MemoryPort

/-! Ordinary READ and WRITE permissions in IVM memory.rs. The map uses
the loaded code length, the heap limit in bytes and the exclusive stack
top. It does not enforce frame access, word alignment, the OUTPUT cursor,
read/write tracking, funding or the host's concrete allocation. -/
namespace SoraSwap.CodeC10OwnerMap
open CodeC10Region (Region Store Memory inside contains memory)

structure Map where
  code : Nat
  heap : Nat
  top : Nat
  deriving DecidableEq, Repr

def Valid (x : Map) :=
  x.code ≤ 0x100000 ∧ x.heap ≤ 0x100000 ∧ 0x300000 ≤ x.top ∧ x.top < 2^64

instance (x : Map) : Decidable (Valid x) := by unfold Valid; infer_instance

variable {x : Map} {r q : Region} {write : Bool} {i a n : Nat}

theorem Valid.code (h : Valid x) : x.code ≤ 0x100000 :=
  h.1
theorem Valid.heap (h : Valid x) : x.heap ≤ 0x100000 :=
  h.2.1
theorem Valid.floor (h : Valid x) : 0x300000 ≤ x.top :=
  h.2.2.1
theorem Valid.limit (h : Valid x) : x.top < 2^64 :=
  h.2.2.2

/-- Checked u64 endpoint and u32 size. A reversed interval is never
interpreted as an empty interval by saturating subtraction. -/
def Checked (r : Region) :=
  r.start ≤ r.stop ∧ r.stop < 2^64 ∧ r.stop - r.start < 2^32

instance (r : Region) : Decidable (Checked r) := by unfold Checked; infer_instance

/-- Preserve the ordered region_perm tests even at shared endpoints.
The final Rust slop branch is impossible for a checked interval since
STACK_SLOP is zero. The call-frame layer runs separately. -/
def permission (x : Map) (r : Region) (write : Bool) : Bool :=
  if r.stop ≤ x.code then !write
  else if 0x100000 ≤ r.start ∧ r.stop ≤ 0x100000 + x.heap then true
  else if 0x200000 ≤ r.start ∧ r.stop ≤ 0x210000 then !write
  else if 0x210000 ≤ r.start ∧ r.stop ≤ 0x218000 then true
  else decide (0x300000 ≤ r.start ∧ r.stop ≤ x.top)

def allow (x : Map) (r : Region) (write : Bool) :=
  decide (Checked r) && permission x r write

/-- Exactly the intervals accepted for READ, before range arithmetic. -/
def Readable (x : Map) (r : Region) :=
  r.stop ≤ x.code ∨ (0x100000 ≤ r.start ∧ r.stop ≤ 0x100000 + x.heap) ∨
  (0x200000 ≤ r.start ∧ r.stop ≤ 0x210000) ∨ (0x210000 ≤ r.start ∧ r.stop ≤ 0x218000) ∨
  (0x300000 ≤ r.start ∧ r.stop ≤ x.top)

/-- For a nonempty range in a valid map, the entire write must fit
in one of these regions. Empty writes use the first matching region. -/
def Writable (x : Map) (r : Region) :=
  (0x100000 ≤ r.start ∧ r.stop ≤ 0x100000 + x.heap) ∨
  (0x210000 ≤ r.start ∧ r.stop ≤ 0x218000) ∨ (0x300000 ≤ r.start ∧ r.stop ≤ x.top)

theorem bounds (ok : allow x r write) : Checked r :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1

theorem arithmetic (ok : allow x r write) :
    r.start < 2^64 ∧ r.stop - r.start < 2^32 ∧
    r.start + (r.stop - r.start) = r.stop ∧ r.stop < 2^64 := by
  have h := bounds ok
  unfold Checked at h
  omega

theorem request :
    allow x ⟨a,a+n⟩ write ↔
      a < 2^64 ∧ n < 2^32 ∧ a+n < 2^64 ∧ permission x ⟨a,a+n⟩ write := by
  simp only [allow,Bool.and_eq_true,decide_eq_true_eq,Checked]
  constructor
  · rintro ⟨⟨_,endOk,len⟩,perm⟩
    exact ⟨by omega,by omega,endOk,perm⟩
  · rintro ⟨_,len,endOk,perm⟩
    exact ⟨⟨by omega,endOk,by omega⟩,perm⟩

theorem slop (ok : Checked r) : ¬ (x.top < r.start ∧ r.stop ≤ x.top + 0) := by
  unfold Checked at ok
  omega

theorem read_iff : allow x r false ↔ Checked r ∧ Readable x r := by
  simp only [allow,Bool.and_eq_true,decide_eq_true_eq]
  apply and_congr_right
  intro _
  unfold permission Readable
  repeat' split
  all_goals simp <;> omega

theorem write_iff (valid : Valid x) (positive : r.start < r.stop) :
    allow x r true ↔ Checked r ∧ Writable x r := by
  simp only [allow,Bool.and_eq_true,decide_eq_true_eq]
  unfold Valid at valid
  apply and_congr_right
  intro _
  unfold permission Writable
  repeat' split
  all_goals simp <;> omega

/-- An empty read also matches the right endpoint of each mapped region. -/
theorem emptyRead (valid : Valid x) : allow x ⟨a,a⟩ false ↔
    a ≤ x.code ∨ (0x100000 ≤ a ∧ a ≤ 0x100000 + x.heap) ∨
    (0x200000 ≤ a ∧ a ≤ 0x218000) ∨ (0x300000 ≤ a ∧ a ≤ x.top) := by
  rw [read_iff]
  unfold Valid at valid
  simp only [Checked,Readable]
  omega

/-- At a shared endpoint an empty request takes the earlier region's
permissions. In particular INPUT wins over OUTPUT, and a full heap wins
over INPUT. An empty request in a gap can fail. -/
theorem emptyWrite (valid : Valid x) : allow x ⟨a,a⟩ true ↔
    x.code < a ∧ ((0x100000 ≤ a ∧ a ≤ 0x100000 + x.heap) ∨
    (0x210000 < a ∧ a ≤ 0x218000) ∨ (0x300000 ≤ a ∧ a ≤ x.top)) := by
  unfold Valid at valid
  simp only [allow,Bool.and_eq_true,decide_eq_true_eq,Checked,permission]
  repeat' split
  all_goals simp <;> omega

theorem readable (ok : allow x r write) : allow x r false := by
  cases write with
  | false => exact ok
  | true =>
    simp only [allow,Bool.and_eq_true] at ok ⊢
    refine ⟨ok.1,?_⟩
    have perm := ok.2
    unfold permission at perm ⊢
    repeat' split
    all_goals simp_all

theorem bounded (valid : Valid x) (ok : allow x r write) : r.stop ≤ x.top := by
  have whereIn := (read_iff.mp (readable ok)).2
  unfold Valid at valid
  unfold Readable at whereIn
  omega

/-- Shrinking to a nonempty subrange is sound. An empty subrange can
select a different region at the shared endpoint. -/
theorem subrange (valid : Valid x) (ok : allow x r write)
    (within : contains r q) (positive : q.start < q.stop) :
    allow x q write := by
  simp only [contains,Bool.and_eq_true,decide_eq_true_eq] at within
  have live : r.start < r.stop := by omega
  cases write with
  | false =>
    rw [read_iff] at ok ⊢
    unfold Checked Readable at ok ⊢
    omega
  | true =>
    rw [write_iff valid live] at ok
    rw [write_iff valid positive]
    unfold Checked Writable at ok ⊢
    omega

theorem byte (valid : Valid x) (ok : allow x r write) (hit : inside r i) :
    allow x ⟨i,i+1⟩ write := by
  apply subrange valid ok _ (Nat.lt_succ_self i)
  simp only [inside,contains,Bool.and_eq_true,decide_eq_true_eq] at hit ⊢
  omega

theorem readByte (valid : Valid x) : allow x ⟨i,i+1⟩ false ↔
    i < x.code ∨ (0x100000 ≤ i ∧ i < 0x100000 + x.heap) ∨
    (0x200000 ≤ i ∧ i < 0x218000) ∨ (0x300000 ≤ i ∧ i < x.top) := by
  rw [read_iff]
  unfold Valid at valid
  simp only [Checked,Readable]
  omega

theorem writeByte (valid : Valid x) : allow x ⟨i,i+1⟩ true ↔
    (0x100000 ≤ i ∧ i < 0x100000 + x.heap) ∨
    (0x210000 ≤ i ∧ i < 0x218000) ∨ (0x300000 ≤ i ∧ i < x.top) := by
  rw [write_iff valid (Nat.lt_succ_self i)]
  unfold Valid at valid
  simp only [Checked,Writable]
  omega

theorem code (valid : Valid x) (positive : r.start < r.stop) (hi : r.stop ≤ x.code) :
    allow x r false := by
  rw [read_iff]
  exact ⟨by unfold Checked; have := valid.code; omega,.inl hi⟩

theorem input (lo : 0x200000 ≤ r.start) (positive : r.start < r.stop)
    (hi : r.stop ≤ 0x210000) : allow x r false := by
  rw [read_iff]
  exact ⟨by unfold Checked; omega,.inr (.inr (.inl ⟨lo,hi⟩))⟩

theorem permitted (valid : Valid x) (positive : r.start < r.stop) (checked : Checked r)
    (whereIn : Writable x r) (write : Bool) : allow x r write := by
  have ok := (write_iff valid positive).mpr ⟨checked,whereIn⟩
  cases write
  · exact readable ok
  · exact ok

theorem heap (valid : Valid x) (lo : 0x100000 ≤ r.start) (positive : r.start < r.stop)
    (hi : r.stop ≤ 0x100000 + x.heap) (write : Bool) : allow x r write := by
  apply permitted valid positive _ (.inl ⟨lo,hi⟩)
  unfold Checked
  have := valid.heap
  omega

theorem output (valid : Valid x) (lo : 0x210000 ≤ r.start) (positive : r.start < r.stop)
    (hi : r.stop ≤ 0x218000) (write : Bool) : allow x r write := by
  apply permitted valid positive _ (.inr (.inl ⟨lo,hi⟩))
  unfold Checked
  omega

/-- The abstract map permits larger stacks than the current runtime.
Whole ranges still have to fit a u32 length. -/
theorem stack (valid : Valid x) (lo : 0x300000 ≤ r.start) (positive : r.start < r.stop)
    (hi : r.stop ≤ x.top) (small : r.stop - r.start < 2^32) (write : Bool) :
    allow x r write := by
  exact permitted valid positive ⟨Nat.le_of_lt positive,Nat.lt_of_le_of_lt hi valid.limit,small⟩
    (.inr (.inr ⟨lo,hi⟩)) write

theorem stack_iff (valid : Valid x) (lo : 0x300000 ≤ r.start)
    (positive : r.start < r.stop) :
    allow x r write ↔ r.stop ≤ x.top ∧ r.stop - r.start < 2^32 := by
  exact ⟨fun ok => ⟨bounded valid ok,(bounds ok).2.2⟩,
    fun h => stack valid lo positive h.1 h.2 write⟩

def Gap (x : Map) (i : Nat) :=
  (x.code ≤ i ∧ i < 0x100000) ∨ (0x100000 + x.heap ≤ i ∧ i < 0x200000) ∨
  (0x218000 ≤ i ∧ i < 0x300000) ∨ x.top ≤ i

theorem gap (valid : Valid x) (hit : inside r i) (missing : Gap x i) :
    ¬ allow x r write := by
  intro ok
  have mapped := (readByte valid).mp (byte valid (readable ok) hit)
  unfold Valid at valid
  unfold Gap at missing
  omega

def ReadOnly (x : Map) (i : Nat) := i < x.code ∨ (0x200000 ≤ i ∧ i < 0x210000)

theorem readOnly (valid : Valid x) (ok : allow x r true) (hit : inside r i) :
    ¬ ReadOnly x i := by
  have mapped := (writeByte valid).mp (byte valid ok hit)
  unfold Valid at valid
  unfold ReadOnly
  omega

/-- Any log of permitted stores leaves every code byte, every INPUT
byte and every unmapped byte exactly as it was. -/
theorem unchanged (valid : Valid x) {ws : List Store}
    (ok : ∀ w ∈ ws, allow x w.range true) (cell : ReadOnly x i ∨ Gap x i) (m : Memory) :
    memory m ws i = m i := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have pass := ok w List.mem_cons_self
    have miss : ¬ inside w.range i := by
      intro hit
      exact cell.elim (readOnly valid pass hit) (fun h => gap valid hit h pass)
    simp only [memory,ite_eq_right miss]
    exact ih (fun u mem => ok u (.tail _ mem))

end SoraSwap.CodeC10OwnerMap
