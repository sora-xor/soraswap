/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeOperands

/-! Inductive assertions at each intermediate word. The two account
pointers can be at different addresses. Compare the validated envelopes.
The integer result and inverted account result come from the guest step. -/
namespace SoraSwap.BridgeComparison
open CodeC10Image (File)
open CodeC10ControlStep (fetchAt read)
open CodeC10GuestISA (set update calculate)
open CodeC10Guest (Context State step reply current)
open CodeC10MemoryPort (single)
open CodeC10Literals (numeric)
open BridgePredecessors (expected interior)
open BridgeOperands (Mapped responds agrees Integer HeapAccount Inputs mapped constant reference
  data service zeroWord)
open IdSyntax (Profile)
open NoritoChecksum (Bytes)

def Ready (p : Profile) (f : File) (bs : Bytes) (s : State) : Nat → Prop
  | 1769 => Integer (single s.space) (s.regs 22) 0 ∧ Mapped f (single s.space)
  | 1770 => Integer (single s.space) (s.regs 10) 0 ∧ Mapped f (single s.space)
  | 1771 => Integer (single s.space) (s.regs 10) 0 ∧ Integer (single s.space) (s.regs 11) 0
  | 1772 => s.regs 10 = 1
  | 1815 | 1816 => HeapAccount p (single s.space) (s.regs 10) bs ∧
      HeapAccount p (single s.space) (s.regs 5) bs
  | 1817 => HeapAccount p (single s.space) (s.regs 11) bs ∧
      HeapAccount p (single s.space) (s.regs 5) bs
  | 1818 | 1819 => HeapAccount p (single s.space) (s.regs 10) bs ∧
      HeapAccount p (single s.space) (s.regs 11) bs
  | 1820 => s.regs 10 = 1
  | 1821 => s.regs 22 = 1
  | 1822 => s.regs 17 = 0
  | _ => True

variable {p : Profile} {c : Context} {s u : State} {i : Nat} {bs : Bytes} {f : File}

theorem outside (h : interior i = false) : Ready p f bs s i := by
  simp only [interior,decide_eq_false_iff_not] at h
  unfold Ready
  split <;> first | trivial | omega

theorem copy {dst src : Nat} (go : step c s = some u)
    (fetch : fetchAt c.image.file s.trail.frame.pc = some (.immediate 0x20 dst src 0)) :
    u.regs = update (current s) (set dst (CodeC10ControlStep.read (current s) src)) ∧
      u.space = s.space := by
  exact data (a := .immediate .add dst src 0) go fetch rfl (fun _ => rfl) (by simp) (by
    intro r h
    simp [reply,CodeC10GuestISA.eval,calculate] at h
    exact h.symm) rfl

theorem publish (host : responds p c s 0xe0 = true) (go : step c s = some u)
    (fetch : fetchAt c.image.file s.trail.frame.pc = some (.syscall 0xe0))
    (high : 0x100000 ≤ (current s 10).toNat) :
    u.regs = current s ∧ u.space = s.space := by
  have model : reference p 0xe0 (current s) (single s.space) = some ⟨[],[]⟩ := by
    simp [reference,guard,high]
  exact data go fetch rfl (fun _ => rfl) (by decide) (service host model rfl) rfl

theorem advance (ok : numeric c.image.file 4 ⟨.integer,0,0⟩) (host : agrees p c s i = true)
    (source : Inputs p c.image.file 0 bs bs i s) (inv : Ready p c.image.file bs s i)
    (hit : interior (i+1) = true) (fetch : fetchAt c.image.file s.trail.frame.pc = some (expected i))
    (go : step c s = some u) : Ready p c.image.file bs u (i+1) := by
  simp only [interior,decide_eq_true_eq] at hit
  have cases' : i = 1768 ∨ i = 1769 ∨ i = 1770 ∨ i = 1771 ∨ i = 1814 ∨ i = 1815 ∨
      i = 1816 ∨ i = 1817 ∨ i = 1818 ∨ i = 1819 ∨ i = 1820 ∨ i = 1821 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨mem,w,ld,num⟩ := source.1 rfl
    obtain ⟨regs,space⟩ := data (a := .load 22 31 160) (res := set 22 w) go fetch
      rfl (fun _ => rfl) (by decide) (by
        intro r h
        simp only [reply,CodeC10GuestISA.eval,ld,Option.map_some,Option.some.injEq] at h
        exact h.symm) rfl
    rw [show 1768+1 = 1769 by rfl,Ready,regs,space]
    exact ⟨num,mem⟩
  · obtain ⟨regs,space⟩ := copy (dst := 10) (src := 22) go fetch
    rw [show 1769+1 = 1770 by rfl,Ready,regs,space]
    exact inv
  · obtain ⟨regs,space⟩ := data (res := set 11 (zeroWord c.image.file)) go fetch
      (constant ok) (fun _ => rfl) (by simp) (fun _ h => (Option.some.inj h).symm) rfl
    rw [show 1770+1 = 1771 by rfl,Ready,regs,space]
    exact ⟨inv.1,mapped ok inv.2⟩
  · have model : reference p 0x1010a (current s) (single s.space) = some (set 10 1) := by
      have a : Integer (single s.space) (current s 10) 0 := inv.1
      have b : Integer (single s.space) (current s 11) 0 := inv.2
      unfold Integer at a b
      simp [reference,a,b]
    obtain ⟨regs,_⟩ := data go fetch rfl (fun _ => rfl) (by decide) (service host model rfl) rfl
    rw [show 1771+1 = 1772 by rfl,Ready,regs]
    rfl
  · obtain ⟨regs,space⟩ := copy (dst := 10) (src := 9) go fetch
    rw [show 1814+1 = 1815 by rfl,Ready,regs,space]
    exact source.2 rfl
  · obtain ⟨regs,space⟩ := publish (p := p) host go fetch inv.1.1
    rw [show 1815+1 = 1816 by rfl,Ready,regs,space]
    exact inv
  · obtain ⟨regs,space⟩ := copy (dst := 11) (src := 10) go fetch
    rw [show 1816+1 = 1817 by rfl,Ready,regs,space]
    exact inv
  · obtain ⟨regs,space⟩ := copy (dst := 10) (src := 5) go fetch
    rw [show 1817+1 = 1818 by rfl,Ready,regs,space]
    exact ⟨inv.2,inv.1⟩
  · obtain ⟨regs,space⟩ := publish (p := p) host go fetch inv.1.1
    rw [show 1818+1 = 1819 by rfl,Ready,regs,space]
    exact inv
  · have model : reference p 0x5f (current s) (single s.space) = some (set 10 1) := by
      have a : HeapAccount p (single s.space) (current s 10) bs := inv.1
      have b : HeapAccount p (single s.space) (current s 11) bs := inv.2
      simp [reference,a.2.2,b.2.2]
    obtain ⟨regs,_⟩ := data go fetch rfl (fun _ => rfl) (by decide) (service host model rfl) rfl
    rw [show 1819+1 = 1820 by rfl,Ready,regs]
    rfl
  · obtain ⟨regs,_⟩ := copy (dst := 22) (src := 10) go fetch
    rw [show 1820+1 = 1821 by rfl,Ready,regs]
    exact inv
  · have one : s.regs 22 = 1 := inv
    obtain ⟨regs,_⟩ := data (a := .immediate .xor 17 22 1) (res := set 17 0)
      go fetch rfl (fun _ => rfl) (by decide) (by
        intro r h
        simp [reply,CodeC10GuestISA.eval,calculate,CodeC10ControlStep.read,current,CodeC10ByteTrace.bank,one] at h
        exact h.symm) rfl
    rw [show 1821+1 = 1822 by rfl,Ready,regs]
    rfl

end SoraSwap.BridgeComparison
