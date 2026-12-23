/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10CallIsolation

/-! Local noninterference at a concrete dispatch. With public inputs,
frames and bounds fixed, varying private bytes has no effect on
preflight failure, successful decoding or the two descriptors used by
the launch procedure. -/
namespace SoraSwap.CodeC10CallAdmission
open CodeC10CallInspect (span Outside Inputs)
open CodeC10CallOwner (descriptors Descriptors)
open CodeC10MemoryPort (Space Same single fetch)
open CodeC10ReturnAccess (Public Target)
open CodeC10GuestHistory (Occurrence)
open CodeC10ChildRequest (Binding extract equalBytes)
open CodeC10ChildCapture (capture Tape)
open CodeC10TargetRows (Call)
open CodeC10ChildSchema (Spec)
open CodeC10Image (File)
open CodeC10BytePC (Word)
open NoritoChecksum (Bytes)

def check (f : File) (c : Call) (s : Spec) (v : Occurrence) (h : Nat)
    (l : Target) (p : Space) : Option Tape := do
  guard ((v.regs 13).toNat = s.width)
  guard (CodeC10CallInspect.check ⟨f.size-48,l.stackTop⟩ l p v)
  guard (descriptors f c h l.labels p.frames v)
  let t ← capture s (single p) (fetch p) (v.regs 12).toNat
  guard (CodeC10CallData.inspect f h l.labels p (v.regs 12).toNat s t)
  return t

variable {f : File} {c : Call} {s : Spec} {v : Occurrence} {h : Nat} {l : Target}
  {p q : Space} {t : Tape} {zs : List CodeC10Region.Region} {w : Word} {xs : Bytes}

theorem exact :
    check f c s v h l p = some t ↔
      (v.regs 13).toNat = s.width ∧
      CodeC10CallInspect.check ⟨f.size-48,l.stackTop⟩ l p v ∧
      descriptors f c h l.labels p.frames v ∧
      capture s (single p) (fetch p) (v.regs 12).toNat = some t ∧
      CodeC10CallData.inspect f h l.labels p (v.regs 12).toNat s t := by
  constructor
  · intro ok
    simp only [check,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨_,width,_,reg,_,desc,_,tape,_,args,rfl⟩ := ok
    simp [guard] at width reg desc args
    exact ⟨width,reg,desc,tape,args⟩
  · rintro ⟨width,reg,desc,tape,args⟩
    simp [check,guard,width,reg,desc,tape,args]

theorem changed (same : Outside l.labels p q) (ok : check f c s v h l p = some t) :
    check f c s v h l q = some t := by
  obtain ⟨width,regs,desc,typed,seen⟩ := exact.mp ok
  have new := CodeC10CallIsolation.captured same typed seen
  rw [CodeC10CallInspect.insensitive same] at regs
  rw [same.frames] at desc
  exact exact.mpr ⟨width,regs,desc,new⟩

theorem insensitive (same : Outside l.labels p q) :
    check f c s v h l p = check f c s v h l q := by
  cases hp : check f c s v h l p with
  | some t => exact (changed same hp).symm
  | none =>
    cases hq : check f c s v h l q with
    | none => rfl
    | some t => exact hp.symm.trans (changed same.symm hq)

theorem unchanged (same : Same p q) : check f c s v h l p = check f c s v h l q := by
  simp only [check,CodeC10CallInspect.unchanged same,same.frames,CodeC10MemoryPort.views same,
    CodeC10MemoryPort.loads same,CodeC10CallData.unchanged same]

theorem bytes (same : Outside zs p q) (pub : Public zs (span w.toNat xs.length)) :
    equalBytes (single p) w xs ↔ equalBytes (single q) w xs := by
  simp only [equalBytes,List.all_eq_true]
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hit
  have lt := List.mem_range.mp hit
  rw [CodeC10CallIsolation.byte same pub (Nat.le_add_right _ i) (Nat.add_lt_add_left lt _)]

theorem bound (desc : Descriptors f c h zs p.frames v)
    (same : Outside zs p q) (address : String) :
    Binding f c address v.regs (single p) ↔ Binding f c address v.regs (single q) := by
  unfold Binding
  apply and_congr_right
  intro size
  have dest : Public zs (span (v.regs 10).toNat
      (PointerEnvelope.wrap 6 (ClientEcho.utf8 address)).length) := by
    rw [PointerEnvelope.length,size]
    exact desc.address.1.2.2.2
  have binding : Public zs (span (v.regs 11).toNat
      (PointerEnvelope.wrap 9 (CodeC10Literals.payload f c.index)).length) := by
    rw [PointerEnvelope.length]
    exact desc.binding.1.2.2.2
  rw [bytes same dest,bytes same binding]

structure Accepted (f : File) (c : Call) (s : Spec) (v : Occurrence) (h : Nat)
    (l : Target) (p : Space) (t : Tape) : Prop where
  count : (v.regs 13).toNat = s.width
  inputs : Inputs ⟨f.size-48,l.stackTop⟩ l p v
  descriptors : Descriptors f c h l.labels p.frames v
  data : CodeC10CallData.Checked f h l.labels p (v.regs 12).toNat s t
  privateBytes : ∀ q, Outside l.labels p q → check f c s v h l q = some t ∧
    ∀ address count, extract f l.stackTop c address s count v.regs (single p) (fetch p) =
      extract f l.stackTop c address s count v.regs (single q) (fetch q)

theorem accepted (ok : check f c s v h l p = some t) : Accepted f c s v h l p t := by
  obtain ⟨width,reg,desc,tape,ins⟩ := exact.mp ok
  have checked := CodeC10CallOwner.checked desc
  refine ⟨width,CodeC10CallInspect.checked reg,checked,
    CodeC10CallData.checked (CodeC10ChildCapture.exact tape) ins,?_⟩
  intro q same
  have passed := changed same ok
  have typed := (exact.mp passed).2.2.2.1
  refine ⟨passed,?_⟩
  intro address count
  simp only [extract,bound checked same address,tape,typed]

end SoraSwap.CodeC10CallAdmission
