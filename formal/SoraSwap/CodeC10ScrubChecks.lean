/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ScrubTree

/-! Boundary controls for an old VM with a public argument, two private
regions and a tagged register. Values here are synthetic. -/
namespace SoraSwap.CodeC10ScrubChecks
open CodeC10ScrubState (Image attempt clean)
open CodeC10ScrubRecorder (Log)
open CodeC10ScrubHistory (Edit apply)
open CodeC10Region (Region)
open CodeC10Bitmap (Byte)

def sample (n : Byte) : Image :=
  ⟨⟨48,64,0x310000⟩,0x310000,
    fun i => if i = 0x100001 ∨ i = 0x100002 ∨ i = 0x300004 then n else 9,
    [⟨0x100001,0x100003⟩,⟨0x300004,0x300005⟩],
    ⟨fun i => if i = 0 then 0 else if i = 30 then n.zeroExtend 64 else 45,
     fun i => i == 30,false⟩,false,⟨[n],[n],[n]⟩,some ⟨true,3,5,6,[]⟩⟩

def inspect (s : Image) :=
  (s.mem 0x100000,s.mem 0x100001,s.mem 0x100002,s.mem 0x300004,s.regs.words 30,
   s.regs.words 29,s.regs.dirty,s.labels,s.logs)

theorem cleared :
    (clean (sample 21)).map inspect == some (9,0,0,0,0,45,true,[],⟨[],[],[]⟩) := by
  decide +kernel

def log (s : Image) := s.recorder.map fun d =>
  (d.ordinal,d.rows.map (fun z => (z.stamp.ordinal,z.stamp.offset,z.old,z.after)))

theorem retained : (clean (sample 21)).bind log =
    some (8,[(6,0,21,0),(6,1,21,0),(7,0,21,0)]) := by
  decide +kernel

theorem hidden (a b : Byte) :
    (clean (sample a)).map CodeC10ScrubIsolation.reuse =
    (clean (sample b)).map CodeC10ScrubIsolation.reuse := by
  apply CodeC10ScrubIsolation.isolated
  refine ⟨rfl,rfl,rfl,rfl,?_,?_,rfl⟩
  · intro i miss
    have late : i ≠ 0x300004 := by
      rintro rfl
      exact miss ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,by decide⟩
    have early : ¬(i = 0x100001 ∨ i = 0x100002) := by
      intro bad
      apply miss
      refine ⟨_,List.mem_cons_self,?_⟩
      dsimp [sample]
      omega
    simp [sample,late,early]
  · intro i miss
    have other : i ≠ 30 := by rintro rfl; exact miss ⟨by decide,by decide,rfl⟩
    simp [sample,other]

def refused (s : Image) := (!(attempt s).1,inspect (attempt s).2,log (attempt s).2)

def failures : List Image :=
  [{sample 21 with recorder := some ⟨true,2,5,6,[]⟩},
   {sample 21 with recorder := some ⟨true,3,5,2^64-2,[]⟩},
   {sample 21 with recorder := some ⟨false,3,5,6,[]⟩},
   {sample 21 with labels := [⟨0x100001,0x100003⟩,⟨0x200000,0x200001⟩]},
   {sample 21 with labels := [⟨0x100001,0x100003⟩,⟨0x100002,0x100005⟩]}]

theorem atomic : failures.all (fun s => refused s == (true,inspect s,log s)) := by
  decide +kernel

def replace (slots : Nat) : List Edit :=
  [⟨⟨⟨0x100002,0x100003⟩,fun _ => 13⟩,false,slots⟩,
   ⟨⟨⟨0x100001,0x100004⟩,fun _ => 22⟩,true,2⟩]

theorem split : ((apply (sample 21) (replace 3)).bind clean).map
    (fun s => (s.mem 0x100001,s.mem 0x100002,s.mem 0x100003)) = some (0,13,0) ∧
    (apply (sample 21) (replace 2)).isNone := by
  decide +kernel

end SoraSwap.CodeC10ScrubChecks
