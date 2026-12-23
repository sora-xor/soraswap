/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverGas

/-! Synthetic publication for the compiled cover transfer. The event
inherits its image, entry, stack and past instructions from the guest.
Only the operands used in this writer's selection window are modeled. -/
namespace GuestCover
open SoraSwap
open CodeC10GuestCalls (Invocation Site place)
open CodeC10ChildJournal (Observation)
open CodeC10HostFrame (Word release)
open CodeC10PrincipalChecks (coin user move)
open CodePublish (frame)
set_option Elab.async false

private def card := CodeC10Catalog.book[4]

private def literal (i : Nat) := BitVec.ofNat 64 (CodeC10Literals.start raw11 i - 48)

-- The incoming source and destination handles and the argument pointer.
-- The settlement asset passes through STATE_GET, unpack and a load at +8.
private def inputs : CodeSelection.Algebra Word where
  reg i := match i with
    | 24 => 0x130010
    | 23 => 0x130020
    | 9 => 0x110000
    | _ => 0
  frame := 0
  zero := 0
  literal := literal
  load b off := if b = 0x110200 ∧ off = 8 then 0x130030 else 0
  read key := if key = 24460 then 0x120020 else 0
  unpack schema ptr := if schema = 24560 ∧ ptr = 0x120020 then 0x110200 else 0
  authority := 0x130010
  subject := 0

private def publish (i : Nat) (w : Word) : Word :=
  match i,w.toNat with
  | 0,0x130010 => 0x200100
  | 1,0x130020 => 0x200200
  | 2,0x130030 => 0x200000
  | _,_ => w

private def spell : Nat → String
  | 0x130010 | 0x200100 => Identifier.text 369 senderId
  | 0x130020 | 0x200200 => Identifier.text 369 (user 18)
  | 0x130030 | 0x200000 => Identifier.text 369 coin
  | 0x110000 => "0.25"
  | _ => "0"

private def view (w : Word) := spell w.toNat

private def capture (s : Site) : Observation :=
  ⟨s.image,card,s.root,(CodeC10ByteTrace.state s.image.file s.visit.trail).stack,
   CodeC10ByteTrace.previous s.image.file s.visit.trail,
   ⟨inputs,⟨BitVec.ofNat 64,literal,publish⟩,view⟩⟩

def observation := capture (place guest visit)

theorem kind : observation.card.op = .transfer := rfl

private theorem image (j : Invocation)
    (ok : CodeC10ArgumentBrowser.launch seed (some record) = some j) : j.image = seed.ctx.image := by
  obtain ⟨_,_,_,_,rfl,_⟩ := (CodeC10ArgumentBrowser.started ok).frame
  rfl

private theorem listed (s : Site) (eq : s.image = seed.ctx.image) :
    CodeC10Entry.cards s.image = [card] := by
  rw [eq]
  rfl

private theorem released (s : Site) (eq : s.image = seed.ctx.image) :
    (release (capture s)).map (frame 0x2c) = some (frame 0x2c (move 0).regs) := by
  simp only [release,capture,eq]
  decide +kernel

private theorem kept (s : Site) : CodeC10ChildJournal.preserved (capture s) := by
  apply CodeC10ChildJournal.preserves.mpr
  intro i w hit
  clear hit
  change view (publish i w) = view w
  unfold publish
  split
  · rename_i h
    rw [view,view,h]
    rfl
  · rename_i h
    rw [view,view,h]
    rfl
  · rename_i h
    rw [view,view,h]
    rfl
  · rfl

private theorem compareVisit (j : Invocation) (v : CodeC10GuestHistory.Occurrence)
    (ok : CodeC10ArgumentBrowser.launch seed (some record) = some j)
    (closed : CodeC10GuestTree.Closed compiled bundle targetCalls j [] [⟨[],place j v⟩])
    (args : frame 0x2c (CodeC10PrincipalTree.Visit.mk j v).window.regs =
      frame 0x2c (move 0).regs) :
    CodeC10ChildJournal.compare [⟨[],place j v⟩] [capture (place j v)] = true := by
  let s := place j v
  have eq : s.image = seed.ctx.image := image j ok
  obtain ⟨op,c,id,_,w⟩ := CodeC10GuestTree.authorized
    (p := ⟨[],s⟩) (CodeC10ByteAudit.checked imageCoverage) closed List.mem_cons_self
  have member : c ∈ CodeC10Entry.cards s.image := w.card
  rw [listed s eq,List.mem_singleton] at member
  subst c
  obtain ⟨b,ok,regs⟩ := Option.map_eq_some_iff.mp (released s eq)
  rw [CodeC10ChildJournal.compare,Bool.and_eq_true,CodeC10ChildJournal.single]
  refine ⟨⟨⟨rfl,rfl,w.card,?_,w.pc,rfl,rfl,
    CodeC10ChildJournal.preserves.mp (kept s),?_⟩,Option.isSome_iff_exists.mpr ⟨_,ok⟩⟩,rfl⟩
  · exact id.trans (congrArg CodePolicy.number w.operation.symm)
  · intro t hit
    cases Option.some.inj (hit.symm.trans ok)
    exact regs.trans args.symm

theorem compared :
    CodeC10ChildJournal.compare [⟨[],place guest visit⟩] [observation] = true :=
  compareVisit guest visit launched journal.1 registers

end GuestCover
