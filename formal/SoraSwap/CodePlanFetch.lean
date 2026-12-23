/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePlanImage

/-!
Fetch private planner instructions from the checked executable. Each
interpreter can read only its own ranges. Lookup tables are in descending
PC order so a jump into an unlisted gap yields none.
-/
namespace SoraSwap.CodePlanFetch
open CodeImage (File)
open CodeFillBlocks (slice)
open CodePlanBlocks
open CodePlanImage (Verified)

abbrev Table := List (Nat × List Nat)
abbrev Program := Nat → Option Nat

def select : Table → Program
  | [] => fun _ => none
  | (lo,words)::rest => fun pc => if pc < lo then select rest pc else words[pc-lo]?

def read (f : File) (blocks : Table) :=
  blocks.map fun (pc,ws) => (pc,slice f pc ws.length)

def entry : Table := [(7466,missing),(7450,assets),(7263,first),(7214,opening),(7156,align)]
def visit : Table := [(7982,complete),(7487,impact),(7466,missing),(7331,test)]
def sidesAt : Table := [(7917,dry),(7844,reverseSides),(7593,limits),(7542,sides)]
def tail : Table := [(7964,advance),(7939,move),(7923,stopTest),(7822,continueTest)]
def push : Table :=
  [(7885,FillPush.elseCode),(7806,FillPush.totalCode),(7782,FillPush.unwrapCode),
    (7753,FillPush.appendCode),(7719,FillPush.updateCode),(7701,FillPush.checkCode),
    (3025,FillPush.multiplierCode),(2991,FillPush.adjustCode)]
def outer : Table := [(7383,FillExit.exitCode),(7310,FillExit.allocateCode),(7134,FillExit.frameCode)]

def tables := [entry,visit,sidesAt,tail,push,outer,callees.reverse]

set_option maxRecDepth 10000 in
theorem listed : tables.all (fun t => t.all (fun p => decide (p ∈ ranges))) = true := by
  decide +kernel

theorem exact {f : File} (image : Verified f) {blocks : Table} (hit : blocks ∈ tables) :
    read f blocks = blocks := by
  have mem := List.all_eq_true.mp listed blocks hit
  apply List.map_congr_left (g := id) (l := blocks) _ |>.trans (List.map_id _)
  rintro ⟨pc,ws⟩ h
  have code : slice f pc ws.length = ws :=
    (image.code _ (of_decide_eq_true (List.all_eq_true.mp mem _ h))).2
  simp only [code,id]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem push_eq : select push = FillPush.program := by
  funext pc
  simp only [select,push,FillPush.program]
  have m : FillPush.multiplierCode.length = 27 := rfl
  have t : FillPush.totalCode.length = 16 := rfl
  have u (h : 7822 ≤ pc) : FillPush.totalCode[pc-7806]? = none :=
    List.getElem?_eq_none (by omega)
  have v (h : 3052 ≤ pc) : FillPush.multiplierCode[pc-3025]? = none :=
    List.getElem?_eq_none (by omega)
  repeat' split <;> try omega
  all_goals try rw [u (by omega)]
  all_goals try rw [v (by omega)]
  all_goals rfl

end SoraSwap.CodePlanFetch
