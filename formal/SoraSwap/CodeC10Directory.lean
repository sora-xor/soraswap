/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Schema
import SoraSwap.CodeC10MemoryPort

/-! Decode CNTR field 9 and derive strict frames from the live register
bank and the code image, including private call targets. -/
namespace SoraSwap.CodeC10Directory
open CodeC10Header (Header part next)
open CodeC10Image (File)
open CodeQuoteIR (Shape)
open CodeC10Schema (measure forest Widths measured drop)
open CodeC10FrameAccess (Frame)
open CodeC10ControlStep (Bank)
open CodeC10Region (table)

def shape (pc size a r : Header) : Option Shape := do
  guard (pc.size = 8 ∧ pc.raw % 4 = 0 ∧ size.size = 4 ∧ size.raw % 16 = 0 ∧ size.raw ≤ 4194304)
  let args ← measure a
  let [w] ← measure r | none
  guard (args.sum ≤ 8192 ∧ 0 < w ∧ w ≤ 8192)
  return ⟨pc.raw / 4,size.raw,args.sum,w⟩

def row (h : Header) : Option Shape := do
  let (pc,t) ← next h
  let (size,t) ← next t
  let (a,t) ← next t
  let (r,t) ← next t
  guard (t.size = 0)
  shape pc size a r

def rows : Nat → Header → Option (List Shape)
  | 0,h => if h.size = 0 then some [] else none
  | n+1,h => do
    let (v,t) ← next h
    let s ← row v
    return s :: (← rows n t)

def directory (f : File) : Option (List Shape) := do
  let h ← CodeC10Literals.metadata f 9
  let n := part h.raw 0 8
  guard (8 ≤ h.size ∧ n ≤ h.size - 8)
  rows n (drop h 8)

def lookup (f : File) (i : Nat) :=
  (directory f).bind fun ss => ss.find? (fun s => s.root == i)

def frame (s : Shape) (b : Bank) : Option Frame := do
  let sp := (b 31).toNat
  guard (s.bytes ≤ sp ∧ (b 11).toNat = s.args ∧ (b 13).toNat = s.results)
  let a ← table (b 10).toNat s.args
  let r ← table (b 12).toNat s.results
  return ⟨⟨sp-s.bytes,sp⟩,a,r,s.results⟩

def descriptor (f : File) (i : Nat) (b : Bank) :=
  (lookup f i).bind fun s => frame s b

variable {pc size a r h : Header} {s : Shape} {ss : List Shape} {n : Nat}

theorem dimensions (ok : shape pc size a r = some s) :
    s.root * 4 = pc.raw ∧ s.bytes = size.raw ∧
    ∃ xs ys ws, forest a = some xs ∧ forest r = some ys ∧
      Widths xs ws ∧ ws.sum = s.args ∧ Widths ys [s.results] := by
  simp only [shape,bind,Option.bind_eq_some_iff,pure] at ok
  obtain ⟨_,g,ws,l,rs,u,v⟩ := ok
  simp [guard] at g
  split at v <;> try contradiction
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp v
  cases Option.some.inj eq
  obtain ⟨xs,x,left⟩ := measured.mp l
  obtain ⟨ys,y,right⟩ := measured.mp u
  exact ⟨by dsimp; omega,rfl,xs,ys,ws,x,y,left,rfl,right⟩

theorem counted (ok : rows n h = some ss) :
    ss.length = n ∧ ∀ s ∈ ss, ∃ v, row v = some s := by
  induction n generalizing h ss with
  | zero =>
    rw [rows] at ok
    split at ok <;> simp_all
  | succ n ih =>
    simp only [rows,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨⟨v,t⟩,_,z,hit,rest,seen,rfl⟩ := ok
    obtain ⟨len,sub⟩ := ih seen
    refine ⟨by simp [len],fun s mem => ?_⟩
    rcases List.mem_cons.mp mem with eq|later
    · exact ⟨v,eq ▸ hit⟩
    · exact sub _ later

theorem sourced {f : File} {i : Nat} {b : Bank} {d : Frame}
    (ok : descriptor f i b = some d) :
    ∃ ss s, directory f = some ss ∧ s ∈ ss ∧ s.root = i ∧
      d.stack.stop = (b 31).toNat ∧ d.stack.stop - d.stack.start = s.bytes ∧
      table (b 10).toNat s.args = some d.args ∧ table (b 12).toNat s.results = some d.results ∧
      (b 11).toNat = s.args ∧ (b 13).toNat = s.results ∧ d.words = s.results := by
  obtain ⟨s,hit,built⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨ss,parsed,atPc⟩ := Option.bind_eq_some_iff.mp hit
  simp only [frame,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at built
  obtain ⟨_,g,_,args,_,results,rfl⟩ := built
  simp [guard] at g
  have found := List.find?_some atPc
  exact ⟨ss,s,parsed,List.mem_of_find?_eq_some atPc,
    beq_iff_eq.mp found,rfl,by dsimp; omega,args,results,g.2.1,g.2.2,rfl⟩

end SoraSwap.CodeC10Directory
