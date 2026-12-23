/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ArgumentHeap
import SoraSwap.CodeC10ArgumentBytes
import SoraSwap.CodeC10GuestCalls
import SoraSwap.MixedRows

/-! Construct the initial argument table and result reservation of a C10
call after allocating all pointer atoms. The reservation does not modify
the result bytes. Word counts are checked again against the image. -/
namespace SoraSwap.CodeC10ArgumentStart
open CodeC10ArgumentHeap (Cursor Output Valid Packed Owned scatter packed Split)
open CodeC10ArgumentWords (read write outside atIndex roundtrip)
open CodeC10ArgumentBytes (slice envelope)
open CodeC10ControlStep (Bank)
open CodeC10BytePC (Word)
open CodeC10Region (Memory Region table inside)
open CodeC10GuestCalls (Invocation)
open CodeC10Guest (Context setup prepare)
open CodeC10Image (Root)
open CodeC10FrameAccess (Frame)
open NoritoChecksum (Bytes)

def start (o : Output) : Nat := if o.words.isEmpty then 0 else o.cursor.heap

def results (o : Output) := o.cursor.heap + 8*o.words.length

def bank (o : Output) (count : Nat) (b : Bank) : Bank := fun i => match i with
  | 10 => BitVec.ofNat 64 (start o)
  | 11 => BitVec.ofNat 64 o.words.length
  | 12 => BitVec.ofNat 64 (results o)
  | 13 => BitVec.ofNat 64 count
  | _ => b i

def memory (o : Output) := write o.mem (start o) o.words

def room (o : Output) (count : Nat) :=
  o.words.length ≤ 8192 ∧ 0 < count ∧ count ≤ 8192 ∧ results o + 8*count ≤ 0x200000

instance (o : Output) (count : Nat) : Decidable (room o count) := by unfold room; infer_instance

def install (c : Cursor) (m : Memory) (xs : List Bytes) (count : Nat) : Option Output := do
  guard (Valid c)
  let o ← scatter c m xs
  guard (room o count)
  return o

def input (o : Output) (count : Nat) (b : Bank) (source : AssetAccess.Entry)
    (ctx : Context) (r : Root) (steps : Nat) : Invocation :=
  ⟨source,ctx,r,bank o count b,memory o,steps⟩

def arguments (b : Bank) (m : Memory) :=
  (read m (b 10).toNat (b 11).toNat).mapM (fun w => envelope m w.toNat)

variable {c : Cursor} {m : Memory} {xs : List Bytes} {count : Nat} {o : Output}

theorem accepted : install c m xs count = some o ↔
    Valid c ∧ scatter c m xs = some o ∧ room o count := by
  simp only [install,bind,pure,Option.bind_eq_some_iff,Option.some.injEq]
  simp [guard]

theorem available (valid : Valid c) (short : xs.length ≤ 8192)
    (bounded : ∀ x ∈ xs, 0 < x.length ∧ x.length ≤ 336)
    (counted : 0 < count ∧ count ≤ 8192)
    (enough : c.heap + 344*xs.length + 8*count ≤ 0x200000) (m : Memory) :
    ∃ o, install c m xs count = some o := by
  obtain ⟨out,go,lim⟩ := CodeC10ArgumentHeap.capacity valid bounded (by omega) m
  have len := (packed valid go).count
  exact ⟨out,accepted.mpr ⟨valid,go,by unfold room results; omega⟩⟩

theorem layout (valid : Valid o.cursor) (fits : room o count) :
    start o % 8 = 0 ∧ start o + 8 * o.words.length ≤ results o ∧
    (o.words.length = 0 ↔ start o = 0) ∧ results o % 8 = 0 ∧
    o.cursor.heap ≤ results o ∧ results o + 8*count ≤ 0x200000 := by
  unfold Valid at valid
  unfold room results at fits
  simp only [start,results,List.isEmpty_iff,← List.length_eq_zero_iff]
  split <;> omega

theorem registers (fits : room o count) (valid : Valid o.cursor) (b : Bank) :
    ((bank o count b) 10).toNat = start o ∧ ((bank o count b) 11).toNat = o.words.length ∧
    ((bank o count b) 12).toNat = results o ∧ ((bank o count b) 13).toNat = count := by
  have h := layout valid fits
  unfold room at fits
  simp only [bank,BitVec.toNat_ofNat]
  omega

theorem tables (fits : room o count) (valid : Valid o.cursor) :
    table (start o) o.words.length = some ⟨start o,start o+8*o.words.length⟩ ∧
    table (results o) count = some ⟨results o,results o+8*count⟩ := by
  have h := layout valid fits
  unfold room at fits
  simp only [table,CodeC10Region.region,Nat.mul_comm _ 8]
  constructor <;> split <;> try omega
  all_goals split <;> first | rfl | omega

theorem retained (fits : room o count) {i : Nat} (before : Owned o.cursor i) :
    memory o i = o.mem i := by
  apply outside
  simp only [start,List.isEmpty_iff,← List.length_eq_zero_iff]
  unfold Owned at before
  unfold room results at fits
  split <;> omega

theorem reserveOnly (ok : install c m xs count = some o)
    {i : Nat} (inResult : results o ≤ i ∧ i < results o + 8 * count) :
    memory o i = m i := by
  obtain ⟨valid,go,fits⟩ := accepted.mp ok
  have h := layout (packed valid go).valid fits
  refine (outside o.mem (start o) o.words i (by omega)).trans ?_
  apply CodeC10ArgumentHeap.untouched valid go
  unfold Owned
  omega

theorem copied (ok : install c m xs count = some o) {i : Nat} {raw : Bytes}
    (hit : xs[i]? = some raw) :
    ∃ w, o.words[i]? = some w ∧ CodeC10WordMemory.load (memory o) (start o+8*i) = w ∧
      CodeC10ArgumentHeap.Contains c o.cursor (memory o) w raw ∧
      slice (memory o) w.toNat raw.length = raw := by
  obtain ⟨valid,go,fits⟩ := accepted.mp ok
  obtain ⟨w,word,aligned,addr,bound,pos,block⟩ := (packed valid go).copied _ _ hit
  refine ⟨w,word,atIndex o.mem (start o) word,⟨aligned,addr,bound,pos,?_⟩,?_⟩
  · intro j lt
    obtain ⟨inside,no,eq⟩ := block j lt
    exact ⟨inside,no,(retained fits inside).trans eq⟩
  · apply List.ext_getElem (CodeC10ArgumentBytes.length ..)
    intro j left right
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem left,CodeC10ArgumentBytes.atIndex _ _ right]
    obtain ⟨inside,_,eq⟩ := block j right
    rw [retained fits inside,eq]

theorem readWords (ok : install c m xs count = some o) (b : Bank) :
    read (memory o) ((bank o count b) 10).toNat ((bank o count b) 11).toNat = o.words := by
  obtain ⟨valid,go,fits⟩ := accepted.mp ok
  obtain ⟨r10,r11,_⟩ := registers fits (packed valid go).valid b
  rw [r10,r11]
  exact roundtrip ..

theorem selected {ws : List Word} {f : Word → Option Bytes}
    (len : ws.length = xs.length)
    (each : ∀ (i : Nat) raw, xs[i]? = some raw → ∃ w, ws[i]? = some w ∧ f w = some raw) :
    ws.mapM f = some xs := by
  induction xs generalizing ws with
  | nil => rw [List.length_eq_zero_iff.mp len]; rfl
  | cons x xs ih =>
    cases ws with
    | nil => simp at len
    | cons w ws =>
      obtain ⟨u,pos,eq⟩ := each 0 x rfl
      cases Option.some.inj pos
      have next := ih (Nat.succ.inj len) (fun i => each (i+1))
      simp [List.mapM_cons,eq,next]

theorem envelopes {p : IdSyntax.Profile} {d : UInt16} {vs : AssetValues.Values}
    (ok : install c m xs count = some o) (aligned : MixedRows.Aligned p d vs xs) (b : Bank) :
    arguments (bank o count b) (memory o) = some xs := by
  obtain ⟨valid,go,_⟩ := accepted.mp ok
  rw [arguments,readWords ok]
  apply selected (packed valid go).count
  intro i raw hit
  have lt : i < vs.length := by
    rw [← aligned.count]
    exact (List.getElem?_eq_some_iff.mp hit).1
  obtain ⟨other,eq,verified⟩ := aligned.atIndex i _ _ (List.getElem?_eq_getElem lt)
  cases Option.some.inj (eq.symm.trans hit)
  obtain ⟨w,get,_,_,bytes⟩ := copied ok hit
  exact ⟨w,get,CodeC10ArgumentBytes.exact verified bytes⟩

theorem entered {ctx : Context} {r : Root} {f : Frame} {b : Bank}
    (ok : install c m xs count = some o)
    (go : setup ctx r (bank o count b) = some f) :
    table (start o) xs.length = some f.args ∧ table (results o) count = some f.results ∧
    f.words = count ∧
    ∃ ss s, CodeC10Directory.directory ctx.image.file = some ss ∧ s ∈ ss ∧
      s.root = r.address / 4 ∧ s.args = xs.length ∧ s.results = count := by
  obtain ⟨yes,placed,fits⟩ := accepted.mp ok
  have pack := packed yes placed
  obtain ⟨r10,r11,r12,r13⟩ := registers fits pack.valid b
  obtain ⟨ss,s,rows,mem,pc,_,_,args,res,lenA,lenR,size⟩ :=
    CodeC10Directory.sourced (CodeC10Guest.admitted go).1
  change ((bank o count b) 11).toNat = s.args at lenA
  change ((bank o count b) 13).toNat = s.results at lenR
  change table ((bank o count b) 10).toNat s.args = some f.args at args
  change table ((bank o count b) 12).toNat s.results = some f.results at res
  rw [r11,pack.count] at lenA
  rw [r13] at lenR
  rw [r10,← lenA] at args
  rw [r12,← lenR] at res
  exact ⟨args,res,size.trans lenR.symm,ss,s,rows,mem,pc,lenA.symm,lenR.symm⟩

end SoraSwap.CodeC10ArgumentStart
