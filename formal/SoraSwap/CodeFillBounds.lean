/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFillResult

/-!
The trace records payload reads, excluding the initial list count load.
The two header words contain the length and capacity. Each live row
contributes four consecutive eight-byte reads, even for repeated bin keys.
-/
namespace SoraSwap.CodeFillBounds
open CodeImage (File)
open CodeFillImage (Verified)
open CodeFillRun (Result execute)
open CodeFillResult (addresses accepted Funded)
open FillHeap (Allocated Represents Heap addr bytes)
open FillReader (Reg)
open SwapExecution (Write)
open SwapFees (Inventory)

theorem span (b i n : Nat) :
    addresses b i n = List.range' (b + 16 + 32*i) (4*n) 8 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [addresses,ih,show 4*(n+1) = 4 + 4*n by omega,← List.range'_append]
    rw [show b + 16 + 32*(i+1) = b + 16 + 32*i + 8*4 by omega]
    congr 1
    simp [FillReader.reads,addr,List.range']
    omega

theorem member (b n x : Nat) :
    x ∈ addresses b 0 n ↔ ∃ i j, i < n ∧ j < 4 ∧ x = addr b i j := by
  rw [span,List.mem_range']
  constructor
  · rintro ⟨offset,bound,rfl⟩
    exact ⟨offset / 4,offset % 4,by omega,by omega,by unfold addr; omega⟩
  · rintro ⟨i,j,live,field,rfl⟩
    exact ⟨4*i+j,by omega,by unfold addr; omega⟩

structure Safe (b : Nat) (ws : List Write) (z : Result) : Prop where
  rows : z.rows = ws
  payload : z.addresses = List.range' (b+16) (4*ws.length) 8
  count : z.addresses.length = 4*ws.length
  unique : z.addresses.Nodup
  live : ∀ i j, j < 4 → (addr b i j ∈ z.addresses ↔ i < ws.length)
  header : b ∉ z.addresses ∧ b+8 ∉ z.addresses
  access : ∀ x ∈ z.addresses, x % 8 = 0 ∧ b+16 ≤ x ∧
    x+8 ≤ b+16+32*ws.length ∧ x+8 ≤ b+bytes ∧ x+8 ≤ 2^64

variable {f g : File} {d : Bool} {m m' : Heap} {r r' : Reg} {b : Nat}
  {ws : List Write} {z : Result} {k : Int} {s : Inventory}

theorem bounds (ok : Verified f) (region : Allocated b) (ptr : r 6 = .raw b)
    (rep : Represents b m ws) (run : execute f d m r k s = some z) :
    Safe b ws z := by
  have exactRows := ((accepted ok region ptr rep k).mp run).2
  have words : z.addresses = addresses b 0 ws.length := by rw [exactRows]; rfl
  have payload : z.addresses = List.range' (b+16) (4*ws.length) 8 := by
    rw [words,span,Nat.mul_zero,Nat.add_zero]
  refine ⟨by rw [exactRows]; rfl,payload,by rw [payload,List.length_range'],
    by rw [payload]; exact List.nodup_range' 8,?_,?_,?_⟩
  · intro i j field
    rw [words,member]
    constructor
    · rintro ⟨row,col,live,small,eq⟩
      rw [((FillHeap.distinct field small).mp eq).1]
      exact live
    · exact fun live => ⟨i,j,live,field,rfl⟩
  · rw [payload,List.mem_range',List.mem_range']
    constructor <;> rintro ⟨i,_,eq⟩ <;> omega
  · intro x hit
    rw [words,member] at hit
    obtain ⟨i,j,live,field,rfl⟩ := hit
    obtain ⟨aligned,lo,hi,_⟩ :=
      FillHeap.address region (Nat.lt_of_lt_of_le live rep.live.2.1) field
    exact ⟨aligned,lo,by unfold addr; omega,hi,Nat.le_trans hi region.2.2⟩

theorem empty (ok : Verified f) (region : Allocated b) (ptr : r 6 = .raw b)
    (rep : Represents b m []) (d : Bool) (k : Int) (s : Inventory) :
    execute f d m r k s = some ⟨k,s,[],[]⟩ := by
  rw [CodeFillRun.readback ok region ptr rep]
  rfl

theorem full (ok : Verified f) (region : Allocated b) (ptr : r 6 = .raw b)
    (rep : Represents b m ws) (capacity : ws.length = 64) (funds : Funded d s ws) (k : Int) :
    ∃ z, execute f d m r k s = some z ∧ Safe b ws z ∧ z.addresses.length = 256 ∧
      addr b 63 3 ∈ z.addresses ∧ addr b 63 3 + 8 = b+bytes := by
  have run := (accepted ok region ptr rep k).mpr ⟨funds,rfl⟩
  have safe := bounds ok region ptr rep run
  exact ⟨_,run,safe,by rw [safe.count,capacity],(safe.live 63 3 (by decide)).mpr (by omega),
    by unfold addr bytes; omega⟩

/-- All stale heap words and every incoming register except r6 may vary.
    Equality also holds when both executions reject the same unfunded row. -/
theorem independent (left : Verified f) (right : Verified g) (region : Allocated b)
    (ptr : r 6 = .raw b) (ptr' : r' 6 = .raw b)
    (rep : Represents b m ws) (rep' : Represents b m' ws)
    (d : Bool) (k : Int) (s : Inventory) :
    execute f d m r k s = execute g d m' r' k s := by
  rw [CodeFillRun.readback left region ptr rep,CodeFillRun.readback right region ptr' rep']

def relative (b : Nat) (z : Result) : Result :=
  {z with addresses := z.addresses.map (fun x => x-b)}

theorem offsets (safe : Safe b ws z) :
    (relative b z).addresses = List.range' 16 (4*ws.length) 8 := by
  simp only [relative,safe.payload]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_map,List.getElem_range',List.getElem_range']
    omega

/-- Moving the list to a different valid allocation shifts only the
    absolute addresses. The payload offsets and all other results agree. -/
theorem relocated {a : Nat} (left : Verified f) (right : Verified g)
    (region : Allocated b) (other : Allocated a)
    (ptr : r 6 = .raw b) (ptr' : r' 6 = .raw a)
    (rep : Represents b m ws) (rep' : Represents a m' ws)
    (d : Bool) (k : Int) (s : Inventory) :
    (execute f d m r k s).map (relative b) = (execute g d m' r' k s).map (relative a) := by
  cases run : execute f d m r k s with
  | none =>
    have fail := (CodeFillResult.denied left region ptr rep k).mp run
    rw [(CodeFillResult.denied right other ptr' rep' k).mpr fail]
    rfl
  | some z =>
    obtain ⟨funds,rfl⟩ := (accepted left region ptr rep k).mp run
    have next := (accepted right other ptr' rep' k).mpr ⟨funds,rfl⟩
    have same := (offsets (bounds left region ptr rep run)).trans
      (offsets (bounds right other ptr' rep' next)).symm
    rw [next,Option.map_some,Option.map_some]
    exact congrArg (fun xs => some (Result.mk (FillBuffer.cursor k ws)
      (fun j => SwapFees.replay d j ws (s j)) ws xs)) same

end SoraSwap.CodeFillBounds
