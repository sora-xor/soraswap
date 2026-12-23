/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FillBuffer

/-!
Byte offsets of the bounded DLMM fill list. Each word holds the semantic
value of a decoded envelope, or a raw header. This assumes an allocated
region and valid, stable typed envelopes. Addresses count bytes.
-/
namespace SoraSwap.FillHeap

open SwapExecution (Pool Write posted execute writes keys record)
open SwapArithmetic.Projection (offer plan inputTick)
open FillBuffer (Buffer Fits)

inductive Word where
  | raw (u : Nat)
  | integer (k : Int)
  | quantity (v : Nat)
  | unused
  deriving DecidableEq

abbrev Heap := Nat → Word

def bytes : Nat := (2 + 64 * 4) * 8
def addr (base i j : Nat) := base + i * (4 * 8) + (j+2) * 8

def Allocated (base : Nat) : Prop :=
  0 < base ∧ base % 8 = 0 ∧ base + bytes ≤ 2^64

variable {base i j : Nat} {m : Heap} {ws : List Write}

/-- Every complete eight-byte access fits in the allocation. The
    intermediate products and displacements fit in signed 64 bits. -/
theorem address (ok : Allocated base) (slot : i < 64) (field : j < 4) :
    addr base i j % 8 = 0 ∧ base + 16 ≤ addr base i j ∧
    addr base i j + 8 ≤ base + bytes ∧ addr base i j < 2^64 ∧
    i * 32 < 2^63 ∧ (j+2)*8 < 2^63 := by
  simp only [addr, Allocated, bytes] at *
  omega

theorem distinct {k l : Nat} (a : j < 4) (b : l < 4) :
    addr base i j = addr base k l ↔ i = k ∧ j = l := by
  unfold addr
  omega

def store (h : Heap) (atByte : Nat) (word : Word) : Heap :=
  fun x => if x = atByte then word else h x

def init (b : Nat) (h : Heap) : Heap :=
  store (store h b (.raw 0)) (b+8) (.raw 64)

def row (b : Nat) (h : Heap) (k : Nat) (w : Write) : Heap :=
  let h := store h (addr b k 0) (.integer w.key)
  let h := store h (addr b k 1) (.quantity w.base)
  let h := store h (addr b k 2) (.quantity w.quoteReserve)
  store h (addr b k 3) (.quantity w.fee)

def commit (b : Nat) (h : Heap) (k : Nat) (w : Write) :=
  store (row b h k w) b (.raw (k+1))

/-- The lowerer uses the static bound. It publishes the new length last. -/
def push (b : Nat) (h : Heap) (w : Write) : Option Heap := do
  let .raw k := h b | none
  if k < 64 then some (commit b h k w) else none

def fields (b : Nat) (h : Heap) (k : Nat) : Option Write := do
  let .integer key := h (addr b k 0) | none
  let .quantity x := h (addr b k 1) | none
  let .quantity y := h (addr b k 2) | none
  let .quantity fee := h (addr b k 3) | none
  return ⟨key,x,y,fee⟩

def view (b : Nat) (h : Heap) (n : Nat) : Buffer := ⟨n, fields b h⟩

structure Represents (b : Nat) (h : Heap) (records : List Write) : Prop where
  count : h b = .raw records.length
  capacity : h (b+8) = .raw 64
  live : Fits (view b h records.length) records

theorem empty (base : Nat) (m : Heap) : Represents base (init base m) [] := by
  constructor
  · simp [init,store]
  · simp [init,store]
  · exact FillBuffer.empty_fits (fields base (init base m))

theorem deny (ok : Represents base m ws) (full : ws.length = 64) (w : Write) :
    push base m w = none := by simp [push,ok.count,full]

theorem same_row (base i : Nat) (m : Heap) (w : Write) :
    fields base (commit base m i w) i = some w := by
  cases w
  have neq (d : Nat) (hd : 0 < d) : base + i * 32 + d ≠ base := by omega
  simp [fields,commit,store,row,addr,neq 16 (by decide),neq 24 (by decide),neq 32 (by decide),neq 40 (by decide)]

theorem other_row (base : Nat) (m : Heap) (w : Write) (ne : i ≠ j) :
    fields base (commit base m i w) j = fields base m j := by
  have keep (k : Nat) (small : k < 4) :
      commit base m i w (addr base j k) = m (addr base j k) := by
    simp only [commit, row, store, addr]
    repeat' first | rfl | omega | split
  simp only [fields,keep 0 (by decide),keep 1 (by decide),keep 2 (by decide),keep 3 (by decide)]

/-- Locations below the handle and from the first unused row onwards
    retain their old contents, including neighboring allocations. -/
def Frame (b n : Nat) (before after : Heap) : Prop :=
  ∀ x, x < b ∨ b + 16 + 32*n ≤ x → after x = before x

theorem appended (ok : Represents base m ws) (room : ws.length < 64) (w : Write) :
    ∃ next, push base m w = some next ∧ Represents base next (ws ++ [w]) ∧
      Frame base (ws.length+1) m next := by
  let next := commit base m ws.length w
  refine ⟨next,by simp [push,ok.count,room,next],?_,?_⟩
  · constructor
    · simp [next,commit,store]
    · have eq : next (base + 8) = m (base + 8) := by
        simp only [next,commit,row,store,addr]
        repeat' first | rfl | omega | split
      exact eq.trans ok.capacity
    · refine ⟨rfl,by simp [view]; omega,?_⟩
      intro k
      have prev := ok.live.2.2 k
      by_cases prior : k < ws.length
      · rw [List.getElem?_append_left prior,← prev]
        simp [FillBuffer.read, view, next, other_row base m w (Nat.ne_of_gt prior),prior,
          show k < 64 by omega,show k < ws.length+1 by omega]
      · rw [List.getElem?_append_right (by omega)]
        by_cases last : k = ws.length
        · subst k
          simp [FillBuffer.read,view,room,next,same_row]
        · rw [List.getElem?_eq_none (by simp; omega)]
          simp [FillBuffer.read,view,show ¬k < ws.length+1 by omega]
  · intro x far
    simp only [next,commit,row,store,addr]
    repeat' first | rfl | omega | split

def publish (b : Nat) : Heap → List Write → Option Heap
  | h, [] => some h
  | h, w :: rest => do publish b (← push b h w) rest

theorem stores (ok : Represents base m ws) (extra : List Write)
    (room : ws.length + extra.length ≤ 64) :
    ∃ t, publish base m extra = some t ∧ Represents base t (ws ++ extra) ∧
      Frame base (ws.length+extra.length) m t := by
  induction extra generalizing m ws with
  | nil => exact ⟨m,rfl,by simpa,fun _ _ => rfl⟩
  | cons w extra ih =>
    simp only [List.length_cons] at room
    obtain ⟨mid,write,stored,frame⟩ := appended ok (by omega) w
    obtain ⟨t,done,fits,tail⟩ := ih stored (by simp; omega)
    refine ⟨t,by simp [publish,write,done],by simpa using fits,?_⟩
    intro x far
    simp only [List.length_cons] at far
    rw [tail x (by simp only [List.length_append,List.length_singleton]; omega)]
    exact frame x (by omega)

/-- Read only the live rows, checking the header and every field type. -/
def consume (b : Nat) (h : Heap) : Option (List Write) := do
  let .raw n := h b | none
  if n ≤ 64 ∧ h (b+8) = .raw 64 then
    FillBuffer.load (view b h n) 0 n
  else none

theorem readback (ok : Represents base m ws) : consume base m = some ws := by
  have bound : ws.length ≤ 64 := ok.live.2.1
  simpa [consume,ok.count,ok.capacity,bound,view] using FillBuffer.exact_reads ok.live

/-- Transfer the visit bound and the positive-fill filter from the source
    model to the actual sequence of four-field records being stored. -/
theorem materialized (p : Pool) (amount base : Nat) (m : Heap) :
    ∃ t, publish base (init base m) (posted p amount) = some t ∧
      Represents base t (posted p amount) ∧
      Frame base (posted p amount).length m t := by
  obtain ⟨_,_,count,bound,_⟩ := FillBuffer.planned p amount (fun _ => none)
  obtain ⟨t,done,fits,frame⟩ := stores (empty base m) (posted p amount) (by simp; omega)
  refine ⟨t,done,by simpa using fits,?_⟩
  intro x far
  rw [frame x (by simpa using far)]
  simp only [init,store]
  repeat' first | rfl | omega | split

/-- Traverse the visited bins once. On each trade store the actual four
    fields before continuing with the smaller input. Empty bins have no
    stores and still consume a visit. -/
def walk (p : Pool) (base : Nat) : List Int → Nat → Heap → Option (Nat × Nat × Heap)
  | [], left, h => some (left,0,h)
  | k :: ks, left, h => do
    let (used,paid) := offer p.cfg (p.read k) left
    if 0 < used ∧ 0 < paid then
      let mid ← push base h (record p k used paid)
      let (remaining,out,last) ← walk p base ks (left-used) mid
      return (remaining,paid+out,last)
    else walk p base ks left h

theorem factor (p : Pool) (base : Nat) (ks : List Int) (amount : Nat) (h : Heap) :
    walk p base ks amount h =
      (publish base h (writes p ks amount)).map fun last =>
        let totals := plan p.cfg (ks.map p.read) amount
        (totals.remaining,totals.output,last) := by
  induction ks generalizing amount h with
  | nil => rfl
  | cons k ks ih =>
    rw [walk,writes,List.map_cons,plan]
    cases offer p.cfg (p.read k) amount with
    | mk used paid =>
      by_cases trade : 0 < used ∧ 0 < paid
      · simp only [trade,and_self,ite_true,publish,ih]
        cases push base h (record p k used paid) with
        | none => rfl
        | some mid =>
          cases step : publish base mid (writes p ks (amount-used)) <;> simp [step]
      · simpa [trade] using ih amount h

/-- A rejected plan never yields a readable result to the consumer.
    Even unused words containing another trade cannot affect the result. -/
def replay (p : Pool) (amount minimum : Nat) (full : Bool) (base : Nat) (m : Heap) :
    Option (Nat × Nat × List Write) := do
  if Pricing.down amount 1 (inputTick p.cfg) ≠ amount then none else
    let (left,paid,t) ← walk p base (keys p amount) amount (init base m)
    let used := amount - left
    if used > 0 ∧ (full = true → used = amount) ∧ paid ≥ minimum then
      return (used,paid,← consume base t)
    else none

theorem refines (p : Pool) (amount minimum : Nat) (full : Bool) (base : Nat)
    (m : Heap) (stale : FillBuffer.Memory) :
    replay p amount minimum full base m =
      FillBuffer.unpack (FillBuffer.build p amount minimum full stale) := by
  obtain ⟨_,done,ok,_⟩ := materialized p amount base m
  rw [FillBuffer.unpacked]
  unfold replay
  simp only [factor,← show posted p amount = writes p (keys p amount) amount from rfl,done]
  by_cases aligned : Pricing.down amount 1 (inputTick p.cfg) = amount
  · simp [aligned,readback ok,execute,SwapArithmetic.Projection.run]
  · simp [aligned,execute,SwapArithmetic.Projection.run]

theorem stale_independent (p : Pool) (amount minimum : Nat) (full : Bool)
    (a b : Nat) (h h' : Heap) :
    replay p amount minimum full a h = replay p amount minimum full b h' := by
  rw [refines _ _ _ _ a h (fun _ => none),refines _ _ _ _ b h' (fun _ => none)]

theorem effects {p : Pool} {amount minimum used paid : Nat} {full : Bool}
    (valid : BinIndex.Valid p.ids p.active p.step)
    (ok : replay p amount minimum full base m = some (used,paid,ws)) :
    (ws.map Write.key).Nodup ∧
    BinIndex.Valid p.ids (FillBuffer.cursor p.active ws) p.step ∧
    (∀ k, SwapExecution.replay k ws (p.read k) = SwapExecution.postBin p amount k) ∧
    ∀ s, FillBuffer.applyFees p s ws = SwapFees.post p amount s := by
  rw [refines _ _ _ _ _ _ (fun _ => none)] at ok
  exact FillBuffer.writes_exact valid ok

end SoraSwap.FillHeap
