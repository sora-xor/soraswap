/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FillShape
import SoraSwap.FillPosting

/-!
A private numeric list can retain guarded field values at each concrete
slot. Only a proved-live row may be read. The word representation of
inactive slots is immaterial, even when the count later increases.
-/
namespace SoraSwap.GuardedRows

open SwapExecution (Write)
open FillHeap (Word Heap Represents addr fields)
open FillBuffer (Fits)

structure Table where
  count : Nat
  data : Nat → Nat → Word

def field (w : Write) : Nat → Word
  | 0 => .integer w.key
  | 1 => .quantity w.base
  | 2 => .quantity w.quoteReserve
  | _ => .quantity w.fee

def Tracks (t : Table) (ws : List Write) : Prop :=
  t.count = ws.length ∧ t.count ≤ 64 ∧
  ∀ i w, ws[i]? = some w → ∀ j, j < 4 → t.data i j = field w j

def read (t : Table) (i j pending : Nat) : Option Word :=
  if pending = 0 ∧ i < t.count ∧ j < 4 then some (t.data i j) else none

def capture (base n : Nat) (h : Heap) (defaultWord : Nat → Word) : Table :=
  ⟨n,fun i j => if i < n then h (addr base i j) else defaultWord j⟩

variable {t u : Table} {ws xs : List Write} {b i j k : Nat} {h : Heap}

theorem fields_at {w : Write} (ok : fields b h i = some w) (small : j < 4) :
    h (addr b i j) = field w j := by
  cases a : h (addr b i 0) <;> simp only [fields,a] at ok <;> try contradiction
  cases x : h (addr b i 1) <;> simp only [x] at ok <;> try contradiction
  cases y : h (addr b i 2) <;> simp only [y] at ok <;> try contradiction
  cases f : h (addr b i 3) <;> simp only [f] at ok <;> try contradiction
  cases ok
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> assumption

theorem captured (rep : Represents b h ws) (defaultWord : Nat → Word) :
    Tracks (capture b ws.length h defaultWord) ws := by
  have size : ws.length ≤ 64 := rep.live.2.1
  refine ⟨rfl,size,?_⟩
  intro i w atRow j small
  have live : i < ws.length := List.getElem?_eq_some_iff.mp atRow |>.choose
  have below : i < 64 := by omega
  have ok := (rep.live.2.2 i).trans atRow
  simp only [FillBuffer.read,FillHeap.view,live,below,and_self,ite_true] at ok
  simpa [capture,live] using fields_at ok small

/-- One shared guard chooses both the count and every payload component. -/
def join (g : Bool) (yes no : Table) : Table :=
  ⟨if g then yes.count else no.count,fun i j => if g then yes.data i j else no.data i j⟩

theorem joined (g : Bool) (left : Tracks t ws) (right : Tracks u xs) :
    Tracks (join g t u) (if g then ws else xs) := by
  cases g
  · exact right
  · exact left

/-- One conditional store per slot. The index is the count before
    publication. A partially written row is inaccessible to all aliases. -/
def write (s : Table) (atField : Nat) (v : Word) : Table :=
  {s with data := fun i j => if i = s.count ∧ j = atField then v else s.data i j}

def stage (s : Table) (w : Write) :=
  write (write (write (write s 0 (.integer w.key)) 1 (.quantity w.base))
    2 (.quantity w.quoteReserve)) 3 (.quantity w.fee)

theorem partial_unreadable (s : Table) (pending : Nat) (unfinished : pending ≠ 0) (i j : Nat) :
    read s i j pending = none := by simp [read,unfinished]

theorem stage_fields (s : Table) (w : Write) (i j : Nat) (small : j < 4) :
    (stage s w).data i j = if i = s.count then field w j else s.data i j := by
  by_cases eq : i = s.count
  · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [stage,write,eq,field]
  · simp [stage,write,eq]

def publish (s : Table) (w : Write) := {stage s w with count := s.count+1}

theorem appended (ok : Tracks t ws) (room : t.count < 64) (w : Write) :
    Tracks (publish t w) (ws ++ [w]) := by
  obtain ⟨len,_,earlier⟩ := ok
  refine ⟨by simp [publish,len],by simp [publish]; omega,?_⟩
  intro a row member j small
  rw [publish,stage_fields _ _ _ _ small]
  by_cases live : a < ws.length
  · rw [List.getElem?_append_left live] at member
    rw [ite_eq_right (by omega)]
    exact earlier a row member j small
  · rw [List.getElem?_append_right (by omega)] at member
    have bound : a < (ws ++ [w]).length := List.getElem?_eq_some_iff.mp
      (by rwa [List.getElem?_append_right (by omega)]) |>.choose
    simp only [List.length_append,List.length_singleton] at bound
    have last : a = ws.length := by omega
    simp [last] at member
    rw [ite_eq_left (by omega),member]

theorem observed (ok : Tracks t ws) (i j : Nat) :
    read t i j 0 = if j < 4 then (ws[i]?).map (fun w => field w j) else none := by
  obtain ⟨len,_,each⟩ := ok
  by_cases live : i < ws.length
  · by_cases small : j < 4
    · have h := each i (ws[i]) (List.getElem?_eq_getElem live) j small
      simp [read,len,live,small,h]
    · simp [read,small]
  · simp [read,len,live]

/-- A machine address resolves to one concrete slot and one field.
    Relative offsets are measured from the two-word header. -/
def load (t : Table) (offset pending : Nat) : Option Word :=
  if offset % 8 = 0 ∧ 16 ≤ offset ∧ offset < FillHeap.bytes then
    let ix := offset / 8 - 2
    read t (ix/4) (ix%4) pending
  else none

/-- Exact domain of a successful payload load, including attempted reads
    from a header, a partial publication, or an inactive row. -/
theorem load_iff (ok : Tracks t ws) (off pending : Nat) (v : Word) :
    load t off pending = some v ↔ pending = 0 ∧
      ∃ i j w, off = addr 0 i j ∧ j < 4 ∧ ws[i]? = some w ∧ v = field w j := by
  have len := ok.1
  have cap := ok.2.1
  constructor
  · unfold load
    split
    · intro found
      let i := (off/8-2)/4
      let j := (off/8-2)%4
      change read t i j pending = some v at found
      unfold read at found
      split at found
      · next live =>
          have ix : i < ws.length := by omega
          have atRow := List.getElem?_eq_getElem ix
          exact ⟨live.1,i,j,ws[i],by unfold addr i j; omega,live.2.2,atRow,
            (Option.some.inj found).symm.trans (ok.2.2 i ws[i] atRow j live.2.2)⟩
      · contradiction
    · simp
  · rintro ⟨rfl,i,j,w,rfl,small,ix,rfl⟩
    have live := (List.getElem?_eq_some_iff.mp ix).choose
    unfold load
    rw [ite_eq_left (by unfold addr FillHeap.bytes; omega)]
    have row : (addr 0 i j / 8 - 2) / 4 = i := by unfold addr; omega
    have col : (addr 0 i j / 8 - 2) % 4 = j := by unfold addr; omega
    simp only [row,col,observed ok,small,ite_true,ix,Option.map_some]

theorem live_read (ok : Tracks t ws) (rep : Represents b h ws)
    (allocated : FillHeap.Allocated b) (live : i < t.count) (small : j < 4) :
    let a := addr b i j
    load t (a-b) 0 = some (h a) ∧ a + 8 ≤ b + FillHeap.bytes ∧ a < 2^64 := by
  dsimp only
  have size := ok.2.1
  obtain ⟨_,_,bounded,finite,_⟩ := FillHeap.address allocated (show i < 64 by omega) small
  refine ⟨?_,bounded,finite⟩
  have pos : i < ws.length := by rw [← ok.1]; exact live
  have eq := List.getElem?_eq_getElem pos
  have original := (captured rep (fun _ => .unused)).2.2 i ws[i] eq j small
  have same := ok.2.2 i ws[i] eq j small
  simp only [capture,pos,ite_true] at original
  have exactSlot : (addr b i j - b) / 8 - 2 = i * 4 + j := by unfold addr; omega
  unfold load
  rw [ite_eq_left (by unfold addr FillHeap.bytes; omega),exactSlot]
  dsimp only
  rw [
      show (i*4+j)/4 = i by omega,show (i*4+j)%4 = j by omega]
  simp [read,live,small,original,same]

theorem past_end (env : Nat → Bool) (n : FillShape.Count)
    (eq : t.count = FillShape.eval env n) (limit : FillShape.upper n ≤ i) :
    ¬ i < t.count ∧ ∀ j, read t i j 0 = none := by
  have high := FillShape.bound env n
  have stop : ¬ i < t.count := by omega
  exact ⟨stop,fun _ => by simp [read,stop]⟩

/-- The source buffer and the two machine representations agree after
    any history of guarded merges and checked appends at a common base. -/
inductive History (base : Nat) : Table → Heap → List Write → Prop
  | first {m rows} (seed : Nat → Word) (valid : Represents base m rows) :
      History base (capture base rows.length m seed) m rows
  | choose {a c l r xs ys} (g : Bool) (yes : History base a l xs) (no : History base c r ys) :
      History base (join g a c) (FillBranches.merge base g a.count c.count l r)
        (if g then xs else ys)
  | push {a m rows ops w} (past : History base a m rows)
      (ok : FillShape.check base a.count ops = some w) :
      History base (publish a w) (FillShape.applyStores m ops) (rows ++ [w])

theorem invariant (hist : History b t h ws) : Tracks t ws ∧ Represents b h ws := by
  induction hist with
  | first seed valid => exact ⟨captured valid seed,valid⟩
  | choose g _ _ left right =>
    refine ⟨joined g left.1 right.1,?_⟩
    rw [left.1.1,right.1.1]
    exact FillBranches.joined left.2 right.2 g
  | @push a m rows ops w _ ok ih =>
    obtain ⟨room,rfl⟩ := FillShape.accepted.mp ok
    have len := ih.1.1
    refine ⟨appended ih.1 room w,?_⟩
    obtain ⟨n,eq,valid,_⟩ := FillHeap.appended ih.2 (by omega) w
    simp only [FillHeap.push,ih.2.count,ite_eq_left (show rows.length < 64 by omega),
      Option.some.injEq] at eq
    subst n
    rw [len]
    exact valid

theorem reader (hist : History b t h ws) (region : FillHeap.Allocated b)
    {r : FillReader.Reg} (ptr : r 6 = .raw b) :
    FillReader.collect h r = some ws ∧
    ∀ i j, i < t.count → j < 4 → load t (addr b i j - b) 0 = some (h (addr b i j)) := by
  obtain ⟨ok,rep⟩ := invariant hist
  exact ⟨FillReader.records region ptr rep,fun _ _ live small =>
    (live_read ok rep region live small).1⟩

/-- Interpret the four guarded payload reads directly, without consulting
    the heap or using the original Write as an input to the consumer. -/
def decode (s : Table) (i : Nat) : Option Write := do
  let .integer key ← load s (addr 0 i 0) 0 | none
  let .quantity x ← load s (addr 0 i 1) 0 | none
  let .quantity y ← load s (addr 0 i 2) 0 | none
  let .quantity fee ← load s (addr 0 i 3) 0 | none
  pure ⟨key,x,y,fee⟩

def buffer (s : Table) : FillBuffer.Buffer := ⟨s.count,decode s⟩

theorem decoded (ok : Tracks t ws) : Fits (buffer t) ws := by
  refine ⟨ok.1,ok.2.1,fun i => ?_⟩
  by_cases live : i < t.count
  · have ix : i < ws.length := ok.1 ▸ live
    have eq := List.getElem?_eq_getElem ix
    have one (j : Nat) (small : j < 4) :
        load t (addr 0 i j) 0 = some (field ws[i] j) :=
      (load_iff ok _ _ _).mpr ⟨rfl,i,j,ws[i],rfl,small,eq,rfl⟩
    have small := Nat.lt_of_lt_of_le live ok.2.1
    simp [FillBuffer.read,buffer,live,small,decode,one 0 (by decide),one 1 (by decide),
      one 2 (by decide),one 3 (by decide),field,eq]
  · have miss : ws[i]? = none := List.getElem?_eq_none (by rw [← ok.1]; omega)
    simp [FillBuffer.read,buffer,live,miss]

def post (s : Table) (p : SwapExecution.Pool) (inv : SwapFees.Inventory) (key : Int) := do
  let rows ← FillBuffer.load (buffer s) 0 s.count
  FillPosting.consumeAt p.cfg.baseInput key p.active (inv key) rows

/-- For each bin, the two consumers apply the same ordered writes and
    credit the same fee side. The cursor also agrees for an empty list.
    This permits repeated keys and different inactive fields. -/
theorem posting (hist : History b t h ws) (region : FillHeap.Allocated b)
    {r : FillReader.Reg} (ptr : r 6 = .raw b)
    (p : SwapExecution.Pool) (inv : SwapFees.Inventory) (key : Int) :
    post t p inv key = FillPosting.project h r p inv key ∧
      post t p inv key = some (FillBuffer.cursor p.active ws,
        SwapFees.replay p.cfg.baseInput key ws (inv key)) := by
  have rows : FillBuffer.load (buffer t) 0 t.count = some ws :=
    FillBuffer.exact_reads (decoded (invariant hist).1)
  unfold post FillPosting.project
  rw [rows,FillPosting.saves.1,(reader hist region ptr).1]
  exact ⟨rfl,FillPosting.ordered _ _ _ _ _⟩

end SoraSwap.GuardedRows
