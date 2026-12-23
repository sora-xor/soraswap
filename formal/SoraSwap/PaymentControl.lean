/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StateReading
import SoraSwap.SourceBatch
import SoraSwap.ImageCatalog

/-!
Build the external amount inputs by replaying posted batches. The same
ticket names the opening scheduler state and the per-payment scan picks.
Reject ambiguous tickets even if they would have returned identical data.
-/
namespace SoraSwap.PaymentControl
open AssetIntent (Ticket)
open AssetValues (Value)
open PostedHistory (Batch scan)
open TwammTick.Projection (Pick)

variable {n : Nat}

structure Data (n : Nat) where
  height : Option Nat := none
  trigger : Option String := none
  positions : List Nat := []
  picks : List Pick := []
  tick : Option (SourceBatch.Tick n) := none

def Data.get (v : Data n) (label : String) (i : Nat) : Option Value :=
  match label with
  | "context::block_height()" => v.height.map fun k => .integer k
  | "trigger.escrow_id" => v.trigger.map .name
  | "scan.position_id" => v.positions[i]?.map fun id => .integer id
  | "scan.twamm_slot" => v.picks[i]?.map fun k => .integer k.slot
  | _ => none

structure Row (n : Nat) where
  ticket : Ticket
  size : Nat
  data : Data n

structure Program (n : Nat) where
  State : Type
  start : State
  lookup : Batch n → Option (AssetPermit.Approval n)
  step : State → Batch n → Option State
  build : State → Ticket → Batch n → Option (Data n)

def walk (p : Program n) : p.State → List (Batch n) → Option (List (Row n))
  | _, [] => some []
  | u, b :: bs => do
    let a ← p.lookup b
    let v ← p.step u b
    let fields ← p.build u a.ticket b
    let rest ← walk p v bs
    return ⟨a.ticket,b.ops.length,fields⟩ :: rest

def make (p : Program n) (bs : List (Batch n)) := do
  let rows ← walk p p.start bs
  if (rows.map Row.ticket).Nodup then some rows else none

def find (rows : List (Row n)) (t : Ticket) := rows.find? fun r => decide (r.ticket = t)

def read (rows : List (Row n)) : StateReading.Controls := fun t label i => do
  let row ← find rows t
  if i < row.size then row.data.get label i else none

def ticks (rows : List (Row n)) (t : Ticket) := (find rows t).bind fun r => r.data.tick

variable {p : Program n} {bs l r : List (Batch n)} {b : Batch n} {u : p.State}
  {rows : List (Row n)} {row : Row n} {t : Ticket} {i : Nat} {label : String} {x : Value}

def Produced (p : Program n) (start : p.State) (l : List (Batch n)) (b : Batch n) (row : Row n) :=
  ∃ s v a, scan p.step start l = some s ∧ p.lookup b = some a ∧ p.step s b = some v ∧
    row.ticket = a.ticket ∧ row.size = b.ops.length ∧ p.build s a.ticket b = some row.data

theorem cut (ok : walk p u (l ++ b :: r) = some rows) :
    ∃ row ∈ rows, Produced p u l b row := by
  induction l generalizing u rows with
  | nil =>
    simp only [List.nil_append,walk,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨a,ha,v,hv,f,hf,rest,_,eq⟩ := ok
    cases eq
    exact ⟨_,List.mem_cons_self,_,_,_,rfl,ha,hv,rfl,rfl,hf⟩
  | cons h l ih =>
    simp only [List.cons_append,walk,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨a,ha,v,hv,f,hf,rest,tail,eq⟩ := ok
    cases eq
    obtain ⟨z,mem,s,w,d,pre,hit⟩ := ih tail
    exact ⟨z,List.mem_cons_of_mem _ mem,s,w,d,by rw [scan,hv]; exact pre,hit⟩

theorem origin (ok : walk p u bs = some rows) (mem : row ∈ rows) :
    ∃ l b r, bs = l ++ b :: r ∧ Produced p u l b row := by
  induction bs generalizing u rows with
  | nil => cases ok; contradiction
  | cons h bs ih =>
    simp only [walk,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨a,ha,v,hv,f,hf,rest,tail,eq⟩ := ok
    cases eq
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨[],h,bs,rfl,_,_,_,rfl,ha,hv,rfl,rfl,hf⟩
    obtain ⟨l,b,r,split,s,w,d,pre,hit⟩ := ih tail later
    exact ⟨h :: l,b,r,by rw [List.cons_append,← split],s,w,d,by rw [scan,hv]; exact pre,hit⟩

theorem make_iff : make p bs = some rows ↔
    walk p p.start bs = some rows ∧ (rows.map Row.ticket).Nodup := by
  simp [make,Option.bind_eq_some_iff]

theorem find_iff (nd : (rows.map Row.ticket).Nodup) :
    find rows t = some row ↔ row ∈ rows ∧ row.ticket = t := by
  constructor
  · intro hit
    unfold find at hit
    have yes := List.find?_some hit
    exact ⟨List.mem_of_find?_eq_some hit,of_decide_eq_true yes⟩
  rintro ⟨mem,rfl⟩
  unfold find
  cases hit : rows.find? (fun x => decide (x.ticket = row.ticket)) with
  | none => simpa using List.find?_eq_none.mp hit row mem
  | some y =>
    have yes := List.find?_some hit
    exact congrArg some (ImageCatalog.unique nd (List.mem_of_find?_eq_some hit) mem
      (of_decide_eq_true yes))

structure Certified (p : Program n) (bs : List (Batch n)) (rows : List (Row n)) : Prop where
  unique : (rows.map Row.ticket).Nodup
  each : ∀ l b r, bs = l ++ b :: r → ∃ row, find rows row.ticket = some row ∧
    Produced p p.start l b row
  source : ∀ t row, find rows t = some row → row.ticket = t ∧
    ∃ l b r, bs = l ++ b :: r ∧ Produced p p.start l b row

theorem certified (ok : make p bs = some rows) : Certified p bs rows := by
  obtain ⟨ran,nd⟩ := make_iff.mp ok
  refine ⟨nd,?_,?_⟩
  · rintro l b r rfl
    obtain ⟨z,mem,pr⟩ := cut ran
    exact ⟨z,(find_iff nd).mpr ⟨mem,rfl⟩,pr⟩
  intro ticket z hit
  obtain ⟨mem,eq⟩ := (find_iff nd).mp hit
  exact ⟨eq,origin ran mem⟩

theorem read_iff : read rows t label i = some x ↔
    ∃ z, find rows t = some z ∧ i < z.size ∧ z.data.get label i = some x := by
  simp [read,Option.bind_eq_some_iff]

theorem payment (cert : Certified p bs rows) (ok : read rows t label i = some x) :
    ∃ l b r op z, bs = l ++ b :: r ∧ b.ops[i]? = some op ∧
      Produced p p.start l b z ∧ z.ticket = t ∧ z.data.get label i = some x ∧
      ticks rows t = z.data.tick := by
  obtain ⟨z,hit,lt,eq⟩ := read_iff.mp ok
  obtain ⟨same,l,b,r,split,pr⟩ := cert.source _ _ hit
  obtain ⟨_,_,_,_,_,_,_,size,_⟩ := id pr
  rw [size] at lt
  exact ⟨l,b,r,_,z,split,List.getElem?_eq_getElem lt,pr,same,eq,by rw [ticks,hit]; rfl⟩

end SoraSwap.PaymentControl
