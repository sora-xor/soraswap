/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.MapRead
import SoraSwap.AmountMaps

/-! Resolve quantities in the frame where they were read, even when an
    imported writer later consumes them. Each observation is tied to a
    ticket and a zero-based operation position. -/
namespace SoraSwap.AmountRead
open AssetBinding (Binding)
open AssetFrame (Frame)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open AssetValues (Value)
open AmountMaps (Operation Rule)

variable {n : Nat} {ρ : Resolution n} {t : Ticket} {i q : Nat}
  {key input : Value} {b : Binding} {f : Frame} {r : Rule}

def select (b : Binding) : Option (Frame × Rule) := do
  let f ← AssetFrame.locate b "amount"
  let r ← AmountMaps.all.find? fun r =>
    decide (r.root = b.root ∧ r.writer = f.name ∧ r.expression = f.expr)
  return (f,r)

/-- The scan supplies a slot. Resolve the actual order ID using the
    contract's slot index for this iteration. -/
def indexed (ρ : Resolution n) (t : Ticket) (i : Nat) (slot : Int) : Option Value :=
  if 1 ≤ slot ∧ slot ≤ 64 then
    match ρ.storage.amountAt t t.address "TwammOrderBySlot" (.integer slot) i with
    | some (some (.name id)) => some (.name id)
    | _ => none
  else none

def mapKey (ρ : Resolution n) (t : Ticket) (i : Nat) (input : Value) : Operation → Option Value
  | .slice _ => match input with
    | .integer slot => indexed ρ t i slot
    | _ => none
  | _ => some input

def cell (ρ : Resolution n) (t : Ticket) (i : Nat) (key : Value) (state : String)
    (zero : Bool) : Option Nat :=
  match ρ.storage.amountAt t t.address state key i with
  | some (some (.quantity amount)) => some amount
  | some none => if zero then some 0 else none
  | _ => none

def subtract (x y : Nat) (strict : Bool) : Option Nat :=
  if y ≤ x ∧ (strict = true → y < x) then some (x - y) else none

def read (ρ : Resolution n) (t : Ticket) (i : Nat) (key : Value) (r : Rule) : Option Nat :=
  let get := cell ρ t i key
  match r.operation with
  | .required => get r.state false
  | .zero => get r.state true
  | .difference other strict => do subtract (← get r.state true) (← get other true) strict
  | .slice other => do return min (← get r.state true) (← get other true)

/-- This table uses signed and observed inputs only. The TWAMM index
    itself must be read at the operation position, via indexed. -/
def inputKey (ρ : Resolution n) (t : Ticket) (i : Nat) : AssetMaps.Key → Option Value
  | .indirect .. => none
  | k => MapRead.lookupKey ρ t t.address i k

theorem input_source {k : AssetMaps.Key} (ok : inputKey ρ t i k = some input) :
    MapRead.KeySource ρ t t.address i input k := by
  cases k with
  | indirect => contradiction
  | _ => exact MapRead.key_source ok

def evaluate (ρ : Resolution n) (t : Ticket) (f : Frame) (r : Rule) (i : Nat) : Option Nat :=
  if r.root = t.signature.root ∧ f.owner = t.contract ∧
      AssetFrame.context ρ t f = some ⟨t.address,none⟩ then do
    let input ← inputKey ρ t i r.key
    let key ← mapKey ρ t i input r.operation
    if key.kind = r.keyKind then read ρ t i key r else none
  else none

def value (ρ : Resolution n) (t : Ticket) (b : Binding) (i : Nat) : Option (Option Nat) :=
  (select b).map fun pair => evaluate ρ t pair.1 pair.2 i


theorem selected (ok : select b = some (f,r)) :
    AssetFrame.locate b "amount" = some f ∧ r ∈ AmountMaps.all ∧
      r.root = b.root ∧ r.writer = f.name ∧ r.expression = f.expr := by
  obtain ⟨_,loc,found⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,hit,eq⟩ := Option.bind_eq_some_iff.mp found
  cases eq
  have tested := List.find?_some hit
  exact ⟨loc,List.mem_of_find?_eq_some hit,of_decide_eq_true tested⟩

def Indexed (ρ : Resolution n) (t : Ticket) (i : Nat) (slot : Int) (key : Value) : Prop :=
  1 ≤ slot ∧ slot ≤ 64 ∧ ∃ id, key = .name id ∧
    ρ.storage.amountAt t t.address "TwammOrderBySlot" (.integer slot) i = some (some (.name id))

theorem indexed_iff {slot : Int} :
    indexed ρ t i slot = some key ↔ Indexed ρ t i slot key := by
  unfold indexed Indexed
  split
  · rename_i bounds
    rcases bounds with ⟨lo,hi⟩
    cases h : ρ.storage.amountAt t t.address "TwammOrderBySlot" (.integer slot) i with
    | none => simp
    | some x =>
      cases x with
      | none => simp
      | some v => cases v <;> simp [lo,hi,eq_comm (a := key)]
  · rename_i bad
    simp
    grind

def KeyAt (ρ : Resolution n) (t : Ticket) (i : Nat) (input key : Value) : Operation → Prop
  | .slice _ => ∃ slot, input = .integer slot ∧ Indexed ρ t i slot key
  | _ => key = input

theorem mapKey_iff {op : Operation} :
    mapKey ρ t i input op = some key ↔ KeyAt ρ t i input key op := by
  cases op <;> cases input <;> simp [mapKey,KeyAt,indexed_iff,eq_comm (a := key)]

def Cell (ρ : Resolution n) (t : Ticket) (i : Nat) (key : Value) (state : String)
    (zero : Bool) (q : Nat) : Prop :=
  ρ.storage.amountAt t t.address state key i = some (some (.quantity q)) ∨
  (ρ.storage.amountAt t t.address state key i = some none ∧ zero = true ∧ q = 0)

theorem cell_iff {state : String} {zero : Bool} :
    cell ρ t i key state zero = some q ↔ Cell ρ t i key state zero q := by
  unfold cell Cell
  cases ρ.storage.amountAt t t.address state key i with
  | none => simp
  | some entry =>
    cases entry with
    | none => cases zero <;> simp [eq_comm (a := q)]
    | some v => cases v <;> simp

/-- Record exact subtraction in the additive direction to exclude saturation. -/
theorem subtract_iff {x y : Nat} {strict : Bool} :
    subtract x y strict = some q ↔ x = y + q ∧ (strict = true → 0 < q) := by
  unfold subtract
  cases strict <;> split <;> simp_all <;> omega

def Read (ρ : Resolution n) (t : Ticket) (i : Nat) (key : Value) (r : Rule) (q : Nat) : Prop :=
  let seen := Cell ρ t i key
  match r.operation with
  | .required => seen r.state false q
  | .zero => seen r.state true q
  | .difference other strict =>
    ∃ x y, seen r.state true x ∧ seen other true y ∧ x = y + q ∧ (strict = true → 0 < q)
  | .slice other =>
    ∃ x y, seen r.state true x ∧ seen other true y ∧ min x y = q

theorem read_iff : read ρ t i key r = some q ↔ Read ρ t i key r q := by
  unfold read Read
  cases r.operation <;>
    simp [cell_iff,Option.bind_eq_some_iff,subtract_iff]

def Evidence (ρ : Resolution n) (t : Ticket) (f : Frame) (r : Rule) (i q : Nat) : Prop :=
  r.root = t.signature.root ∧ f.owner = t.contract ∧
  AssetFrame.Route ρ.storage ⟨t.address,none⟩ t.contract f.before ⟨t.address,none⟩ ∧
  ∃ input key, MapRead.KeySource ρ t t.address i input r.key ∧
    KeyAt ρ t i input key r.operation ∧ key.kind = r.keyKind ∧ Read ρ t i key r q

theorem evaluate_evidence (ok : evaluate ρ t f r i = some q) : Evidence ρ t f r i q := by
  rw [evaluate] at ok
  split at ok
  · rename_i test
    obtain ⟨input,src,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨key,idx,loaded⟩ := Option.bind_eq_some_iff.mp rest
    split at loaded
    · exact ⟨test.1,test.2.1,AssetFrame.follow_iff.mp test.2.2,input,key,
        input_source src,mapKey_iff.mp idx,‹_›,read_iff.mp loaded⟩
    · contradiction
  · contradiction

theorem value_evidence (ok : value ρ t b i = some (some q)) :
    ∃ f r, AssetFrame.locate b "amount" = some f ∧ r ∈ AmountMaps.all ∧
      r.root = b.root ∧ r.writer = f.name ∧ r.expression = f.expr ∧
      Evidence ρ t f r i q := by
  obtain ⟨⟨f,r⟩,sel,yes⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨whereRead,mem,root,writer,expr⟩ := selected sel
  exact ⟨f,r,whereRead,mem,root,writer,expr,evaluate_evidence yes⟩


/-- Once a call crosses an import the caller is present. Reaching a
    context without a caller therefore needs no import observations. -/
theorem local_route {a b : AssetInstruction.Instances n} {ctx dst : AssetFrame.Context}
    {cs : List AssetBinding.Call} {owner : String}
    (path : AssetFrame.Route a ctx owner cs dst) (top : dst.caller = none) :
    ctx.caller = none ∧ AssetFrame.Route b ctx owner cs dst := by
  induction path with
  | here => exact ⟨top,.here⟩
  | helper hit _ ih => exact ⟨(ih top).1,.helper hit (ih top).2⟩
  | cross _ _ _ _ ih =>
    have impossible := (ih top).1
    contradiction

theorem context_iff {τ : Resolution n} :
    AssetFrame.context ρ t f = some ⟨t.address,none⟩ ↔
      AssetFrame.context τ t f = some ⟨t.address,none⟩ := by
  simp only [AssetFrame.context,AssetFrame.follow_iff]
  constructor <;> intro ok <;> exact (local_route ok rfl).2

theorem evaluate_congr {τ : Resolution n}
    (cells : ∀ state key, ρ.storage.amountAt t t.address state key i =
      τ.storage.amountAt t t.address state key i)
    (observations : ∀ label, ρ.storage.observed t t.address label i =
      τ.storage.observed t t.address label i) :
    evaluate ρ t f r i = evaluate τ t f r i := by
  have sameInput : inputKey ρ t i r.key = inputKey τ t i r.key := by
    cases r.key <;> simp [inputKey,MapRead.lookupKey,observations]
  have sameIndex : mapKey ρ t i = mapKey τ t i := by
    funext value op
    cases op <;> cases value <;> simp [mapKey,indexed,cells]
  have sameCell : cell ρ t i = cell τ t i := by
    funext key state zero
    simp [cell,cells]
  simp only [evaluate,context_iff (ρ := ρ) (τ := τ),sameInput,sameIndex,read,sameCell]

end SoraSwap.AmountRead
