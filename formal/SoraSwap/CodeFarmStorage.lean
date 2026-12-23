/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmDecode
import SoraSwap.CodeFarmViews
import SoraSwap.FarmTicket

/-!
The initializer writes twelve globals at the supplied block height.
A fresh host supplies an empty position map. Freshness is an explicit
host condition, since the initializer itself only writes global cells.
For regular calls the frame rule tracks all six cells for every other
name, including the optional presence of zero carry debt.
-/
namespace SoraSwap.CodeFarmStorage
open CodeFarmMachine (Event Cell)
open CodeFarmViews (Value Stored)
open CodePolicy (Loaded)
open FarmCustody (Venue)
open FarmCalls (Request Snapshot Store Site)
open Staking.Farm (Position)

variable {n : Nat} {x : Loaded} {v : Venue n} {s t : Snapshot n}
  {r : Request n} {key : String} {ps : Store n}

/-- Literal index, schema index, typed value. -/
abbrev Assignment (n : Nat) := Nat × Nat × Value n

def globals (v : Venue n) (s : Snapshot n) : List (Assignment n) :=
  [(34,27,.asset v.principal),(26,27,.asset v.reward),(29,22,.account v.treasury),
   (35,2,.quantity v.rate),(15,2,.quantity s.totals.stake),(38,2,.quantity s.farm.budget),
   (31,2,.quantity s.totals.distributed),(36,4,.integer s.farm.slot),(37,4,.integer s.farm.slot),
   (3,4,.integer s.farm.index.value),(16,7,.decimal s.farm.index.remainder),
   (17,2,.quantity s.farm.index.basis)]

def entry (ps : Store n) (key : String) :=
  (FarmCalls.find key ps).map fun (who,site) => (who,site.position)

def row (stored : Bool) (who : Fin n) (p : Position) : List (Assignment n) :=
  [(20,22,.account who),(1,2,.quantity p.stake),(14,2,.quantity p.accrued),
   (5,4,.integer p.debt)] ++
    (if stored || p.carryDebt != 0 then [(6,7,.decimal p.carryDebt)] else []) ++
    [(32,2,.quantity p.claimed)]

def cells (s : Snapshot n) (stored : Stored) (key : String) :=
  match entry s.positions key with
  | none => []
  | some (who,p) => row (stored key) who p

def kind : Value n → AssetABI.Kind
  | .integer _ => .integer
  | .decimal _ => .decimal
  | .quantity _ => .quantity
  | .asset _ => .asset
  | .account _ => .account

def schema (key : Option Nat) (a : Assignment n) := (a.1,key,a.2.1,kind a.2.2)

theorem layout (v : Venue n) (s : Snapshot n) (who : Fin n) (p : Position) :
    (globals v s).map (schema none) ++ (row true who p).map (schema (some 0)) =
      CodeFarmABI.fields.map (fun f => (f.index,f.key,f.schema,f.ty)) ∧
    (globals v s).length = 12 ∧ (row true who p).length = 6 := by
  exact ⟨rfl,rfl,rfl⟩

theorem typed (ok : CodeFarmImage.Checked x) (v : Venue n) (s : Snapshot n)
    (who : Fin n) (p : Position) (stored : Bool) :
    ∀ item ∈ (globals v s).map (schema none) ++ (row stored who p).map (schema (some 0)),
      ∃ f ∈ CodeFarmABI.fields, (f.index,f.key,f.schema,f.ty) = item ∧ CodeFarmABI.typed x.file f := by
  intro item hit
  have data := ok.data
  simp only [CodeFarmABI.dataOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at data
  have covered : item ∈ (globals v s).map (schema none) ++ (row true who p).map (schema (some 0)) := by
    rcases List.mem_append.mp hit with fixed | named
    · exact List.mem_append_left _ fixed
    apply List.mem_append_right
    simp only [row] at named
    split at named
    · exact named
    · simp only [row,Bool.true_or,ite_true,List.map_append,List.mem_append] at named ⊢
      grind
  rw [(layout v s who p).1] at covered
  obtain ⟨f,mem,equal⟩ := List.mem_map.mp covered
  exact ⟨f,mem,equal,data.1.1.1 f mem⟩

theorem carry {who : Fin n} {p : Position} (found : entry s.positions key = some (who,p))
    (stored : Stored) :
    (cells s stored key).lookup 6 =
      if stored key || p.carryDebt != 0 then some (7,.decimal p.carryDebt) else none := by
  simp only [cells,found,row]
  split <;> rfl

def resolve (v : Venue n) (height : Nat) : Cell → Option (Value n)
  | .stakeAsset => some (.asset v.principal)
  | .reward => some (.asset v.reward)
  | .vault => some (.account v.treasury)
  | .rate => some (.quantity v.rate)
  | .height => some (.integer height)
  | .lit 8 => some (.quantity 0)
  | .lit 10 => some (.decimal 0)
  | .lit 19 => some (.integer 0)
  | _ => none

def assignment (v : Venue n) (height : Nat) : Event → Option (Assignment n)
  | .write (.lit field) (.encoded tag value) => do return (field,tag,← resolve v height value)
  | _ => none

def init : CodeFarmSelect.Input := {method := .root .initFarm}

def writes (file : CodeImage.File) (v : Venue n) (height : Nat) : Option (List (Assignment n)) := do
  let .initFarm ← CodeFarmDecode.decode file init | none
  (CodeFarmDecode.shape .initFarm).log.mapM (assignment v height)

/-- Reconstruct the snapshot from the values written. The venue also
carries the host's reward tick, which is absent from storage. -/
def unpack (v : Venue n) (ledger : Ledger.State n) : List (Assignment n) → Option (Snapshot n)
  | [(34,27,.asset principal),(26,27,.asset reward),(29,22,.account treasury),(35,2,.quantity rate),
     (15,2,.quantity stake),(38,2,.quantity budget),(31,2,.quantity distributed),
     (36,4,.integer slot),(37,4,.integer last),(3,4,.integer index),(16,7,.decimal rem),
     (17,2,.quantity basis)] => do
    guard (principal = v.principal ∧ reward = v.reward ∧ treasury = v.treasury ∧
      rate = v.rate ∧ slot = last)
    return ⟨ledger,⟨slot,budget,⟨index,rem,basis⟩⟩,[],
      ⟨stake,0,0,0,distributed,0⟩,fun _ => 0,[]⟩
  | _ => none

def deploy (file : CodeImage.File) (v : Venue n) (ledger : Ledger.State n)
    (height : Nat) (prior : Option (Snapshot n)) : Option (Snapshot n) :=
  match prior with
  | some _ => none
  | none => (writes file v height).bind (unpack v ledger)

theorem ordered (ok : CodeFarmImage.Checked x) (v : Venue n)
    (ledger : Ledger.State n) (height : Nat) :
    ∃ r, CodeFarmGuards.inspect x.file init = some r ∧
      r.final = .returned [.raw 0] ∧
      r.log.mapM (assignment v height) = some (globals v (FarmCalls.initial ledger height)) ∧
      writes x.file v height = some (globals v (FarmCalls.initial ledger height)) := by
  have decoded : CodeFarmDecode.decode x.file init = some .initFarm :=
    CodeFarmDecode.decoded ok init
  rw [CodeFarmGuards.actual ok,writes,decoded]
  exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem fresh (ok : CodeFarmImage.Checked x) (v : Venue n) (ledger : Ledger.State n)
    (height : Nat) (prior : Option (Snapshot n)) :
    deploy x.file v ledger height prior =
      match prior with
      | none => some (FarmCalls.initial ledger height)
      | some _ => none := by
  cases prior with
  | some _ => rfl
  | none =>
    obtain ⟨_,_,_,_,written⟩ := ordered ok v ledger height
    rw [deploy,written,Option.bind_some]
    simp [globals,FarmCalls.initial,unpack,guard]

theorem cons (k : String) (who : Fin n) (p : Position) (ps : Store n) (different : key ≠ k) :
    entry ((k,who,p) :: ps) key = entry ps key := by
  simp [entry,FarmCalls.find,different,Function.comp_def]

theorem updated {k : String} {owner : Fin n} {site : Site n}
    (different : key ≠ k) (found : FarmCalls.find k ps = some (owner,site))
    (who : Fin n) (p : Position) :
    entry (site.write k who p) key = entry ps key := by
  rw [FarmCalls.located found]
  unfold Site.write
  induction site.left with
  | nil => exact (cons _ _ _ _ different).trans (cons _ _ _ _ different).symm
  | cons head tail ih =>
    obtain ⟨name,id,row⟩ := head
    by_cases eq : key = name
    · simp [entry,FarmCalls.find,eq]
    · rw [List.cons_append,List.cons_append,cons _ _ _ _ eq,cons _ _ _ _ eq,ih]

private theorem transfer {payment : FarmJournal.Payment n} {value out : Option Nat}
    {write : Unit → Snapshot n}
    (ok : FarmProgram.transfer v s payment value write = .accepted t out)
    (same : entry (write ()).positions key = entry s.positions key) :
    entry t.positions key = entry s.positions key := by
  unfold FarmProgram.transfer at ok
  split at ok <;> try contradiction
  split at ok <;> cases ok
  exact same

theorem untouched {out : Option Nat}
    (other : FarmTicket.position r.action ≠ some key)
    (ok : FarmProgram.invoke v s r = .accepted t out) :
    entry t.positions key = entry s.positions key := by
  unfold FarmProgram.invoke at ok
  cases act : r.action with
  | syncSlot =>
    simp only [act,FarmProgram.advance] at ok
    split at ok <;> cases ok
    rfl
  | fundRewards m =>
    simp only [act,FarmProgram.advance,FarmProgram.collectFunds] at ok
    repeat' first | contradiction | split at ok
    exact transfer ok rfl
  | stake k m =>
    have diff : key ≠ k := fun h => other (by rw [act,h]; rfl)
    simp only [act,FarmProgram.advance,FarmProgram.deposit] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok
    · apply transfer ok
      exact cons _ _ _ _ diff
    · rename_i owner site found
      split at ok <;> try contradiction
      apply transfer ok
      exact updated diff found _ _
  | unstake k m =>
    have diff : key ≠ k := fun h => other (by rw [act,h]; rfl)
    simp only [act,FarmProgram.owned,FarmProgram.advance,FarmProgram.withdraw] at ok
    split at ok <;> try contradiction
    rename_i owner site found
    repeat' first | contradiction | split at ok
    apply transfer ok
    exact updated diff found _ _
  | claim k =>
    have diff : key ≠ k := fun h => other (by rw [act,h]; rfl)
    simp only [act,FarmProgram.owned,FarmProgram.advance,FarmProgram.harvest] at ok
    split at ok <;> try contradiction
    rename_i owner site found
    repeat' first | contradiction | split at ok
    apply transfer ok
    exact updated diff found _ _

theorem frame (other : FarmTicket.position r.action ≠ some key)
    {a b : Stored} (fixed : a key = b key) :
    cells (FarmProgram.commit v s r) a key = cells s b key := by
  unfold cells FarmProgram.commit
  cases ok : FarmProgram.invoke v s r with
  | failed _ => rw [fixed]
  | accepted t out =>
    simp only [untouched other ok,fixed]

theorem interval {rs : List (Request n)}
    (other : ∀ r ∈ rs, FarmTicket.position r.action ≠ some key)
    {a b : Stored} (fixed : a key = b key) :
    cells (FarmProgram.run v s rs) a key = cells s b key := by
  induction rs generalizing s with
  | nil => simp [FarmProgram.run,cells,fixed]
  | cons r rs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp other
    exact (ih (s := FarmProgram.commit v s r) tail).trans (frame head (a := b) rfl)

end SoraSwap.CodeFarmStorage
