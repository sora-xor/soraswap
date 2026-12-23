/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginBook
import SoraSwap.CodeMarginRuntime

/-!
The five public queries on canonical margin maps. Quantities and decimals
use units of 10⁻²⁸. Public observations include the query name, index and
numeric reply. We account separately for storage-presence bits visible
to the host. No statement here covers timing, fees or mutating calls.
-/
namespace SoraSwap.CodeMarginRead
open CodeMarginBook (Book)
open CodeMarginSelect (Frame select)
open CodeMarginMachine (Cell Event)
open CodeMarginDecode (writes packets parse)
open CodeMarginRuntime (inspect actual)
open CodePolicy (Loaded)
open MarginExecution (Account Config)
open Markets.Margin (S)

variable {n n' m k : Nat} {x : Loaded}

def field (r : Account n) : Nat → Option Nat
  | 3 => some r.collateral
  | 5 => some r.exposure
  | 6 => some r.healthBps
  | 8 => some r.liquidations
  | 18 => some r.approval
  | _ => none

def number (f : Frame n) : Cell → Option Nat
  | .lit 11 | .lit 12 | .lit 41 => some 0
  | .lit 2 => some 1
  | .lit 13 => some (10000*S)
  | .lit 38 => some (500*S)
  | .field (.key 39 (.encoded 0 .market)) => some f.market.weight
  | .field (.key 32 (.encoded 0 .market)) => some f.market.threshold
  | .field (.key 37 (.encoded 0 .market)) => some f.rate
  | .field (.key j (.encoded 0 .id)) => f.row.bind fun r => field r j
  | _ => none

def query (file : CodeImage.File) (f : Frame n) : Option (List Nat) := do
  let r ← inspect file f
  let .returned values := r.final | none
  values.mapM (number f)

def health : Option (Account n) → List Nat
  | none => [0,0,0,10000*S,0]
  | some r => [1,r.collateral,r.exposure,r.healthBps,r.liquidations]

def terms : Option (Config n) → List Nat
  | none => [0,0,0]
  | some c => [1,c.weight,c.threshold]

theorem fixed (ok : CodeMarginImage.Checked x) (f : Frame n) :
    query x.file {f with method := .main} = some [1] := by
  rw [query,actual ok]
  rfl

theorem market (ok : CodeMarginImage.Checked x) (f : Frame n) :
    query x.file {f with method := .market} =
      some (terms (if f.listed then some f.market else none)) := by
  rw [query,actual ok]
  cases f with
  | mk _ _ _ listed _ _ _ _ _ _ _ _ _ _ _ => cases listed <;> rfl

theorem read (ok : CodeMarginImage.Checked x) (f : Frame n) :
    query x.file {f with method := .health} = some (health f.row) := by
  rw [query,actual ok]
  cases f with
  | mk _ _ _ _ row _ _ _ _ _ _ _ _ _ _ => cases row <;> rfl

theorem ceiling (ok : CodeMarginImage.Checked x) (f : Frame n) :
    query x.file {f with method := .approval} = some [((f.row.map Account.approval).getD 0)] := by
  rw [query,actual ok]
  cases f with
  | mk _ _ _ _ row _ _ _ _ _ _ _ stored _ _ =>
    cases row with
    | none => rfl
    | some r =>
      cases r with
      | mk _ _ _ cap _ _ => cases stored <;> cases cap <;> rfl

theorem penalty (ok : CodeMarginImage.Checked x) (f : Frame n) :
    query x.file {f with method := .penalty} =
      some [if f.configured then f.rate else 500*S] := by
  rw [query,actual ok]
  simp only [select,CodeMarginSpec.spec,CodeMarginSpec.rate,CodeMarginSpec.success]
  split <;> rfl

def lookup : Event → Bool
  | .lookup _ => true
  | _ => false

theorem inert (ok : CodeMarginImage.Checked x) {f : Frame n}
    (view : f.method ∈ [.main,.market,.health,.approval,.penalty]) :
    ∃ r, inspect x.file f = some r ∧ writes r.log = [] ∧ packets r.log = [] ∧
      parse r = none ∧ r.log.all lookup = true ∧
      ∃ values, r.final = .returned values ∧ values.length = f.method.width := by
  refine ⟨_,actual ok f,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at view
  rcases view with h | h | h | h | h <;> simp only [CodeMarginDecode.decoded,select,h]
  · exact ⟨rfl,rfl,rfl,rfl,_,rfl,rfl⟩
  · cases f.listed <;> exact ⟨rfl,rfl,rfl,rfl,_,rfl,rfl⟩
  · cases f.row.isSome <;> exact ⟨rfl,rfl,rfl,rfl,_,rfl,rfl⟩
  · cases f.approved <;> exact ⟨rfl,rfl,rfl,rfl,_,rfl,rfl⟩
  · cases f.configured <;> exact ⟨rfl,rfl,rfl,rfl,_,rfl,rfl⟩

inductive View (m k : Nat) where
  | main
  | market (i : Fin k)
  | penalty (i : Fin k)
  | health (j : Fin m)
  | approval (j : Fin m)
  deriving DecidableEq, Repr

def blank (actor : Fin n) : Frame n :=
  ⟨.main,actor,⟨actor,actor,0,0,0,1⟩,false,none,false,0,0,0,0,false,500*S,false,false,false⟩

def frame (actor : Fin n) (s : Book n m k) : View m k → Frame n
  | .main => blank actor
  | .market i => {blank actor with
      method := .market,listed := (s.markets i).isSome,market := (s.markets i).getD (blank actor).market}
  | .penalty i => {blank actor with
      method := .penalty,configured := (s.rates i).isSome,rate := s.rate i}
  | .health j => {blank actor with method := .health,row := s.row j}
  | .approval j => {blank actor with method := .approval,row := s.row j,stored := s.stored j}

def ask (file : CodeImage.File) (actor : Fin n) (s : Book n m k) (v : View m k) :=
  query file (frame actor s v)

def visible (s : Book n m k) : View m k → List Nat
  | .main => [1]
  | .market i => terms (s.markets i)
  | .penalty i => [s.rate i]
  | .health j => health (s.row j)
  | .approval j => [((s.row j).map Account.approval).getD 0]

theorem exactView (ok : CodeMarginImage.Checked x) (actor : Fin n) (s : Book n m k) (v : View m k) :
    ask x.file actor s v = some (visible s v) := by
  cases v with
  | main => exact fixed ok (blank actor)
  | market i =>
    unfold ask
    have readback := market ok (frame actor s (.market i))
    simp only [frame] at readback ⊢
    cases h : s.markets i <;> simp [visible,h] at readback ⊢ <;> exact readback
  | penalty i =>
    unfold ask
    have readback := penalty ok (frame actor s (.penalty i))
    simp only [frame] at readback ⊢
    cases h : s.rates i <;> simp [visible,Book.rate,h] at readback ⊢ <;> exact readback
  | health j => exact read ok (frame actor s (.health j))
  | approval j => exact ceiling ok (frame actor s (.approval j))

inductive Plan (m k : Nat) where
  | stop
  | ask (v : View m k) (next : List Nat → Plan m k)

def collect (file : CodeImage.File) (actor : Fin n) (s : Book n m k) :
    Plan m k → Option (List (View m k × List Nat))
  | .stop => some []
  | .ask v next => do
    let row ← ask file actor s v
    return (v,row) :: (← collect file actor s (next row))

theorem adaptive (ok : CodeMarginImage.Checked x) (actor : Fin n) (other : Fin n')
    {s : Book n m k} {t : Book n' m k} (same : visible s = visible t) (plan : Plan m k) :
    collect x.file actor s plan = collect x.file other t plan := by
  induction plan with
  | stop => rfl
  | ask v next ih => simp only [collect,exactView ok,same,ih]

theorem observations (ok : CodeMarginImage.Checked x) (actor : Fin n) (other : Fin n')
    (s : Book n m k) (t : Book n' m k) :
    (∀ plan, collect x.file actor s plan = collect x.file other t plan) ↔ visible s = visible t := by
  refine ⟨fun all => ?_,fun same => adaptive ok actor other same⟩
  funext v
  have hit := all (.ask v fun _ => .stop)
  simpa [collect,exactView ok] using hit

structure Assignment (n m k : Nat) where
  ledger : Ledger.State n
  terms : Fin k → Config n
  owner : Fin m → Fin n
  linked : Fin m → Option (Fin k)
  stored : Fin m → Bool
  configured : Fin k → Bool

/-- Retain numeric answers while changing callers, the ledger, account
owners, links, controllers, vaults, assets, precision and the storage
representation of zero approvals and default penalties. -/
def reassign (s : Book n m k) (a : Assignment n' m k) : Book n' m k :=
  ⟨a.ledger,
   fun i => (s.markets i).map fun c => {a.terms i with weight := c.weight,threshold := c.threshold},
   fun i => if (a.configured i && (s.markets i).isSome) || s.rate i != 500*S then some (s.rate i) else none,
   fun j => (s.row j).map fun r =>
      ⟨a.owner j,r.collateral,r.exposure,r.approval,r.healthBps,r.liquidations⟩,
   fun j => (s.row j).any fun r => a.stored j || decide (0 < r.approval),
   a.linked⟩

theorem preserves (s : Book n m k) (a : Assignment n' m k) :
    visible s = visible (reassign s a) := by
  funext v
  cases v with
  | main => rfl
  | market i =>
    simp only [visible,reassign]
    cases s.markets i <;> rfl
  | health j | approval j =>
    simp only [visible,reassign]
    cases s.row j <;> rfl
  | penalty i =>
    simp only [visible,Book.rate,reassign]
    by_cases same : (s.rates i).getD (500*S) = 500*S
    · cases a.configured i <;> cases h : (s.markets i).isSome <;> simp [same]
    · simp [same]

theorem identities (ok : CodeMarginImage.Checked x) (actor : Fin n) (other : Fin n')
    (s : Book n m k) (a : Assignment n' m k) (plan : Plan m k) :
    collect x.file actor s plan = collect x.file other (reassign s a) plan := by
  exact adaptive ok actor other (preserves s a) plan

/-- The ordered presence replies to the actual lookup events. -/
def trace (file : CodeImage.File) (actor : Fin n) (s : Book n m k) (v : View m k) :=
  let f := frame actor s v
  (inspect file f).map fun r => r.log.map (CodeMarginGuards.reply f)

def presence (s : Book n m k) : View m k → List (Option Bool)
  | .main => []
  | .market i => List.replicate 3 (some (s.markets i).isSome)
  | .penalty i => [some (s.rates i).isSome]
  | .health j => List.replicate 5 (some (s.row j).isSome)
  | .approval j => [some (s.approved j)]

theorem host (ok : CodeMarginImage.Checked x) (actor : Fin n) (s : Book n m k) (v : View m k) :
    trace x.file actor s v = some (presence s v) := by
  simp only [trace,actual ok]
  cases v <;> rfl

/-- Given equal public replies, the extra distinctions available from
lookup presence are exactly which approvals and penalties were stored. -/
theorem storage (ok : CodeMarginImage.Checked x) (actor : Fin n) (other : Fin n')
    {s : Book n m k} {t : Book n' m k} (same : visible s = visible t) :
    (∀ v, trace x.file actor s v = trace x.file other t v) ↔
      s.approved = t.approved ∧ (∀ i, (s.rates i).isSome = (t.rates i).isSome) := by
  simp only [host ok,Option.some.injEq]
  constructor
  · intro all
    constructor
    · funext j
      simpa [presence] using all (.approval j)
    · intro i
      simpa [presence] using all (.penalty i)
  · rintro ⟨consent,rates⟩ v
    cases v with
    | main => rfl
    | approval j => simp only [presence,consent]
    | penalty i => simp only [presence,rates]
    | market i =>
      have seen := congrFun same (.market i)
      simp only [visible] at seen
      simp only [presence]
      cases hs : s.markets i <;> cases ht : t.markets i <;> first | rfl | simp [hs,ht,terms] at seen
    | health j =>
      have seen := congrFun same (.health j)
      simp only [visible] at seen
      simp only [presence]
      cases hs : s.row j <;> cases ht : t.row j <;> first | rfl | simp [hs,ht,health] at seen

end SoraSwap.CodeMarginRead
