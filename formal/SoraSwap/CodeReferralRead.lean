/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeReferralDecode

/-!
The three public views have no writes or asset movements. Decode their
return registers as numeric values (account indices use Fin.val).
Only the presence of an owner is public in the member view. The parent
is reported by presence and counters. Public transcripts here consist
of requested methods, names and their return values.
-/
namespace SoraSwap.CodeReferralRead
open CodeReferralMachine (Cell Result Event)
open CodeReferralDecode (inspect actual writes packets)
open CodeReferralSelect (Frame select)
open CodePolicy (Loaded)
open ReferralExecution (Book Member Config Rows)

variable {n m : Nat} {x : Loaded}

def counter (r : Member n m) : Nat → Option Nat
  | 17 => some r.pending
  | 19 => some r.earned
  | 22 => some r.paid
  | 23 => some r.count
  | _ => none

def number (f : Frame n m) : Cell → Option Nat
  | .lit 1 | .lit 25 => some 0
  | .lit 24 => some 1
  | .field (.lit 3) => some f.config.asset
  | .field (.lit 6) => some f.config.treasury.val
  | .field (.lit 21) => some f.config.threshold
  | .field (.lit 11) => some f.config.direct
  | .field (.lit 27) => some f.config.parent
  | .field (.key k (.encoded 9 .member)) => counter f.row k
  | .field (.key k (.encoded 9 (.field (.key 10 (.encoded 9 .member))))) =>
    f.row.parent.bind fun p => counter (f.book p) k
  | _ => none

def query (file : CodeImage.File) (f : Frame n m) : Option (List Nat) := do
  let r ← inspect file f
  let .returned values := r.final | none
  values.mapM (number f)

def config (c : Config n) := [c.asset,c.treasury.val,c.threshold,c.direct,c.parent]

def counters (r : Member n m) := [r.pending,r.earned,r.paid,r.count]

def publicRow (c : Config n) (b : Book n m) (i : Fin m) :=
  let r := b i
  [r.owner.isSome.toNat,c.threshold,c.direct,c.parent] ++
    (if r.owner.isSome then counters r else [0,0,0,0]) ++
    [r.parent.isSome.toNat] ++
    ((r.parent.map fun p => counters (b p)).getD [0,0,0,0])

theorem fixed (ok : CodeReferralImage.Checked x) (f : Frame n m) :
    query x.file {f with method := .main} = some [1] ∧
    query x.file {f with method := .config} = some (config f.config) := by
  simp only [query,actual ok]
  exact ⟨rfl,rfl⟩

theorem read (ok : CodeReferralImage.Checked x) (f : Frame n m) :
    query x.file {f with method := .mirror} =
      some (publicRow f.config f.book f.member) := by
  rw [query,actual ok]
  cases own : (f.book f.member).owner <;> cases parent : (f.book f.member).parent <;>
    simp [select,Frame.row,own,parent,CodeReferralSpec.spec,CodeReferralSpec.mirror,
      CodeReferralSpec.success,CodeReferralSpec.counters,CodeReferralSpec.flag,
      CodeReferralSpec.fixed,CodeReferralSpec.value,CodeReferralSpec.key,
      number,counter,publicRow,counters]

/-- On a sound book the zeros for a missing map key agree with the row
in the execution model. -/
theorem sound (ok : CodeReferralImage.Checked x) (f : Frame n m)
    (rows : Rows f.config f.book) :
    query x.file {f with method := .mirror} = some
      ([f.row.owner.isSome.toNat,f.config.threshold,f.config.direct,f.config.parent] ++
        counters f.row ++ [f.row.parent.isSome.toNat] ++
        (f.row.parent.map fun p => counters (f.book p)).getD [0,0,0,0]) := by
  rw [read ok]
  unfold publicRow Frame.row
  cases own : (f.book f.member).owner with
  | none => rw [rows.absent _ own]; rfl
  | some _ => simp [own]

def lookup : Event → Bool
  | .lookup _ => true
  | _ => false

theorem inert (ok : CodeReferralImage.Checked x) {f : Frame n m}
    (view : f.method ∈ [.main,.config,.mirror]) :
    ∃ r, inspect x.file f = some r ∧ writes r.log = [] ∧ packets r.log = [] ∧
      r.log.all lookup = true ∧ ∃ values, r.final = .returned values ∧
        values.length = f.method.width := by
  refine ⟨_,actual ok f,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at view
  rcases view with h | h | h <;> simp only [select,h]
  · exact ⟨rfl,rfl,rfl,_,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl,_,rfl,rfl⟩
  cases f.row.owner.isSome <;> cases f.row.parent.isSome <;> exact ⟨rfl,rfl,rfl,_,rfl,rfl⟩

inductive View (m : Nat) where
  | main
  | config
  | mirror (i : Fin m)

def ask (file : CodeImage.File) (f : Frame n m) : View m → Option (List Nat)
  | .main => query file {f with method := .main}
  | .config => query file {f with method := .config}
  | .mirror i => query file {f with method := .mirror,member := i}

def visible (f : Frame n m) : View m → List Nat
  | .main => [1]
  | .config => config f.config
  | .mirror i => publicRow f.config f.book i

theorem exactView (ok : CodeReferralImage.Checked x) (f : Frame n m) (v : View m) :
    ask x.file f v = some (visible f v) := by
  cases v with
  | main => exact (fixed ok f).1
  | config => exact (fixed ok f).2
  | mirror i => exact read ok {f with member := i}

inductive Plan (m : Nat) where
  | stop
  | ask (v : View m) (next : List Nat → Plan m)

def collect (file : CodeImage.File) (f : Frame n m) :
    Plan m → Option (List (View m × List Nat))
  | .stop => some []
  | .ask v next => do
    let row ← ask file f v
    return (v,row) :: (← collect file f (next row))

theorem adaptive (ok : CodeReferralImage.Checked x) {a b : Frame n m}
    (same : visible a = visible b) (plan : Plan m) :
    collect x.file a plan = collect x.file b plan := by
  induction plan with
  | stop => rfl
  | ask v next ih => simp only [collect,exactView ok,same,ih]

/-- Every visible difference is observable in a single query. -/
theorem observations (ok : CodeReferralImage.Checked x) (a b : Frame n m) :
    (∀ plan, collect x.file a plan = collect x.file b plan) ↔ visible a = visible b := by
  refine ⟨fun all => ?_,fun same => adaptive ok same⟩
  funext v
  have hit := all (.ask v fun _ => .stop)
  simpa [collect,exactView ok] using hit

/-- Reassigning any owner identities, changing the caller, or changing
host inputs outside the visible configuration and book statistics has no
effect on an adaptive observer of these public views. -/
theorem owners (ok : CodeReferralImage.Checked x) {a b : Frame n m}
    (cfg : config a.config = config b.config)
    (bound : ∀ i, (a.book i).owner.isSome = (b.book i).owner.isSome)
    (links : ∀ i, (a.book i).parent = (b.book i).parent)
    (amounts : ∀ i, counters (a.book i) = counters (b.book i))
    (plan : Plan m) : collect x.file a plan = collect x.file b plan := by
  apply adaptive ok _ plan
  funext v
  cases v with
  | main => rfl
  | config => exact cfg
  | mirror i =>
    simp only [config,List.cons.injEq] at cfg
    obtain ⟨_,_,threshold,direct,parent,_⟩ := cfg
    simp only [visible,publicRow,bound,links,amounts,threshold,direct,parent]

end SoraSwap.CodeReferralRead
