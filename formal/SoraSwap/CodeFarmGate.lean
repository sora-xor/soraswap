/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmRelease

/-! Bind method selection to the role registry. Authorization and the
fresh initializer check are host gates, separate from ledger admission. -/
namespace SoraSwap.CodeFarmGate
open CodeFarmClaim (Host Accurate)
open CodeFarmImage (Bundle Checked)
open CodeFarmBlocks (Action)
open CodePolicy (Loaded)
open AssetAccess (Entry Role approved origins)
open FarmCustody (Venue)
open FarmCalls (Request Snapshot)

variable {n : Nat} {files : List Loaded} {entries : List Entry} {x : Loaded}
  {v : Venue n} {g : Host}

def action : FarmCalls.Action → Action
  | .syncSlot => .sync
  | .fundRewards _ => .fund
  | .stake .. => .stake
  | .unstake .. => .unstake
  | .claim _ => .claim

def required : FarmCalls.Action → Role
  | .syncSlot => .entry
  | _ => .assetOps

def selected (entries : List Entry) (a : Action) :=
  (entries.filter fun e => e.name == CodeFarmBlocks.owner ++ "." ++ a.name).map
    fun e => (e.mutable,e.role)

theorem registry (h : Bundle files entries) (a : FarmCalls.Action) :
    selected entries (action a) = [(true,required a)] := by
  have role := h.roles (action a)
  cases a <;> exact role

abbrev Permit (n : Nat) := Request n → Role → Bool

def authorize (entries : List Entry) (permit : Permit n) (r : Request n) :=
  match selected entries (action r.action) with
  | [(true,role)] => permit r role
  | _ => false

theorem authorized (h : Bundle files entries) (permit : Permit n) (r : Request n) :
    authorize entries permit r = permit r (required r.action) := by
  rw [authorize,registry h]

def applyCall (file : CodeImage.File) (entries : List Entry) (permit : Permit n)
    (g : Host) (v : Venue n) (s : Snapshot n) (r : Request n) :=
  if authorize entries permit r then CodeFarmRuntime.commit file g v s r else s

def permitted (permit : Permit n) (rs : List (Request n)) :=
  rs.filter fun r => permit r (required r.action)

def boot (file : CodeImage.File) (entries : List Entry) (permit : Permit n)
    (g : Host) (v : Venue n) (i : Ledger.State n) (height : Nat)
    (prior : Option (Snapshot n)) (rs : List (Request n)) : Option (Snapshot n) := do
  guard (selected entries .initFarm = [(false,.initializer)])
  let s ← CodeFarmStorage.deploy file v i height prior
  return rs.foldl (applyCall file entries permit g v) s

theorem replay (h : Bundle files entries) (file : CodeImage.File) (permit : Permit n)
    (g : Host) (v : Venue n) (s : Snapshot n) (rs : List (Request n)) :
    rs.foldl (applyCall file entries permit g v) s =
      CodeFarmRuntime.run file g v s (permitted permit rs) := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldl_cons,ih,applyCall,authorized h,permitted,List.filter_cons]
    cases permit r (required r.action) <;> rfl

theorem start (h : Bundle files entries) (ok : Checked x) (permit : Permit n)
    (g : Host) (v : Venue n) (i : Ledger.State n) (height : Nat)
    (prior : Option (Snapshot n)) (rs : List (Request n)) :
    boot x.file entries permit g v i height prior rs =
      match prior with
      | none => some (CodeFarmRuntime.run x.file g v (FarmCalls.initial i height) (permitted permit rs))
      | some _ => none := by
  have role : selected entries .initFarm = [(false,.initializer)] := h.roles .initFarm
  cases prior <;> simp [boot,guard,role,CodeFarmStorage.fresh ok,replay h]

def Every {α : Type} (P : List α → Prop) (xs : List α) := ∀ k, P (xs.take k)

theorem cons {α : Type} (P : List α → Prop) (z : α) (xs : List α) :
    Every P (z :: xs) ↔ P [] ∧ Every (fun ys => P (z :: ys)) xs := by
  constructor
  · intro h
    exact ⟨h 0,fun k => h (k+1)⟩
  rintro ⟨zero,more⟩ (_|k)
  · exact zero
  exact more k

theorem prefixes {α : Type} (f : α → Bool) (P : List α → Prop) (xs : List α) :
    Every P (xs.filter f) ↔ Every (fun ys => P (ys.filter f)) xs := by
  induction xs generalizing P with
  | nil => simp [Every]
  | cons z xs ih =>
    cases g : f z
    · rw [List.filter_cons_of_neg (by simp [g]),ih,cons]
      simp only [List.filter_cons,g,Bool.false_eq_true,ite_false,List.filter_nil]
      exact ⟨fun h => ⟨h 0,h⟩,And.right⟩
    · simp only [List.filter_cons,g,ite_true,cons,List.filter_nil]
      exact and_congr_right fun _ => ih _

theorem audit (h : Bundle files entries) (ok : Checked x) (a : Accurate g v) (permit : Permit n)
    (i : Ledger.State n) (height : Nat) (rs : List (Request n)) :
    0 ≤ FarmMonitor.audit v i height (permitted permit rs) ↔
      ∀ k, ∃ s, boot x.file entries permit g v i height none (rs.take k) = some s ∧
        FarmPrecision.Covered v i s := by
  simp only [start h ok,Option.some.injEq,exists_eq_left']
  rw [CodeFarmHistory.reserve ok a]
  exact prefixes (fun r => permit r (required r.action))
    (fun xs => FarmPrecision.Covered v i (CodeFarmRuntime.run x.file g v (FarmCalls.initial i height) xs)) rs

theorem reconcile (h : Bundle files entries) (pass : approved entries)
    (roots : FarmJournal.Roots (origins entries .transfer)) :
    ∃ x ∈ files, Checked x ∧ ∃ labels, FarmJournal.Bound entries labels ∧
      ∀ {n : Nat} {g : Host} {v : Venue n}, Accurate g v → ∀ (permit : Permit n)
        (i : Ledger.State n) height rs, ∃ s, boot x.file entries permit g v i height none rs = some s ∧
          FarmCalls.Result entries labels v i s := by
  obtain ⟨x,mem,ok⟩ := h.present
  obtain ⟨labels,bound,all⟩ := CodeFarmHistory.reconcile ok pass roots
  refine ⟨x,mem,ok,labels,bound,?_⟩
  intro n g v a permit i height rs
  exact ⟨_,start h ok permit g v i height none rs,all a i height _⟩

end SoraSwap.CodeFarmGate
