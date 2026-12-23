/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRouteControlEval
import SoraSwap.CodeRoutePrograms

/-!
Compose successful router controls with future calls. Model the permission
store by the exact pair (account, payload), with idempotent assignment on
success. The host can refuse the entire change. No policy on JSON fields
other than the name is inferred from this program.
-/
namespace SoraSwap.CodeRouteAuthority
open CodeRouteControl (Inputs Action Result run Verified toggle nested)
open CodeImage (File)
open CodeRoutePrograms (stage encode)
open CodeRouteTable (Method)

structure Book (α : Type) where
  paused : Int
  granted : Nat → α → Bool

variable {α : Type} [DecidableEq α] {file : File} {e : Inputs α} {s : Book α}

def change (s : Book α) : Action α → Book α
  | .pause p => {s with paused := p}
  | .lookup _ => s
  | .change flag who payload =>
    {s with granted := fun i x => if i = who ∧ x = payload then flag else s.granted i x}

inductive MethodId where
  | pause
  | permission
  deriving DecidableEq

def root : MethodId → CodeQuoteIR.Shape
  | .pause => toggle
  | .permission => nested

def commit (file : File) (e : Inputs α) (s : Book α) (method : MethodId) (admitted : Bool) :=
  if admitted then
    match run file e (root method) with
    | some (.done xs) => xs.foldl change s
    | _ => s
  else s

def CanSet (e : Inputs α) :=
  e.admin = true ∧ ((e.pause = 0 ∧ e.actor = e.owner) ∨
    (e.pause = 1 ∧ (e.actor = e.owner ∨ e.actor = e.guardian)))

instance (e : Inputs α) : Decidable (CanSet e) := by unfold CanSet; infer_instance

def CanChange (e : Inputs α) (who : Nat) :=
  e.admin = true ∧ e.actor = e.owner ∧ e.name e.permission = some "CanTransferAsset" ∧
    e.account e.pool = some who

instance (e : Inputs α) (who : Nat) : Decidable (CanChange e who) := by
  unfold CanChange; infer_instance

theorem pause (ok : Verified file) (e : Inputs α) (s : Book α) (admitted : Bool) :
    commit file e s .pause admitted =
      if admitted = true ∧ CanSet e then {s with paused := e.pause} else s := by
  cases admitted
  · rfl
  by_cases yes : CanSet e
  · have ran := (ok.pause_iff e [.pause e.pause]).2 ⟨yes.1,yes.2,rfl⟩
    simp [commit,root,ran,change,yes]
  have no : ∀ xs, run file e toggle ≠ some (.done xs) := by
    intro xs ran
    obtain ⟨a,b,_⟩ := (ok.pause_iff e xs).1 ran
    exact yes ⟨a,b⟩
  simp only [commit,root,ite_true,yes,and_false,ite_false]

theorem permission (ok : Verified file) (e : Inputs α) (s : Book α) (admitted : Bool) :
    let z := commit file e s .permission admitted
    z.paused = s.paused ∧ ∀ who payload, z.granted who payload =
      if admitted = true ∧ CanChange e who ∧ payload = e.permission then e.enabled
      else s.granted who payload := by
  cases admitted
  · exact ⟨rfl,fun _ _ => rfl⟩
  simp only [commit,root,ite_true,true_and]
  split
  · rename_i xs ran
    obtain ⟨admin,actor,name,id,target,rfl⟩ := (ok.change_iff e xs).1 ran
    refine ⟨rfl,fun who payload => ?_⟩
    simp [change,CanChange,admin,actor,name,target,eq_comm]
  · rename_i failed
    refine ⟨rfl,fun who payload => ?_⟩
    split
    · rename_i h
      have ran := (ok.change_iff e [.lookup e.pool,.change e.enabled who e.permission]).2
        ⟨h.1.1,h.1.2.1,h.1.2.2.1,who,h.1.2.2.2,rfl⟩
      exact (failed _ ran).elim
    · rfl

structure Request (α : Type) where
  inputs : Inputs α
  method : MethodId
  admitted : Bool

def applyRequest (file : File) (s : Book α) (r : Request α) :=
  commit file r.inputs s r.method r.admitted

theorem protectedRight (ok : Verified file) (s : Book α) (xs : List (Request α))
    (who : Nat) (payload : α)
    (absent : ∀ r ∈ xs, r.method = .permission → r.admitted = true →
      r.inputs.permission = payload → ¬ CanChange r.inputs who) :
    (xs.foldl (applyRequest file) s).granted who payload = s.granted who payload := by
  induction xs generalizing s with
  | nil => rfl
  | cons r rest ih =>
    rw [List.foldl_cons,ih _ (fun y hy => absent _ (List.mem_cons_of_mem _ hy)),applyRequest]
    cases method : r.method with
    | pause => rw [pause ok]; split <;> rfl
    | permission =>
      rw [(permission ok r.inputs s r.admitted).2]
      split
      · rename_i h
        exact (absent r List.mem_cons_self method h.1 h.2.2.symm h.2.1).elim
      · rfl

theorem remainsPaused (ok : Verified file) (s : Book α) (xs : List (Request α))
    (paused : s.paused = 1)
    (noResume : ∀ r ∈ xs, r.method = .pause → r.admitted = true → r.inputs.admin = true →
      r.inputs.pause = 0 → r.inputs.actor ≠ r.inputs.owner) :
    (xs.foldl (applyRequest file) s).paused = 1 := by
  induction xs generalizing s with
  | nil => exact paused
  | cons r rest ih =>
    rw [List.foldl_cons]
    apply ih _ _ (fun y hy => noResume _ (List.mem_cons_of_mem _ hy))
    unfold applyRequest
    cases method : r.method with
    | permission => exact (permission ok _ _ _).1.trans paused
    | pause =>
      rw [pause ok]
      split
      · rename_i h
        rcases h.2.2 with ⟨zero,actor⟩ | ⟨one,_⟩
        · exact (noResume r List.mem_cons_self method h.1 h.2.1 zero actor).elim
        · exact one
      · exact paused

theorem halted (controls : Verified file) (routes : CodeRouteTable.Verified file)
    (s : Book α) (xs : List (Request α)) (paused : s.paused = 1)
    (noResume : ∀ r ∈ xs, r.method = .pause → r.admitted = true → r.inputs.admin = true →
      r.inputs.pause = 0 → r.inputs.actor ≠ r.inputs.owner)
    (env : CodeQuoteEval.Inputs)
    (read : env.field 12 = encode (xs.foldl (applyRequest file) s).paused) :
    ∀ child depth m q direction minimum,
      stage file env child depth m q direction minimum = none := by
  intro child depth m q direction minimum
  apply CodeRoutePrograms.invalid routes
  intro h
  rw [remainsPaused controls s xs paused noResume] at read
  exact (by decide : encode 1 ≠ 0) (read.symm.trans h.1)

end SoraSwap.CodeRouteAuthority
