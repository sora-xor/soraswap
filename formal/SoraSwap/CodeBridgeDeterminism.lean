/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBridgeApproval
import SoraSwap.CodeBridgeGuards

/-!
A method and its host replies distinguish every pair of paths.
The observer only needs replies to queries on the executed prefix.
-/
namespace SoraSwap.CodeBridgeDeterminism
open CodeBridgeMachine (Path Event interpret)
open CodeBridgeGuards (expected reply)
open CodeBridgeSelect (Encoding listing select)
open CodeBridgeApproval (registration method)
open BridgePosted (Manager State Action)
open CodeBridgeSpec (spec paths exhaustive)
open CodePolicy (Loaded)

abbrev Responses := Event → Option Bool

def diverge (p q : Path) : List Event → List Event → Bool
  | e :: xs, f :: ys => e == f && (expected p e != expected q f || diverge p q xs ys)
  | _,_ => false

def separated (p q : Path) :=
  p.action != q.action || p == q || diverge p q (spec p).log (spec q).log

set_option maxRecDepth 16384
set_option maxHeartbeats 18000000

theorem pairwise : paths.all (fun p => paths.all (separated p)) = true := by decide +kernel

def Consistent (host : Responses) (p : Path) (xs : List Event) :=
  ∀ e ∈ xs, expected p e = host e

private theorem agreement {p q : Path} {xs ys : List Event} {host : Responses}
    (left : Consistent host p xs) (right : Consistent host q ys) :
    diverge p q xs ys = false := by
  induction xs generalizing ys with
  | nil => rfl
  | cons e xs ih =>
    cases ys with
    | nil => rfl
    | cons f ys =>
      by_cases eq : e = f
      · subst f
        have same := (left e (by simp)).trans (right e (by simp)).symm
        have rest := ih (ys := ys) (fun _ h => left _ (List.mem_cons_of_mem _ h))
          (fun _ h => right _ (List.mem_cons_of_mem _ h))
        simp [diverge,same,rest]
      · simp [diverge,eq]

theorem unique {x : Loaded} {host : Responses} {p q : Path} {s t : CodeBridgeMachine.Result}
    (ok : CodeBridgeImage.Checked x) (method : p.action = q.action)
    (one : interpret x.file p = some s) (two : interpret x.file q = some t)
    (left : Consistent host p s.log) (right : Consistent host q t.log) :
    p = q ∧ s = t := by
  rw [CodeBridgeTrace.image ok] at one two
  cases Option.some.inj one
  cases Option.some.inj two
  have pair := List.all_eq_true.mp (List.all_eq_true.mp pairwise p (exhaustive p)) q (exhaustive q)
  simp [separated,method,agreement left right] at pair
  exact ⟨pair,congrArg spec pair⟩

variable {n : Nat}

def path (z : Encoding) (c : Manager n) (s : State n) (actor : Fin n) : Action n → Path
  | .register key coin h d => .register (listing s.book (registration c actor key coin h d))
  | .relay e => select z c.registry c.controls s.cash e

def frame (c : Manager n) (actor : Fin n) : Action n → CodeBridgeDecode.Frame n
  | .register key coin h d => .listing (registration c actor key coin h d)
  | .relay e => .relay c.registry e

def host (z : Encoding) (c : Manager n) (s : State n) (actor : Fin n) : Action n → Responses
  | .register key coin h d => reply (.listing (registration c actor key coin h d)) s.book
  | .relay e => reply (.relay c.registry e) (z,c.controls,s.cash)

theorem entrypoint (z : Encoding) (c : Manager n) (s : State n) (actor : Fin n)
    (op : Action n) : (path z c s actor op).action = method op := by
  cases op with
  | register => rfl
  | relay => exact CodeBridgeSelect.method _ _ _ _ _

theorem matchesHost (z : Encoding) (c : Manager n) (s : State n) (actor : Fin n)
    (op : Action n) :
    Consistent (host z c s actor op) (path z c s actor op) (spec (path z c s actor op)).log := by
  cases op with
  | register k coin h d => exact CodeBridgeGuards.registration s.book (registration c actor k coin h d)
  | relay e => exact CodeBridgeGuards.relay z c.registry c.controls s.cash e

theorem determined {x : Loaded} (ok : CodeBridgeImage.Checked x) (z : Encoding) (c : Manager n)
    (s : State n) (actor : Fin n) (op : Action n) (q : Path) (t : CodeBridgeMachine.Result)
    (entry : q.action = method op) (run : interpret x.file q = some t)
    (answers : Consistent (host z c s actor op) q t.log) :
    q = path z c s actor op ∧ t = spec (path z c s actor op) := by
  exact unique ok (entry.trans (entrypoint z c s actor op).symm) run
    (CodeBridgeTrace.image ok _) answers (matchesHost z c s actor op)

end SoraSwap.CodeBridgeDeterminism
