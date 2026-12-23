/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBridgeListing

/-! Both the custody mutation and the replay marker depend on ledger
admission. A retirement without a payment still consumes the message. -/
namespace SoraSwap.CodeBridgeCommit
open CodePolicy (Loaded)
open CodeBridgeMachine (interpret)
open CodeBridgeSelect (Encoding select)
open CodeBridgeDecode (post)
open CodeBridgePlan (expected proposal result)
open Settlement (Registry Controls State Call settle operation effect permitted record)
open Ledger (Admit)

variable {n : Nat}

def preview (f : CodeImage.File) (z : Encoding) (c : Registry n) (p : Controls n)
    (s : State n) (e : Call n) :=
  (interpret f (select z c p s e)).bind (CodeBridgeStore.relay c s e)

def run (f : CodeImage.File) (z : Encoding) (c : Registry n) (p : Controls n)
    (auth : Admit n) (s : State n) (e : Call n) :=
  (preview f z c p s e).bind (post auth s.ledger)

def execute (f : CodeImage.File) (z : Encoding) (c : Registry n) (p : Controls n)
    (auth : Admit n) (s : State n) (e : Call n) :=
  (run f z c p auth s e).map Prod.fst

def commit (f : CodeImage.File) (z : Encoding) (c : Registry n) (p : Controls n)
    (auth : Admit n) (s : State n) (e : Call n) :=
  (execute f z c p auth s e).getD s

variable {x : Loaded} {z : Encoding} {c : Registry n} {p : Controls n}
  {s t : State n} {e : Call n} {auth : Admit n}

theorem proposed (ok : CodeBridgeImage.Checked x) :
    preview x.file z c p s e = expected c p s e := by
  rw [preview,CodeBridgeTrace.image ok,Option.bind_some,CodeBridgePlan.proposed]

theorem returned (ok : CodeBridgeImage.Checked x) :
    run x.file z c p auth s e = (settle c p auth s e).map (fun out => (out,result s e)) := by
  rw [run,proposed ok,expected,settle]
  split
  · cases paid : effect auth s.ledger (operation c e) <;> simp [post,proposal,paid]
  · rfl

theorem posted (ok : CodeBridgeImage.Checked x) :
    execute x.file z c p auth s e = settle c p auth s e := by
  rw [execute,returned ok]
  cases settle c p auth s e <;> rfl

theorem applied (ok : CodeBridgeImage.Checked x)
    (paid : execute x.file z c p auth s e = some t) :
    permitted c p s e ∧ preview x.file z c p s e = some (proposal c s e) ∧
    effect auth s.ledger (operation c e) = some t.ledger ∧ t = record c s e t.ledger ∧
    run x.file z c p auth s e = some (t,result s e) := by
  rw [posted ok] at paid
  rw [returned ok,paid,proposed ok]
  unfold settle at paid
  split at paid
  · rename_i valid
    obtain ⟨l,transferred,rfl⟩ := Option.map_eq_some_iff.mp paid
    refine ⟨valid,by simp [expected,valid],?_,?_,rfl⟩ <;>
      cases h : e.direction <;> simp [record,h,transferred]
  contradiction

theorem rollback (ok : CodeBridgeImage.Checked x)
    (failed : permitted c p s e = false ∨ effect auth s.ledger (operation c e) = none) :
    run x.file z c p auth s e = none ∧ commit x.file z c p auth s e = s := by
  have fail : settle c p auth s e = none := by
    rcases failed with h | h <;> simp [settle,h]
  rw [returned ok,commit,posted ok,fail]
  exact ⟨rfl,rfl⟩

theorem retirement (ok : CodeBridgeImage.Checked x)
    (allowed : permitted c p s e)
    (home : c.homeDomain (c.key e.route) = 0) {a : Fin n}
    (same : e.direction = .receive a (c.vault (c.key e.route))) :
    let t := commit x.file z c p auth s e
    run x.file z c p auth s e = some (t,none) ∧ t.ledger = s.ledger ∧
      t.locked (c.key e.route) + e.amount = s.locked (c.key e.route) ∧ t.consumed e.id = true := by
  have room : e.amount ≤ s.locked (c.key e.route) := by
    simp [permitted,same,home] at allowed
    exact allowed.2.2
  simp [commit,posted ok,returned ok,settle,allowed,operation,same,home,effect,
    record,result,Call.outgoing,Nat.sub_add_cancel room]

end SoraSwap.CodeBridgeCommit
