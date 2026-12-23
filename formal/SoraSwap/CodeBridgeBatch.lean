/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBridgeCommit
import SoraSwap.CodeBridgeHistory

/-! An attempted delivery can change the host controls, admission and
representation of defaults. Only successful calls enter the receipt list. -/
namespace SoraSwap.CodeBridgeBatch
open CodePolicy (Loaded)
open CodeBridgeSelect (Encoding)
open CodeBridgeHistory (Attempt packets sent sequence extra)
open CodeBridgeCommit (execute)
open Settlement (Registry Controls State Call localFlow foreignFlow)
open BridgeCustody (Group Protected allocated)
open Ledger (Admit Asset Backed)

variable {n : Nat}

def run (file : CodeImage.File) (c : Registry n) :
    State n → List (Encoding × Attempt n) → State n × List (Call n)
  | s,[] => (s,[])
  | s,(z,a) :: xs =>
    match execute file z c a.controls a.auth s a.call with
    | none => run file c s xs
    | some t =>
      let rest := run file c t xs
      (rest.1,a.call :: rest.2)

variable {g : Loaded} {c : Registry n} {s : State n} {xs : List (Encoding × Attempt n)}
  {e f : Call n}

theorem history (ok : CodeBridgeImage.Checked g) :
    run g.file c s xs = CodeBridgeHistory.run c s (xs.map Prod.snd) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨z,a⟩
    rw [run,List.map_cons,CodeBridgeHistory.run,CodeBridgeCommit.posted ok]
    simp only [ih]
    rfl

theorem summary (ok : CodeBridgeImage.Checked g) (backed : Backed s.ledger)
    (k : Nat) (coin : Asset) (who : Fin n) :
    let t := (run g.file c s xs).1
    let calls := (run g.file c s xs).2
    let ops := packets c calls
    Backed t.ledger ∧
    t.locked k + (calls.map (localFlow c k false)).sum =
      s.locked k + (calls.map (localFlow c k true)).sum ∧
    t.ledger.supply coin + (calls.map (foreignFlow c coin true)).sum =
      s.ledger.supply coin + (calls.map (foreignFlow c coin false)).sum ∧
    t.ledger.balance coin who + Accounting.sumFor coin (Ledger.debit who) ops =
      s.ledger.balance coin who + Accounting.sumFor coin (Ledger.credit who) ops := by
  rw [history ok]
  exact CodeBridgeHistory.summary c s _ backed k coin who

theorem numbered (ok : CodeBridgeImage.Checked g) (r : Nat) :
    let t := (run g.file c s xs).1
    let es := (run g.file c s xs).2
    (es.map fun a => (a.outgoing,a.id)).Nodup ∧
    t.nextNonce r = s.nextNonce r + sequence r es ∧
    ((sent r es).map fun i => (t.outbound i).map (·.nonce)) =
      (List.range' (s.nextNonce r) (sequence r es)).map some := by
  rw [history ok]
  have h := CodeBridgeHistory.accepted c s (xs.map Prod.snd)
  exact ⟨CodeBridgeHistory.unique c s _,CodeBridgeHistory.nonce h r,
    CodeBridgeHistory.numbered h r⟩

theorem noReplay (ok : CodeBridgeImage.Checked g) (mem : e ∈ (run g.file c s xs).2)
    (same : f.id = e.id) (dir : f.outgoing = e.outgoing) (p : Controls n) (auth : Admit n)
    (z : Encoding) :
    execute g.file z c p auth (run g.file c s xs).1 f = none := by
  rw [history ok] at mem ⊢
  rw [CodeBridgeCommit.posted ok]
  exact CodeBridgeHistory.noReplay mem same dir p auth

theorem vault (ok : CodeBridgeImage.Checked g) {coin : Asset} {wallet : Fin n}
    {keys : List Nat} (group : Group c coin wallet keys)
    (protect : ∀ a ∈ (run g.file c s xs).2, Protected c coin wallet keys a) :
    let t := (run g.file c s xs).1
    let es := (run g.file c s xs).2
    allocated keys t + s.ledger.balance coin wallet + (es.map (extra c coin wallet)).sum =
      allocated keys s + t.ledger.balance coin wallet := by
  rw [history ok] at protect ⊢
  exact CodeBridgeHistory.vault (CodeBridgeHistory.accepted c s _) group protect

end SoraSwap.CodeBridgeBatch
