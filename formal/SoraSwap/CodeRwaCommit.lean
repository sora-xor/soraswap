/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaBatch

/-! The ledger and the state writes commit together. In particular,
the return cell is observed only on successful settlement. -/
namespace SoraSwap.CodeRwaCommit
open CodeRwaSelect (Encoding Accurate Plain)
open CodeRwaDecode (post)
open CodeRwaBatch (preview expected proposed)
open CodeRwaPost (openTicket redeem refund)
open CodePolicy (Loaded)
open Redemption (Action Config State Ticket)
open Redemption.Projection (quote)

variable {n m : Nat}

def run (f : CodeImage.File) (z : Encoding) (c : Config n) (auth : Ledger.Admit n)
    (s : State n m) (a : Fin n) (slot : Nat) (op : Action m) :
    Option (State n m × Option Nat) := do
  let p ← preview f z c s a slot op
  let out ← post auth s p
  return (out,p.result)

def execute (f : CodeImage.File) (z : Encoding) (c : Config n) (auth : Ledger.Admit n)
    (s : State n m) (a : Fin n) (slot : Nat) (op : Action m) :=
  (run f z c auth s a slot op).map Prod.fst

def commit (f : CodeImage.File) (z : Encoding) (c : Config n) (auth : Ledger.Admit n)
    (s : State n m) (a : Fin n) (slot : Nat) (op : Action m) :=
  (execute f z c auth s a slot op).getD s

def result (s : State n m) : Action m → Option Nat
  | .settle id => (s.ticket id).map (·.payout)
  | _ => none

variable {x : Loaded} {z : Encoding} {c : Config n} {s t : State n m}
  {auth : Ledger.Admit n} {a : Fin n} {slot : Nat} {op : Action m}

theorem returned (ok : CodeRwaImage.Checked x) (plain : Plain op) (layout : Accurate z c s) :
    run x.file z c auth s a slot op =
      (Redemption.Projection.execute c auth s a slot op).map (fun out => (out,result s op)) := by
  rw [run,proposed ok layout]
  cases op with
  | report p q h | window h =>
    simp only [expected,Redemption.Projection.execute]
    split <;> rfl
  | request i q low =>
    subst plain
    simp only [expected,Redemption.Projection.execute,ge_iff_le,Nat.zero_le,and_true]
    split
    · cases paid : Ledger.step auth s.ledger ⟨c.share,.transfer a c.custody q⟩ <;>
        simp [post,openTicket,Ledger.run,paid,result]
    · rfl
  | cancel i =>
    cases found : s.ticket i with
    | none => simp [expected,Redemption.Projection.execute,found]
    | some r =>
      simp only [expected,Redemption.Projection.execute,found,Option.bind_some]
      split
      · cases paid : Ledger.step auth s.ledger ⟨c.share,.transfer c.custody r.owner r.shares⟩ <;>
          simp [post,refund,Ledger.run,paid,result]
      · rfl
  | settle i =>
    cases found : s.ticket i with
    | none => simp [expected,Redemption.Projection.execute,found]
    | some r =>
      simp only [expected,Redemption.Projection.execute,found,Option.bind_some]
      split
      · cases paid : Ledger.run auth s.ledger [⟨c.nav,.transfer a r.owner r.payout⟩,
          ⟨c.share,.transfer c.custody a r.shares⟩] <;> simp [post,redeem,paid,result,found]
      · rfl

theorem posted (ok : CodeRwaImage.Checked x) (plain : Plain op) (layout : Accurate z c s) :
    execute x.file z c auth s a slot op = Redemption.Projection.execute c auth s a slot op := by
  rw [execute,returned ok plain layout]
  cases Redemption.Projection.execute c auth s a slot op <;> rfl

theorem applied (ok : CodeRwaImage.Checked x) (plain : Plain op) (layout : Accurate z c s)
    (paid : execute x.file z c auth s a slot op = some t) :
    ∃ p, preview x.file z c s a slot op = some p ∧ p.ops = RedemptionPosted.payments c s a op ∧
      Ledger.run auth s.ledger p.ops = some t.ledger ∧ p.result = result s op := by
  rw [execute] at paid
  obtain ⟨⟨out,v⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp paid
  have value : v = result s op := by
    rw [returned ok plain layout] at hit
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp hit
    exact (Prod.mk.inj eq).2.symm
  obtain ⟨p,pre,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨u,h,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨_,ran,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨p,pre,CodeRwaBatch.payments ok layout pre,ran,value⟩

theorem invariant (ok : CodeRwaImage.Checked x) (plain : Plain op) (layout : Accurate z c s)
    (prior : Redemption.Covered c s) (safe : Redemption.Separate c a op) :
    Redemption.Covered c (commit x.file z c auth s a slot op) := by
  rw [commit,posted ok plain layout]
  cases hit : Redemption.Projection.execute c auth s a slot op with
  | none => exact prior
  | some u => exact Redemption.preserves prior hit safe

theorem rollback {id : Fin m} {r : Ticket n} {mid : Ledger.State n}
    (ok : CodeRwaImage.Checked x) (layout : Accurate z c s) (found : s.ticket id = some r)
    (paid : Ledger.step auth s.ledger ⟨c.nav,.transfer a r.owner r.payout⟩ = some mid)
    (denied : Ledger.step auth mid ⟨c.share,.transfer c.custody a r.shares⟩ = none) (slot : Nat) :
    run x.file z c auth s a slot (.settle id) = none ∧
    commit x.file z c auth s a slot (.settle id) = s ∧
    Ledger.commit auth s.ledger (RedemptionPosted.payments c s a (.settle id)) = s.ledger := by
  obtain ⟨stop,restore⟩ := Redemption.rollback (slot := slot) found paid denied
  rw [returned (op := .settle id) ok trivial layout,commit,
    posted (op := .settle id) ok trivial layout,stop,RedemptionPosted.payments,found]
  exact ⟨rfl,rfl,restore⟩

end SoraSwap.CodeRwaCommit
