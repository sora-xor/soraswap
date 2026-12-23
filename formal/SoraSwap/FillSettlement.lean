/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FillPayments

/-! Instantiate the compiled payment trace at arbitrary ledger values. -/
namespace SoraSwap.FillPayments

structure Parties (n : Nat) where
  base : Ledger.Asset
  quote : Ledger.Asset
  trader : Fin n
  vault : Fin n
  recipient : Fin n

variable {n : Nat}

def Parties.source (p : Parties n) (b : Bool) := if b then p.base else p.quote
def Parties.destination (p : Parties n) (b : Bool) := if b then p.quote else p.base

def inputs (p : Parties n) (b : Bool) (used paid : Nat) : Conditions :=
  ⟨b,decide (0 < used),decide (0 < paid),decide (p.vault = p.trader),decide (p.vault = p.recipient)⟩

def account (p : Parties n) : Input → Option (Fin n)
  | .trader => some p.trader
  | .vault => some p.vault
  | .recipient => some p.recipient
  | _ => none

def operation (p : Parties n) (used paid : Nat) (l : Leg) : Option (Ledger.Op n) := do
  let src ← account p l.src
  let dst ← account p l.dst
  let id ← match l.asset with
    | .base => some p.base
    | .quote => some p.quote
    | _ => none
  let units ← match l.units with
    | .used => some used
    | .paid => some paid
    | _ => none
  return ⟨id,.transfer src dst units⟩

/-- A refusal discards even a prefix that contains a proposed payment. -/
def proposal (p : Parties n) (b : Bool) (used paid : Nat) : Option (Nat × List (Ledger.Op n)) := do
  let .returned legs .paid ← run (inputs p b used paid) program initial 256 | none
  return (paid,← legs.mapM (operation p used paid))

def settle (p : Parties n) (b : Bool) (used paid : Nat)
    (auth : Ledger.Admit n) (s : Ledger.State n) : Ledger.State n :=
  match proposal p b used paid with
  | none => s
  | some (_,ops) => Ledger.commit auth s ops

variable {p : Parties n} {b : Bool} {used paid : Nat}

theorem legs (p : Parties n) (b : Bool) (charge : 0 < used) (out : 0 < paid) :
    proposal p b used paid =
      if p.vault = p.trader ∨ p.vault = p.recipient then none else
      some (paid,IndexedSwap.transfers (p.source b) (p.destination b)
        p.trader p.vault p.recipient used paid) := by
  unfold proposal
  rw [trace]
  by_cases a : p.vault = p.trader
  · simp [inputs,expected,charge,out,a]
  · by_cases d : p.vault = p.recipient
    · have ne : p.recipient ≠ p.trader := d ▸ a
      simp [inputs,expected,charge,out,d,ne]
    · cases b <;> simp [inputs,expected,charge,out,a,d,operation,account,inputLeg,outputLeg,
        IndexedSwap.transfers,Parties.source,Parties.destination]

theorem second_refusal (p : Parties n) (b : Bool) (charge : 0 < used) (out : 0 < paid)
    (first : p.vault ≠ p.trader) (bad : p.vault = p.recipient)
    (auth : Ledger.Admit n) (s : Ledger.State n) :
    run (inputs p b used paid) program initial 256 = some (.refused [inputLeg b]) ∧
    settle p b used paid auth s = s := by
  rw [trace]
  constructor
  · have ne : p.recipient ≠ p.trader := bad ▸ first
    simp [expected,inputs,charge,out,bad,ne]
  · unfold settle
    rw [legs p b charge out,ite_eq_left (Or.inr bad)]

theorem denied (p : Parties n) (b : Bool) (charge : 0 < used) (out : 0 < paid)
    {auth : Ledger.Admit n} {s : Ledger.State n}
    (fail : Ledger.run auth s (IndexedSwap.transfers (p.source b) (p.destination b)
      p.trader p.vault p.recipient used paid) = none) :
    settle p b used paid auth s = s := by
  unfold settle
  rw [legs p b charge out]
  by_cases accounts : p.vault = p.trader ∨ p.vault = p.recipient
  · rw [ite_eq_left accounts]
  · rw [ite_eq_right accounts]
    simp [Ledger.commit,fail]

open SwapExecution (Pool Report execute deposits withdrawals fees)

/-- Given the plan at the loop exit, a successful interpretation and
    atomic admission reconcile with the directed reserve and fee changes.
    Any unrelated asset and every total supply remain unchanged. -/
theorem settlement {pool : Pool} {amount low : Nat} {full : Bool}
    {s t : Ledger.State n} {auth : Ledger.Admit n} {ops : List (Ledger.Op n)}
    (valid : BinIndex.Valid pool.ids pool.active pool.step)
    (plan : execute pool amount low full = some (used,paid))
    (different : p.base ≠ p.quote)
    (queued : proposal p pool.cfg.baseInput used paid = some (paid,ops))
    (commit : Ledger.run auth s ops = some t) :
    let src := p.source pool.cfg.baseInput
    let dst := p.destination pool.cfg.baseInput
    settle p pool.cfg.baseInput used paid auth s = t ∧
    Report pool amount low used paid full ∧
    t.balance src p.trader + used = s.balance src p.trader ∧
    t.balance src p.vault = s.balance src p.vault + (deposits pool amount + fees pool amount) ∧
    t.balance dst p.vault + withdrawals pool amount = s.balance dst p.vault ∧
    t.balance dst p.recipient = s.balance dst p.recipient + paid ∧
    (∀ a, t.supply a = s.supply a) ∧
    ∀ a, a ≠ src → a ≠ dst → t.balance a = s.balance a := by
  dsimp only
  constructor
  · unfold settle
    rw [queued]
    simp [Ledger.commit,commit]
  have proof := SwapExecution.execution valid plan
  have distinct : p.source pool.cfg.baseInput ≠ p.destination pool.cfg.baseInput := by
    cases pool.cfg.baseInput <;> simp [Parties.source,Parties.destination,different,Ne.symm different]
  rw [legs p _ proof.debit.1 proof.output.1] at queued
  split at queued
  · contradiction
  · rename_i owners
    have guards := not_or.mp owners
    cases queued
    exact SwapExecution.settlement valid plan distinct guards.1 guards.2 commit

end SoraSwap.FillPayments
