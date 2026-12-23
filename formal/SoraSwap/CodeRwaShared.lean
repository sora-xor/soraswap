/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaCommit
import SoraSwap.CodeRwaHistory

/-!
Execute all six writers against one directory and one custody ledger.
Issue changes the controller, configuration and initial outstanding
shares. No asset packet is admissible during issue.
-/
namespace SoraSwap.CodeRwaShared
open CodePolicy (Loaded)
open CodeRwaMachine (Result Path interpret)
open CodeRwaSelect (Encoding Accurate)
open CodeRwaDecode (packets writes)
open CodeRwaDirectory (Directory view config install target Market Valid Protected)
open Redemption (Action)
open Ledger (Asset)

variable {n m v : Nat}

def initRow (d : Directory n m v) (k : Fin v) (a : Fin n)
    (share nav tick price total : Nat) (r : Result) : Option (Directory n m v) := do
  guard (r.final = .returned (.raw 0) ∧ packets r.log = [])
  match writes r.log with
  | [(.key 2 (.encoded 1 .market),.encoded 3 .authority),
     (.key 24 (.encoded 1 .market),.encoded 15 .share),
     (.key 25 (.encoded 1 .market),.encoded 15 .nav),
     (.key 26 (.encoded 1 .market),.encoded 27 .price),
     (.key 28 (.encoded 1 .market),.encoded 17 .total),
     (.key 18 (.encoded 1 .market),.encoded 17 (.lit 23)),
     (.key 29 (.encoded 1 .market),.encoded 11 (.lit 12))] =>
    let w : Market n := ⟨a,share,nav,tick,price,total,0,1,7200⟩
    return {d with markets := fun j => if j = k then some w else d.markets j}
  | _ => none

def issue (f : CodeImage.File) (d : Directory n m v) (k : Fin v) (a : Fin n)
    (share nav tick price total : Nat) :=
  (interpret f (CodeRwaSelect.issue (d.markets k).isSome price total)).bind
    (initRow d k a share nav tick price total)

def layout (z : Encoding) (d : Directory n m v) (k : Fin v) (op : Action m) :=
  CodeRwaSelect.Plain op ∧
    ∀ w, d.markets (target d k op) = some w → Accurate z (config d w) (view d w)

def missing (d : Directory n m v) : Action m → Path
  | .report .. => .report .missing
  | .window _ => .window .missing
  | .request .. => .request .missing
  | .settle i => if (d.rows i).isNone then .settle .missing else .settle .noMarket
  | .cancel _ => .cancel .missing

def trace (g : CodeImage.File) (z : Encoding) (d : Directory n m v)
    (k : Fin v) (a : Fin n) (slot : Nat) (op : Action m) : Option Result :=
  match d.markets (target d k op) with
  | none => interpret g (missing d op)
  | some w => interpret g (CodeRwaSelect.select z (config d w) (view d w) a slot op)

def execute (g : CodeImage.File) (z : Encoding) (auth : Ledger.Admit n)
    (d : Directory n m v) (k : Fin v) (a : Fin n) (slot : Nat) (op : Action m) :
    Option (Directory n m v) := do
  let j := target d k op
  let w ← d.markets j
  let s ← CodeRwaCommit.execute g z (config d w) auth (view d w) a slot op
  return install d j w op s

def commit (g : CodeImage.File) (z : Encoding) (auth : Ledger.Admit n)
    (d : Directory n m v) (k : Fin v) (a : Fin n) (slot : Nat) (op : Action m) :=
  (execute g z auth d k a slot op).getD d

variable {x : Loaded} {z : Encoding} {d f : Directory n m v} {auth : Ledger.Admit n}
  {k : Fin v} {a : Fin n} {slot : Nat} {op : Action m}
  {share nav : Asset} {tick price total : Nat}

theorem issued (ok : CodeRwaImage.Checked x) :
    issue x.file d k a share nav tick price total =
      CodeRwaDirectory.issue d k a share nav tick price total := by
  rw [issue,CodeRwaTrace.image ok,Option.bind_some]
  simp only [CodeRwaSelect.issue,CodeRwaDirectory.issue]
  cases d.markets k <;> simp only [Option.isSome_some,Option.isSome_none,Option.isNone_some,
    Option.isNone_none,Bool.false_eq_true,true_and,false_and,↓reduceIte]
  all_goals repeat' first | rfl | split | omega

theorem fresh (ok : CodeRwaImage.Checked x) (valid : Valid d)
    (added : issue x.file d k a share nav tick price total = some f) :
    Valid f ∧ d.markets k = none ∧ 0 < price ∧ 0 < total ∧
    f.markets k = some ⟨a,share,nav,tick,price,total,0,1,7200⟩ ∧
    f.ledger = d.ledger ∧ f.custody = d.custody ∧ f.rows = d.rows ∧
    ∀ j, j ≠ k → f.markets j = d.markets j := by
  rw [issued ok] at added
  exact ⟨CodeRwaDirectory.issue_valid valid added,CodeRwaDirectory.issued added⟩

theorem posted (ok : CodeRwaImage.Checked x) (fits : layout z d k op) :
    execute x.file z auth d k a slot op = CodeRwaDirectory.execute auth d k a slot op := by
  unfold execute CodeRwaDirectory.execute
  dsimp only
  cases hit : d.markets (target d k op) with
  | none => rfl
  | some w =>
    simp only [Option.bind_eq_bind,Option.bind_some,CodeRwaCommit.posted ok fits.1 (fits.2 _ hit)]

theorem committed (ok : CodeRwaImage.Checked x) (fits : layout z d k op) :
    commit x.file z auth d k a slot op = CodeRwaDirectory.commit auth d k a slot op := by
  rw [commit,posted ok fits,CodeRwaDirectory.commit]

theorem accounted (ok : CodeRwaImage.Checked x) (fits : layout z d k op)
    (valid : Valid d) (safe : Protected d k a op) :
    Valid (commit x.file z auth d k a slot op) := by
  rw [committed ok fits]
  exact CodeRwaDirectory.accounted valid safe _ _

theorem absent (ok : CodeRwaImage.Checked x) (miss : d.markets (target d k op) = none) :
    execute x.file z auth d k a slot op = none ∧
    ∃ r code, trace x.file z d k a slot op = some r ∧ r.final = .aborted 4 code ∧
      packets r.log = [] ∧ writes r.log = [] := by
  constructor
  · simp [execute,miss]
  simp only [trace,miss,CodeRwaTrace.image ok]
  cases op <;> simp only [missing] <;> (try split) <;> exact ⟨_,_,rfl,rfl,rfl,rfl⟩

end SoraSwap.CodeRwaShared
