/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ExportGate
import SoraSwap.LifeHistory

/-! Installation never inherits tables, original events or D7 rows
from the caller. State-range witnesses are separate private inputs.
An authenticated reader must sign only observations from one native
execution. This provenance condition is independent of signature math. -/
namespace SoraSwap.ExportProof
open StateRoot (Bytes)
open KeyedPages (Page)
open KeyedWorld (World)
open QuantityCoverage (Authority Evidence Authentic)
open PurposeContract (Data)
open ExportRecord (Record write)
open ExportGate (Policy Envelope Accepted)
open EventTree (Frame frames Bound)

structure Witness where
  funds : List Page
  definitions : List Page
  closingFunds : List Page
  closingDefinitions : List Page
  tokens : List Page
  closingTokens : List Page

def evidence (r : Record) (w : Witness) : Evidence :=
  ⟨⟨r.cut,r.transactions,EventTree.commit r.events,r.events,
    ⟨⟨⟨w.funds,r.tables.funds⟩,⟨w.definitions,r.tables.definitions⟩⟩,
     ⟨⟨w.closingFunds,r.tables.closingFunds⟩,⟨w.closingDefinitions,r.tables.closingDefinitions⟩⟩⟩⟩,
   r.entries,⟨⟨w.tokens,r.tables.tokens⟩,⟨w.closingTokens,r.tables.closingTokens⟩⟩⟩

variable {pop : SignerTimeline.Population} {n : Nat}

def install (c : Data pop n) (r : Record) (w : Witness) : Data pop n :=
  {c with e := evidence r w}

def Safe (r : Record) (w : Witness) (u v : World) :=
  KeyedReceipt.Anchored r.cut u v ∧
  KeyedPages.Safe r.cut.pin.schema u w.funds ∧ KeyedPages.Safe r.cut.pin.schema u w.definitions ∧
  KeyedPages.Safe r.cut.pin.schema v w.closingFunds ∧
  KeyedPages.Safe r.cut.pin.schema v w.closingDefinitions ∧
  KeyedPages.Safe r.cut.pin.schema u w.tokens ∧ KeyedPages.Safe r.cut.pin.schema v w.closingTokens

def equal : Frame → Frame → Bool
  | .original a,.original b => decide (a = b)
  | .pair a b,.pair c d => decide (a = c ∧ b = d)
  | _,_ => false

def binding (events : List Bytes) :=
  let fs := frames events
  fs.all fun x => fs.all fun y => !(x.digest == y.digest) || equal x y

theorem equal_iff (x y : Frame) : equal x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [equal]

theorem binding_iff (events : List Bytes) :
    binding events = true ↔ Bound (frames events) (frames events) := by
  simp only [binding,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne,
    equal_iff,Bound]
  constructor
  · intro ok x hx y hy eq
    exact (ok x hx y hy).resolve_left (fun bad => bad eq)
  · intro ok x hx y hy
    by_cases same : x.digest = y.digest
    · exact .inr (ok x hx y hy same)
    · exact .inl same

abbrev Observation := KeyedReceipt.Cut → LifeClock.Capture → ExportFields.Paths → Prop

structure Native (auth : Authority) (seen : Observation) (r : Record) : Prop where
  successes : KeyedCoverage.Authentic auth.parent.toAuthority r.cut r.transactions
  originals : auth.emitted r.cut r.events
  archive : auth.archive r.cut r.transactions r.entries
  linked : ∀ (i : Nat) (row : KeyedCoverage.Row) (y : QuantitySource.Entry),
    r.transactions.rows[i]? = some row → r.entries[i]? = some y →
      auth.owns r.cut i row.transaction.payload row.transaction.signature y
  observed : seen r.cut r.clock r.paths

/-- A dedicated reader key and faithful acquisition. Signatures alone
do not establish finality, reader integrity or observation freshness. -/
structure Issuer (auth : Authority) (seen : Observation) (key : SigningBoundary.Seed)
    (delivery : Envelope) where
  issued : Envelope → Prop
  custody : EdDelivery.Evidence key delivery.wire delivery.signature → issued delivery
  faithful : ∀ item, issued item → ∃ r, write r = item.wire ∧ Native auth seen r

variable {p : Policy} {e : Envelope} {r : Record} {w : Witness} {auth : Authority}
  {seen : Observation} {u v : World}

theorem acquired (issuer : Issuer auth seen p.key e) (pass : Accepted p e r) :
    Native auth seen r := by
  obtain ⟨other,bytes,origin⟩ := issuer.faithful _ (issuer.custody pass.signed)
  rwa [ExportRecord.unique.mp (pass.bytes.trans bytes.symm)]

theorem authentic (issuer : Issuer auth seen p.key e) (pass : Accepted p e r)
    (pages : Safe r w u v) (events : binding r.events = true) :
    Authentic auth (evidence r w) r.events u v := by
  obtain ⟨anchor,a,b,c,d,f,g⟩ := pages
  have native := acquired issuer pass
  exact ⟨⟨native.successes,native.originals,rfl,(binding_iff _).mp events,
    anchor,⟨a,b⟩,c,d⟩,native.archive,native.linked,f,g⟩

theorem replaced (c : Data pop n) (other : Evidence) :
    install {c with e := other} r w = install c r w :=
  rfl

theorem contents (r : Record) (w : Witness) :
    (evidence r w).cut = r.cut ∧ (evidence r w).transactions = r.transactions ∧
    (evidence r w).originals = r.events ∧ (evidence r w).source = r.entries ∧
    (evidence r w).tables.initial.cash.cells = r.tables.funds ∧
    (evidence r w).tables.initial.assets.cells = r.tables.definitions ∧
    (evidence r w).tables.final.cash.cells = r.tables.closingFunds ∧
    (evidence r w).tables.final.assets.cells = r.tables.closingDefinitions ∧
    (evidence r w).tokens.initial.cells = r.tables.tokens ∧
    (evidence r w).tokens.final.cells = r.tables.closingTokens := by
  repeat' first | constructor | rfl

end SoraSwap.ExportProof
