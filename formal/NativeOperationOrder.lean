/- SPDX-License-Identifier: Apache-2.0 -/
import NativeOperationAmounts

/-! A fixed native layout identifies each operation without ambiguity.
The retained events determine the ordered principal operations and
the closing ledger, even if admissions and invocation boundaries differ. -/
namespace SoraSwap.NativeOperationOrder
open EdPublic (derive)
open PrivateHistory (Observation)
open NativeSeries (Settings Block Runs steps)
open NativePortfolio (Plan)
open NativePortfolioProof (events)
open NativeCompact (Record)
open NativeProgram (Store)
open NativePhysicalTrace (relevant)
open NativePrivateHistory (Linked)
open SignerTimeline (Population)
open MultiSigner (Step)
open AssetAccess (Entry)
open AssetPath (Rule)
open Iroha (LedgerEvent)

open NativePrivateRelease (Inspection)
open InlineEnrollment (Provided)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {d : Settings n} {bs : List (Block p n)}
  {s : Ledger.State n} {w z : Store} {os : List Record}
  {plans : List (Plan n)} {xs : List (Observation p)}
  {pre post : List LedgerEvent} {e : LedgerEvent}
  {a : Inspection}

open NativeOperationAmounts (Order)
open NativeScale (Layout)
open PostedLeg (log)
open MultiSigner (ledger)
open Ledger (Op)

theorem event (m : Layout n) (x y : Op n) : m.event x = m.event y ↔ x = y := by
  obtain ⟨a,op⟩ := x
  obtain ⟨b,other⟩ := y
  cases op <;> cases other <;> simp [Layout.event] <;> grind

theorem word (m : Layout n) (left right : List (Op n)) :
    left.map m.event = right.map m.event ↔ left = right := by
  refine ⟨?_,congrArg (List.map m.event)⟩
  induction left generalizing right with
  | nil => cases right <;> simp
  | cons x left ih =>
    cases right with
    | nil => simp
    | cons y right =>
      intro eq
      obtain ⟨h,rest⟩ := List.cons.inj eq
      rw [(event _ x y).mp h,ih right rest]

/-- Once the application ledgers at a call cut and the neighbouring
    calls are fixed, the compact record determines the exact list of
    operations in between. This also excludes a reordered payment that would
    give the same closing balances. -/
theorem unique {m : Layout n} {o : Record} {t : Ledger.State n}
    {l r : List (Step p n)} {ops : List (Op n)}
    (ok : NativeDelegatedPost.Located m o s t l r ops) (other : List (Op n)) :
    NativeDelegatedPost.Located m o s t l r other ↔ other = ops := by
  constructor
  · intro alternative
    exact (word m other ops).mp
      (List.append_cancel_left (List.append_cancel_right (alternative.symm.trans ok)))
  · rintro rfl
    exact ok

theorem recorded (report : NativeRequest.Report entries table fs d plans s w bs z os xs a) :
    Order d s bs os ∧ ∀ c, NativeFundingReport.Balances d.layout w z os c := by
  have signedOK := report.payment.signed.payment.signed
  obtain ⟨wallet,mem⟩ := List.exists_mem_of_ne_nil plans
    signedOK.payment.history.credentials.portfolio.nonempty
  have audit := signedOK.audits wallet mem
  obtain ⟨_,series⟩ := audit.series
  refine ⟨?_,audit.every⟩
  unfold Order events
  rw [series.assembled.shape]
  exact series.assembled.order

theorem locate (order : Order d s bs os) {i : Nat} {entry : Entry} {op : Op n}
    (row : (log s (steps bs))[i]? = some (entry,op)) :
    ∃ pre post, RetainedEvent.At relevant (events os) i pre (d.layout.event op) post := by
  rw [← RetainedEvent.locate,order,NativeScale.events,List.getElem?_map,List.getElem?_map,row]
  rfl

theorem reflect (order : Order d s bs os) {i : Nat} {op : Op n} :
    (∃ pre post, RetainedEvent.At relevant (events os) i pre (d.layout.event op) post) ↔
    ∃ entry, (log s (steps bs))[i]? = some (entry,op) := by
  refine ⟨?_,fun ⟨_,hit⟩ => locate order hit⟩
  rw [← RetainedEvent.locate,order,NativeScale.events,List.getElem?_map,List.getElem?_map]
  intro hit
  obtain ⟨_,map,eq⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨⟨entry,coin⟩,seen,rfl⟩ := Option.map_eq_some_iff.mp map
  have same : coin = op := (event _ _ _).mp eq
  exact ⟨entry,by rw [← same]; exact seen⟩

theorem unchanged {q : Population} {cs : List (Block q n)} {other : List Record}
    (one : Order d s bs os) (two : Order d s cs other) :
    (events os).filter relevant = (events other).filter relevant ↔
    (log s (steps bs)).map Prod.snd = (log s (steps cs)).map Prod.snd := by
  rw [one,two,NativeScale.events,NativeScale.events]
  exact word d.layout _ _

theorem deterministic {q : Population} {cs : List (Block q n)} {other : List Record}
    (one : Order d s bs os) (two : Order d s cs other)
    (same : (events os).filter relevant = (events other).filter relevant) :
    ledger s (steps bs) = ledger s (steps cs) :=
  AssetReplay.deterministic ((unchanged one two).mp same)

end SoraSwap.NativeOperationOrder
