/- SPDX-License-Identifier: Apache-2.0 -/
import NativeBranchAttribution

/-! Read the wallet at a request boundary only when every compatible
partition gives the same gross amounts. A successful view discloses
the opening balance even when the report has no such field. -/
namespace SoraSwap.NativeBranchStatement
open NativeBranchStream (log flat Certificate)
open NativeBranchAttribution (firstPart)
open NativeScale (Layout Matches)
open NativeProgram (Store)
open NativeContinuity (Window)
open NativeShared (Limit)
open NativeCompact (Record)
open NativeEffects (trace)
open NativePhysicalTrace (relevant)
open PostedHistory (Policy posted Batch)
open SourceBatch (Inputs)
open SiteCandidates (forget Context)
open SignerTimeline (Population)
open MultiSigner (Step ledger)
open SiteJournal (payments)
open SourceReplay (requests)
open SourceStatement (actual project finish Statement)
open BranchPartition (Compatible)
open Ledger (Op Asset)
open Iroha (LedgerEvent)

variable {n : Nat} {p : Population} {d : Policy n} {window : Window n} {env : Inputs n}
    {s : Ledger.State n} {xs l r : List (Step p n)} {m : Layout n} {w z : Store}
    {out : Record} {limits : List (Limit n)} {tape code : List Nat}

def report (m : Layout n) (e : Context n) (ks : List RequestBook.Ticket)
    (events : List LedgerEvent) (i : Nat) (who : Fin n) (asset : Asset) (opening : Nat) :=
  BranchCuts.statement m.event e ks (events.filter relevant) i who asset opening

def Agrees (env : Inputs n) (s : Ledger.State n) (xs l : List (Step p n))
    (m : Layout n) (out : Record) (who : Fin n) (asset : Asset) :=
  ∀ hs, Compatible m.event (forget env) (requests s xs) (flat out) hs →
    project who asset (hs.take (requests s l).length).flatten = actual s l who asset

def view (env : Inputs n) (s : Ledger.State n) (xs l : List (Step p n))
    (m : Layout n) (out : Record) (who : Fin n) (asset : Asset) :=
  report m (forget env) (requests s xs) (log out) (requests s l).length who asset (s.balance asset who)

variable {who : Fin n} {asset : Asset} {value : Statement}

theorem exact (base : NativeBranchReplay.Result d window env s xs m w z out limits tape)
    (cut : xs = l ++ r) :
    view env s xs l m out who asset = some value ↔ Agrees env s xs l m out who asset ∧
      value = ⟨actual s l who asset,(ledger s l).balance asset who⟩ := by
  obtain ⟨le,same⟩ := firstPart base cut
  have ok := NativeBranchStream.compatible base
  have eq : project who asset (payments s l).flatten = actual s l who asset :=
    SiteStatement.posted _ _ _ _
  have done : finish (s.balance asset who) (actual s l who asset) =
      some ⟨actual s l who asset,(ledger s l).balance asset who⟩ := by
    rw [finish,← SourceStatement.equation]
    simp
  unfold view report
  rw [show (log out).filter relevant = flat out from rfl]
  rw [BranchCuts.statement_iff (NativeOperationOrder.event m) ok le,same,eq,done,
    Option.some.injEq,eq_comm (a := value)]
  rfl

theorem withheld (base : NativeBranchReplay.Result d window env s xs m w z out limits tape)
    (cut : xs = l ++ r) :
    view env s xs l m out who asset = none ↔
      ∃ hs, Compatible m.event (forget env) (requests s xs) (flat out) hs ∧
        project who asset (hs.take (requests s l).length).flatten ≠ actual s l who asset := by
  classical
  cases hit : view env s xs l m out who asset with
  | none =>
    have bad : ¬ Agrees env s xs l m out who asset := by
      intro agree
      have yes := (exact base cut).mpr ⟨agree,rfl⟩
      rw [hit] at yes; contradiction
    simpa [Agrees] using bad
  | some value =>
    have yes := ((exact base cut).mp hit).1
    simp only [reduceCtorEq,false_iff]
    rintro ⟨hs,matchAll,bad⟩
    exact bad (yes hs matchAll)

theorem determined (base : NativeBranchReplay.Result d window env s xs m w z out limits tape)
    (cut : xs = l ++ r) {j : Nat}
    (fixed : NativeBranchAttribution.offsets m (forget env) (requests s xs)
      (log out) (requests s l).length = [j]) :
    view env s xs l m out who asset =
      some ⟨actual s l who asset,(ledger s l).balance asset who⟩ := by
  apply (exact base cut).mpr
  refine ⟨?_,rfl⟩
  intro hs valid
  have initial := NativeBranchStream.compatible base
  have positions := (BranchCuts.forced.mp fixed).2.2
  have eq := BranchPartition.movements (NativeOperationOrder.event m) valid initial
  have common := (positions _ valid).trans (positions _ initial).symm
  rw [← BranchCuts.take,eq,common,BranchCuts.take,(firstPart base cut).2]
  exact SiteStatement.posted _ _ _ _

theorem disclosure {k : Nat} {q : Population} {a : Policy k} {u : Window k} {f : Inputs k}
    {t : Ledger.State k} {ys left right : List (Step q k)} {layout : Layout k}
    {before after : Store} {record : Record} {ls : List (Limit k)} {other : List Nat}
    {owner : Fin k} {token : Asset} {bill : Statement}
    (one : NativeBranchReplay.Result d window env s xs m w z out limits tape)
    (two : NativeBranchReplay.Result a u f t ys layout before after record ls other)
    (cut : xs = l ++ r) (part : ys = left ++ right)
    (opened : view env s xs l m out who asset = some value)
    (shown : view f t ys left layout record owner token = some bill) :
    value = bill ↔ s.balance asset who = t.balance token owner ∧
      actual s l who asset = actual t left owner token := by
  rw [((exact one cut).mp opened).2,((exact two part).mp shown).2,Statement.mk.injEq]
  have h := SourceStatement.equation s l who asset
  have g := SourceStatement.equation t left owner token
  constructor
  · rintro ⟨same,eq⟩
    rw [same,eq] at h
    exact ⟨by omega,same⟩
  rintro ⟨eq,same⟩
  rw [eq,same] at h
  exact ⟨same,by omega⟩

end SoraSwap.NativeBranchStatement

