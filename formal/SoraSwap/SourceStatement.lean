/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SourcePrivate

/-!
A statement discloses the gross amounts for one wallet and asset and its
closing balance. Each private computation produces two naturals. Neither
the input tickets nor the list of intermediate figures is a public result.
-/
namespace SoraSwap.SourceStatement
open SourcePrivate (View collect Exact)
open SourceReplay (requests)
open SourceScope (Keys)
open MultiSigner (Step ledger invocations)
open PostedHistory (Batch posted)
open Ledger (State Asset debit credit)
open SignerTimeline (Population)
open AssetHistory (journal total)
open Accounting (sumFor)

structure Totals where
  paid : Nat
  received : Nat
  deriving DecidableEq

structure Statement where
  gross : Totals
  closing : Nat
  deriving DecidableEq

variable {n m : Nat} {p q : Population} {s : State n} {t : State m}
  {xs : List (Step p n)} {ys : List (Step q m)} {v : View n} {u : View m}
  {ks : Keys} {bs : List (Batch n)}

def project (w : Fin n) (a : Asset) (ops : List (Ledger.Op n)) : Totals :=
  ⟨sumFor a (debit w) ops,sumFor a (credit w) ops⟩

def one (v : View n) (w : Fin n) (a : Asset) (k : RequestBook.Ticket) :=
  (SourceAudit.calculate (v k) k).map (fun b => project w a b.ops)

def fold (v : View n) (w : Fin n) (a : Asset) : Keys → Option Totals
  | [] => some ⟨0,0⟩
  | k :: rest => do
    let x ← one v w a k
    let y ← fold v w a rest
    return ⟨x.paid + y.paid,x.received + y.received⟩

def finish (opening : Nat) (x : Totals) : Option Statement :=
  if x.paid ≤ opening + x.received then some ⟨x,opening + x.received - x.paid⟩ else none

def report (v : View n) (w : Fin n) (a : Asset) (opening : Nat) (ks : Keys) :=
  (fold v w a ks).bind (finish opening)

theorem missing {k : RequestBook.Ticket} (hit : k ∈ ks)
    (failed : SourceAudit.calculate (v k) k = none) (w : Fin n) (a : Asset) (opening : Nat) :
    report v w a opening ks = none := by
  suffices fold v w a ks = none by rw [report,this]; rfl
  induction ks with
  | nil => contradiction
  | cons x rest ih =>
    rcases List.mem_cons.mp hit with eq|later
    · subst x; simp [fold,one,failed]
    simp [fold,ih later]

theorem aggregate (ok : collect v ks = some bs) (w : Fin n) (a : Asset) :
    fold v w a ks = some (project w a (bs.flatMap Batch.ops)) := by
  unfold collect at ok
  induction ks generalizing bs with
  | nil => cases ok; rfl
  | cons k rest ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨b,first,left⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,later,eq⟩ := Option.bind_eq_some_iff.mp left
    cases eq
    simp [fold,one,first,ih later,project,sumFor,List.flatMap_cons,List.sum_append]

def actual (s : State n) (xs : List (Step p n)) (w : Fin n) (a : Asset) : Totals :=
  let j := journal s (invocations xs)
  ⟨total a (debit w) j,total a (credit w) j⟩

def statement (v : View n) (s : State n) (xs : List (Step p n)) (w : Fin n) (a : Asset) :=
  report v w a (s.balance a w) (requests s xs)

theorem equation (s : State n) (xs : List (Step p n)) (w : Fin n) (a : Asset) :
    (ledger s xs).balance a w + (actual s xs w a).paid =
      s.balance a w + (actual s xs w a).received :=
  (AssetHistory.history s (invocations xs) a).wallets w

theorem exact (ok : Exact v s xs) (w : Fin n) (a : Asset) :
    statement v s xs w a = some ⟨actual s xs w a,(ledger s xs).balance a w⟩ := by
  have complete : fold v w a (requests s xs) = some (actual s xs w a) := by
    rw [aggregate ok.batches,SourceReplay.projection]
    simp [actual,project,sumFor,total,Function.comp_def]
  rw [statement,report,complete,Option.bind_some,finish,← equation]
  simp

theorem postedSummary (ok : Exact v s xs) (w : Fin n) (a : Asset) :
    statement v s xs w a =
      finish (s.balance a w) (project w a ((posted s xs).flatMap Batch.ops)) := by
  rw [statement,report,aggregate ok.batches,Option.bind_some]

/-- This also characterizes exactly what is disclosed about the opening
    balance, even though the output has no opening field. -/
theorem disclosure (left : Exact v s xs) (right : Exact u t ys) (w : Fin n) (z : Fin m)
    (a b : Asset) :
    statement v s xs w a = statement u t ys z b ↔
      s.balance a w = t.balance b z ∧ actual s xs w a = actual t ys z b := by
  rw [exact left,exact right,Option.some.injEq,Statement.mk.injEq]
  have h := equation s xs w a
  have g := equation t ys z b
  constructor
  · rintro ⟨same,eq⟩
    rw [same,eq] at h
    exact ⟨by omega,same⟩
  rintro ⟨eq,same⟩
  rw [eq,same] at h
  exact ⟨same,by omega⟩

end SoraSwap.SourceStatement
