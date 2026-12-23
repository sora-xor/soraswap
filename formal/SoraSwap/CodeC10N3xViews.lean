/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Slices
import SoraSwap.CodeC10N3xHistory

/-!
Join selected publication and argument bytes of an N3x history. The same
byte selection is predicted for both runs from their public inputs. Each
credential set is checked independently against its own capture.
-/
namespace SoraSwap.CodeC10N3xViews
open CodeC10N3xChecks (Certified)
open CodeC10N3xDisclosure (Pair History combine)
open CodeC10N3xHistory (Ready Call run)
open CodeC10N3xLocality (Visible Opening Parallel SameOutcome log Protection)
open CodeC10N3xJournal (Snapshot Result)
open CodeC10Policy (Loaded)
open CodeC10Slices (Slice select captured approve Safe)
open CodeQuoteEval (Scales)
open CodePublicFrame (Names)
open SigningFiles (Bytes)
open N3xExecution.Projection (Config)

structure Capture extends Protection where
  reads : List (Bool × Bytes)

variable {n : Nat} {c : Config n} {sc sc' : Nat → Option Nat} {x : Loaded}
  {s t : Snapshot n} {xs ys : List (Call n)} {v : LedgerLocality.View n}
  {names : Names n} {scope : String} {order : List Slice} {one two : Capture}

def Approved (d : Capture) (names : Names n) (scope : String) (order : List Slice)
    (out : Result n) :=
  approve d.codec d.keys d.events d.idle d.texts (log names scope out) order d.reads = true

def Protected (d : Capture) (raw : Bytes) :=
  Safe d.codec d.events d.idle d.texts raw

theorem recorded (ok : Certified x) (prec : Scales c sc) (ready : Ready x.file c sc s xs)
    (accepted : Approved one names scope order (run x.file c s xs)) :
    let ps := log names scope (run x.file c s xs)
    ∃ records : List (Option Pair), History x ps records ∧
      (records.mapM combine).bind (fun qs => select qs order) = some (captured one.reads) ∧
      ∀ raw, List.IsPrefix raw (captured one.reads) → Protected one raw := by
  obtain ⟨records,path,eq⟩ := CodeC10N3xJournal.recorded
    (xs := xs.map Call.attempt) (s := s) ok.toCertified prec names scope
  rw [← CodeC10N3xHistory.journal ok prec ready] at path eq
  exact ⟨records,path,by rw [eq,Option.bind_some]; exact (CodeC10Slices.approval.mp accepted).1,
    fun _ cut => CodeC10Slices.protectedPrefix accepted cut⟩

theorem same (ok : Certified x) (prec : Scales c sc) (prec' : Scales c sc')
    (left : Ready x.file c sc s xs) (right : Ready x.file c sc' t ys)
    (vis : Visible c.hub v) (opening : Opening v s t)
    (parallel : Parallel c v (xs.map Call.attempt) (ys.map Call.attempt))
    (a : Approved one names scope order (run x.file c s xs))
    (b : Approved two names scope order (run x.file c t ys)) :
    SameOutcome v (run x.file c s xs) (run x.file c t ys) ∧
    captured one.reads = captured two.reads ∧
    ∀ raw, List.IsPrefix raw (captured one.reads) → Protected one raw ∧ Protected two raw := by
  have paired := CodeC10N3xHistory.locality ok prec prec' left right vis opening parallel
  have eq := (CodeC10Slices.approval.mp a).1
  rw [log,paired.writes] at eq
  have bytes := Option.some.inj (eq.symm.trans (CodeC10Slices.approval.mp b).1)
  refine ⟨paired,bytes,fun raw cut => ⟨CodeC10Slices.protectedPrefix a cut,?_⟩⟩
  rw [bytes] at cut
  exact CodeC10Slices.protectedPrefix b cut

end SoraSwap.CodeC10N3xViews
