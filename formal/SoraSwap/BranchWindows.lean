/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BranchExamples
import SoraSwap.SharedSeries

/-!
Repeated cumulative statements reveal the gross payments between their
cut points. The comparison is about the values of the statements alone.
It includes the opening cut and allows arbitrary, even empty, intervals.
It gives no permission to send any of these values to a reader.
-/
namespace SoraSwap.BranchWindows
open SignerTimeline (Population)
open MultiSigner (Step ledger)
open Ledger (State Asset)
open SourceStatement (Statement Totals actual project)
open SourceBatch (Inputs)
open SourceScope (Defaults)
open SourceReplay (requests)
open RequestBook (Ticket)
open BranchReceipt (Frames)
open BranchCertificate (Result)
open BranchPrivacy (report)
open SiteCandidates (forget)

variable {p q : Population} {n m : Nat} {s : State n} {t : State m}
  {xs : List (Step p n)} {ys : List (Step q m)}
  {env : Inputs n} {other : Inputs m} {fs : Frames n} {gs : Frames m}

def add (x y : Totals) : Totals := ⟨x.paid + y.paid,x.received + y.received⟩

def subtract (x y : Totals) : Totals := ⟨y.paid - x.paid,y.received - x.received⟩

def row (opening : Nat) (x : Totals) : Statement :=
  ⟨x,opening + x.received - x.paid⟩

def encode (opening : Nat) (prior : Totals) : List Totals → List (Option Statement)
  | [] => [some (row opening prior)]
  | x :: more => some (row opening prior) :: encode opening (add prior x) more

/-- Obtain gross interval flows even if their effect on the closing
    balance is zero. Reject a missing statement anywhere in the list. -/
def differences (prior : Totals) : List (Option Statement) → Option (List Totals)
  | [] => some []
  | none :: _ => none
  | some x :: more => (differences x.gross more).map (subtract prior x.gross :: ·)

def decode : List (Option Statement) → Option (Nat × List Totals)
  | some head :: rest => (differences head.gross rest).map (head.closing, ·)
  | _ => none

theorem intervals (opening : Nat) (prior : Totals) (xs : List Totals) :
    differences prior (encode opening prior xs).tail = some xs := by
  induction xs generalizing prior with
  | nil => rfl
  | cons x xs ih =>
    have first : ∀ ys : List Totals,
        encode opening (add prior x) ys = some (row opening (add prior x)) ::
          (encode opening (add prior x) ys).tail := by intro ys; cases ys <;> rfl
    rw [encode,List.tail_cons,first xs,differences]
    change (differences (add prior x) _).map _ = _
    rw [ih]
    simp [subtract,add,row]

theorem inverse (opening : Nat) (xs : List Totals) :
    decode (encode opening ⟨0,0⟩ xs) = some (opening,xs) := by
  have ok := intervals opening ⟨0,0⟩ xs
  cases xs <;> simp only [encode,decode,List.tail_cons,row] at ok ⊢ <;> rw [ok] <;> rfl

def amounts (s : State n) (w : Fin n) (a : Asset) : List (List (Step p n)) → List Totals
  | [] => []
  | x :: rest => actual s x w a :: amounts (ledger s x) w a rest

def cumulative (env : Inputs n) (fs : Frames n) (f : Ticket → Defaults n)
    (s : State n) (w : Fin n) (a : Asset) (prior : List (Step p n)) :
    List (List (Step p n)) → List (Option Statement)
  | [] => [report (forget env) fs f w a (s.balance a w) (requests s prior)]
  | x :: rest => report (forget env) fs f w a (s.balance a w) (requests s prior) ::
      cumulative env fs f s w a (prior ++ x) rest

theorem combine (s : State n) (w : Fin n) (a : Asset) (x y : List (Step p n)) :
    actual s (x ++ y) w a = add (actual s x w a) (actual (ledger s x) y w a) := by
  have eq (u : State n) (l : List (Step p n)) :
      actual u l w a = project w a (SiteJournal.payments u l).flatten := by
    rw [SiteJournal.journal]
    simp [actual,AssetHistory.total,project,Accounting.sumFor,Function.comp_def]
  simp [eq,SiteJournal.payments,PostedHistory.append,project,add,Accounting.sumFor]

def Certified (env : Inputs n) (fs : Frames n) (s : State n) (xs : List (Step p n)) :=
  ∀ l r, xs = l ++ r → Result env fs s xs l

theorem series (ok : Certified env fs s xs) (f : Ticket → Defaults n) (w : Fin n) (a : Asset)
    (prior : List (Step p n)) (parts : List (List (Step p n))) (split : xs = prior ++ parts.flatten) :
    cumulative env fs f s w a prior parts = encode (s.balance a w) (actual s prior w a)
      (amounts (ledger s prior) w a parts) := by
  induction parts generalizing prior with
  | nil =>
    rw [cumulative,(ok _ _ split).totals,amounts,encode,row,← SourceStatement.equation]
    simp
  | cons x rest ih =>
    have next : xs = (prior ++ x) ++ rest.flatten := by simpa using split
    rw [cumulative,(ok _ _ split).totals,ih _ next,amounts,encode,combine,SharedSeries.ledger_append]
    simp [row,← SourceStatement.equation]

theorem observed (ok : Certified env fs s xs) (f : Ticket → Defaults n) (w : Fin n) (a : Asset)
    (parts : List (List (Step p n))) (split : xs = parts.flatten) :
    cumulative env fs f s w a [] parts =
      encode (s.balance a w) ⟨0,0⟩ (amounts s w a parts) :=
  series ok f w a [] parts split

theorem recovered (ok : Certified env fs s xs) (f : Ticket → Defaults n) (w : Fin n) (a : Asset)
    (parts : List (List (Step p n))) (split : xs = parts.flatten) :
    decode (cumulative env fs f s w a [] parts) = some (s.balance a w,amounts s w a parts) := by
  rw [observed ok f w a parts split,inverse]

theorem disclosure (first : Certified env fs s xs) (second : Certified other gs t ys)
    (f : Ticket → Defaults n) (g : Ticket → Defaults m)
    (w : Fin n) (v : Fin m) (a b : Asset)
    (left : List (List (Step p n))) (right : List (List (Step q m)))
    (one : xs = left.flatten) (two : ys = right.flatten) :
    cumulative env fs f s w a [] left = cumulative other gs g t v b [] right ↔
      s.balance a w = t.balance b v ∧ amounts s w a left = amounts t v b right := by
  constructor
  · intro same
    have eq := congrArg decode same
    rw [recovered first f w a left one,recovered second g v b right two,
      Option.some.injEq,Prod.mk.injEq] at eq
    exact eq
  rintro ⟨opening,flows⟩
  rw [observed first f w a left one,observed second g v b right two,opening,flows]

section Example
open EscrowAuditExamples (action history opening)
open EscrowWriter (model audit present)
open EscrowPostedExamples (unit)
open SourceStatementExamples (swaps hubs hooks safe)
open AssetBindings (all)
open SourceAudit (Reviewed fromModel)
open BranchExamples (empty noFrames)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 512

def RoundTrip (entries : List AssetAccess.Entry) (table : List AssetPath.Rule) (f : Ticket → Defaults 3) :=
    let view := fromModel audit (model entries table) (fun _ => none)
    let replies := cumulative view empty f opening 0 10 [] [action .deposit,action .fill]
    replies = [some ⟨⟨0,0⟩,11*unit⟩,some ⟨⟨11*unit,0⟩,0⟩,
      some ⟨⟨11*unit,11*unit⟩,11*unit⟩] ∧
      decode replies = some (11*unit,[⟨11*unit,0⟩,⟨0,11*unit⟩])

/-- An eleven-unit deposit followed by a ten-unit payment and a one-unit
    fee to the same recipient. The balance returns to its opening value. -/
theorem roundTrip {entries : List AssetAccess.Entry} {table : List AssetPath.Rule}
    (proof : BranchCertificate.Checked entries table all)
    (abi : AssetABI.Complete entries AssetSignatures.all)
    (bindings : AssetBinding.Complete table AssetSignatures.all all)
    (prices : AmountBindingCoverage.Checked table AssetSignatures.all all)
    (hit : present table = true) (f : Ticket → Defaults 3) :
    RoundTrip entries table f := by
  have reviewed : Reviewed audit (model entries table) (fun _ => none) opening history :=
    ⟨⟨abi,bindings,prices,EscrowWriter.reviewed hit,swaps,hubs⟩,EscrowWriter.ok,fun _ => rfl,hooks⟩
  have cert : Certified (fromModel audit (model entries table) (fun _ => none)) empty opening history :=
    proof.all _ _ _ _ _ empty rfl rfl rfl reviewed noFrames EscrowAuditExamples.coherent safe
  unfold RoundTrip
  dsimp only
  rw [observed cert f 0 10 [action .deposit,action .fill] rfl,inverse]
  exact ⟨rfl,rfl⟩

end Example
end SoraSwap.BranchWindows
