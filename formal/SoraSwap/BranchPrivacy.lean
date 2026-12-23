/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BranchHistory
import SoraSwap.SiteScope

/-!
Give each request its own restricted directory, quote inputs and indexed
observations. The authenticated product book, unindexed configuration
and identifier resolvers remain local inputs. Fold to two wallet totals.
-/
namespace SoraSwap.BranchPrivacy
open BranchFrame (Frame program)
open BranchReceipt (calculate Frames)
open BranchHistory (read)
open BranchDirect (unique)
open SiteCandidates (Context candidates)
open SourceScope (Defaults)
open RequestBook (Ticket)
open SourceStatement (Totals project finish)
open Ledger (Op Asset)

variable {n : Nat} {k : Ticket} {e : Context n} {fs : Frames n}
  {ks : List Ticket} {hs : SiteReplay.History n} {w : Fin n} {a : Asset}

def restrict (e : Context n) (k : Ticket) (fallback : Defaults n) :=
  SiteScope.isolate e k.1 k.2 fallback

theorem product (frame : Frame n) (e : Context n) (k : Ticket) (fallback : Defaults n) :
    let p := program frame
    p.run (restrict e k fallback).resolve = p.run e.resolve := by
  cases frame <;> rfl

theorem price (c : PathCounts.Checked e.entries e.table) (frame : Frame n)
    (k : Ticket) (fallback : Defaults n) :
    BranchFrame.quote frame (restrict e k fallback) k = BranchFrame.quote frame e k := by
  have same := SourceDirectory.retains e.users (show (k.1,k.2) ∈ [(k.1,k.2)] from List.mem_cons_self)
  have who : ((restrict e k fallback).users k.1).account = (e.users k.1).account := same.1.symm
  have restored : WriterBody.restore (restrict e k fallback).users k.1 k.2 =
      WriterBody.restore e.users k.1 k.2 := (SourceDirectory.same same).symm
  have mem (xs : List (Op n)) :
      xs ∈ candidates (restrict e k fallback) k.1 k.2 ↔ xs ∈ candidates e k.1 k.2 :=
    (SiteScope.membership c fallback).symm
  have unchanged := product frame e k fallback
  simp only [BranchFrame.quote,BranchReplay.select,who,restored,unchanged,mem]

theorem one (c : PathCounts.Checked e.entries e.table) (k : Ticket)
    (fallback : Defaults n) (frame : Option (Frame n)) :
    calculate (restrict e k fallback) k frame = calculate e k frame := by
  have same := SourceDirectory.retains e.users (show (k.1,k.2) ∈ [(k.1,k.2)] from List.mem_cons_self)
  have restored : WriterBody.restore (restrict e k fallback).users k.1 k.2 =
      WriterBody.restore e.users k.1 k.2 := (SourceDirectory.same same).symm
  have known : unique (restrict e k fallback) k = unique e k := by
    apply Option.ext
    intro xs
    simp only [BranchDirect.unique_iff,restrict,← SiteScope.membership c fallback]
  cases frame <;> simp only [calculate,restored,known,price c]

def amount (e : Context n) (k : Ticket) (fallback : Defaults n) (frame : Option (Frame n))
    (w : Fin n) (a : Asset) :=
  (calculate (restrict e k fallback) k frame).map (project w a)

def fold (e : Context n) (fs : Frames n) (f : Ticket → Defaults n)
    (w : Fin n) (a : Asset) : List Ticket → Option Totals
  | [] => some ⟨0,0⟩
  | key :: rest => do
    let x ← amount e key (f key) (fs key) w a
    let y ← fold e fs f w a rest
    return ⟨x.paid + y.paid,x.received + y.received⟩

def report (e : Context n) (fs : Frames n) (f : Ticket → Defaults n)
    (w : Fin n) (a : Asset) (opening : Nat) (ks : List Ticket) :=
  if ks.Nodup then (fold e fs f w a ks).bind (finish opening) else none

theorem aggregate (c : PathCounts.Checked e.entries e.table) (f : Ticket → Defaults n)
    (w : Fin n) (a : Asset) (ks : List Ticket) :
    fold e fs f w a ks = (ks.mapM (fun k => calculate e k (fs k))).map
      (fun hs => project w a hs.flatten) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [fold,amount,one c,ih,List.mapM_cons]
    cases calculate e k (fs k) <;> cases ks.mapM (fun k => calculate e k (fs k)) <;>
      simp [project,Accounting.sumFor]

theorem result (c : PathCounts.Checked e.entries e.table) (f : Ticket → Defaults n)
    (w : Fin n) (a : Asset) (opening : Nat) (ks : List Ticket) :
    report e fs f w a opening ks = (read e fs ks).bind
      (fun hs => finish opening (project w a hs.flatten)) := by
  rw [report,BranchHistory.read,aggregate c]
  split
  · cases ks.mapM (fun k => calculate e k (fs k)) <;> rfl
  rfl

theorem withheld (c : PathCounts.Checked e.entries e.table) (f : Ticket → Defaults n)
    (opening : Nat) (missing : read e fs ks = none) :
    report e fs f w a opening ks = none := by
  rw [result c,missing]; rfl

end SoraSwap.BranchPrivacy
