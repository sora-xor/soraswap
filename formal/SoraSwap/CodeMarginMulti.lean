/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginCommit
import SoraSwap.CodeMarginRegistry

/-! Resolve genuine links and storage-presence bits on each call.
The compiled machine runs against one global ledger and account namespace. -/
namespace SoraSwap.CodeMarginMulti
open CodeMarginBook (Book)
open CodeMarginRouting (Directory Request frame state Coherent Stable target attempt opening)
open CodeMarginRegistry (Command save add next Extends)
open CodeMarginRuntime (preview)
open CodePolicy (Loaded)

variable {n m k : Nat}

def flags (d : Directory) (b : Book n m k) (r : Request n m k) (c : MarginExecution.Config n) :
    CodeMarginCommit.Presence :=
  ⟨(b.rates (target b r)).isSome,b.stored r.id,(d.digits c.asset).isSome⟩

def execute (file : CodeImage.File) (d : Directory) (b : Book n m k) :
    Command n m k → Option (Book n m k)
  | .register o =>
    if o.admin then
      (preview file (opening d b o)).bind fun p =>
        match p.change with
        | .register c => some (add b o.market c)
        | _ => none
    else none
  | .call r => do
    let c ← b.markets (target b r)
    let t ← CodeMarginCommit.execute file (flags d b r c) c
      (state b (target b r)) (attempt d b r c)
    return save b r t

def run (file : CodeImage.File) (d : Directory) :
    Book n m k → List (Command n m k) → Book n m k × List Bool
  | b,[] => (b,[])
  | b,a :: xs =>
    let result := execute file d b a
    let tail := run file d (result.getD b) xs
    (tail.1,result.isSome :: tail.2)

variable {x : Loaded} {b t : Book n m k} {d : Directory} {r : Request n m k}
  {a : Command n m k}

theorem equivalent (ok : CodeMarginImage.Checked x) :
    execute x.file d b a = next d b a := by
  cases a with
  | register o =>
    rw [execute,next,CodeMarginRuntime.planned ok,CodeMarginPlan.registration _ rfl]
    rfl
  | call r =>
    simp only [execute,next,CodeMarginCommit.applied ok]

theorem missing (ok : CodeMarginImage.Checked x) (h : Coherent b)
    (unlisted : b.markets (target b r) = none) (c : MarginExecution.Config n) :
    execute x.file d b (.call r) = none ∧
      preview x.file {frame d b r c with listed := false} = none := by
  rw [execute,CodeMarginRuntime.planned ok,CodeMarginRouting.absent h unlisted,unlisted]
  exact ⟨rfl,rfl⟩

theorem committed (ok : CodeMarginImage.Checked x)
    (hit : execute x.file d b (.call r) = some t) :
    ∃ c, ∃ s : MarginExecution.State n m, ∃ p : CodeMarginExecution.Proposal n, b.markets (target b r) = some c ∧
      r.granted (CodeMarginHistory.role r.method) = true ∧
      preview x.file (frame d b r c) = some p ∧
      Ledger.run r.auth b.ledger p.ops = some s.ledger ∧
      CodeMarginPosting.post (state b (target b r)) (attempt d b r c) p = some s ∧
      t = save b r s := by
  obtain ⟨c,listed,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨s,paid,out⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨perm,p,got,_,ran,after⟩ := CodeMarginCommit.effects ok paid
  have grant := (Bool.and_eq_true_iff.mp perm).1
  rw [CodeMarginCommit.proposal,ite_eq_left grant] at got
  exact ⟨c,s,p,listed,grant,got,ran,after,(Option.some.inj out).symm⟩

theorem preserved (ok : CodeMarginImage.Checked x) (h : Coherent b) (stable : Stable d b)
    (xs : List (Command n m k)) :
    let (u,bits) := run x.file d b xs
    Coherent u ∧ Stable d u ∧ Extends b u ∧ bits.length = xs.length := by
  induction xs generalizing b with
  | nil => exact ⟨h,stable,CodeMarginRegistry.identity _,rfl⟩
  | cons a xs ih =>
    rw [run,equivalent ok]
    cases hit : next d b a with
    | none =>
      obtain ⟨honest,good,ext,len⟩ := ih h stable
      exact ⟨honest,good,ext,congrArg Nat.succ len⟩
    | some v =>
      obtain ⟨honest,good,ext⟩ := CodeMarginRegistry.preserved h stable hit
      obtain ⟨final,sound,keep,len⟩ := ih honest good
      exact ⟨final,sound,CodeMarginRegistry.compose ext keep,congrArg Nat.succ len⟩

end SoraSwap.CodeMarginMulti
