/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSeedTrace
import SoraSwap.CodeSeedReplay

/-! Drive execution with concrete replies to the comparison sites.
The two comparisons with one agree. Missing JSON uses the fallback
name and cannot select a transfer permission. -/
namespace SoraSwap.CodeSeedGuards
open CodeSeedMachine
open CodeSeedSpec (spec)
open CodePolicy (Loaded)

structure Input where
  method : Frame
  flag : Bool := false
  test : Nat → Bool := fun _ => false

def checks (p : Path) : List Nat :=
  match p with
  | .ownerCheck _ => [19]
  | .move none => [480]
  | .move (some _) => [480,526]
  | .initSeed a => [156,174,347,357,369,379,389].take (a.ctorIdx + 1)
  | .seed a => [569,591,602,806,689].take (a.ctorIdx + 1)
  | .permission .. => [846]
  | .pause .resume => [918,931]
  | .pause .invalid => [918,974]
  | .pause .owner => [918,974,931,947]
  | .pause _ => [918,974,931,947,990]
  | _ => []

def asks : Event → Option Nat
  | .readName .. => some 834
  | .test pc .. => some pc
  | _ => none

def required (p : Path) : List (Nat × Bool) :=
  let seen := match p with
    | .permission b _ => [(834,b.isSome)]
    | _ => []
  seen ++ (checks p).map (fun k => (k,(answer p (.test k 0 .missing .missing)).getD false))

def covered (p : Path) (e : Event) :=
  match asks e,answer p e with
  | none,none => true
  | some k,some b => (required p).contains (k,b)
  | _,_ => false

set_option maxHeartbeats 4000000 in
theorem classified (p : Path) : (spec p).log.all (covered p) = true := by
  cases p <;> repeat' first | decide +kernel | (rename_i x; cases x)

def init (f : Nat → Bool) : Init :=
  if f 156 then .assets else if f 174 then .subjectOwner else if f 347 then .factoryOwner
  else if f 357 then .factorySubject else if f 369 then .guardianOwner else if f 379 then
    .guardianSubject else if f 389 then .guardianFactory else .valid

def seed (f : Nat → Bool) : Seed :=
  if !f 569 then .paused else if !f 591 then .authority else if !f 602 then .base
  else if !f 806 then .quote else if !f 689 then .shares else .valid

def pause (f : Nat → Bool) : Pause :=
  if f 918 then .resume else if !f 974 then .invalid else if f 947 then .owner
  else if f 990 then .guardian else .denied

def select (i : Input) : Path :=
  let f := i.test
  match i.method with
  | .ownerCheck => .ownerCheck (f 19)
  | .move => .move (if f 480 then some (f 526) else none)
  | .root .subject => .subject
  | .root .config => .config
  | .root .main => .main
  | .root .state => .state
  | .root .count => .count
  | .root .initSeed => .initSeed (init f)
  | .root .seed => .seed (seed f)
  | .root .pause => .pause (pause f)
  | .root .permission => .permission (if f 834 then some (f 846) else none) i.flag

def response (i : Input) (pc : Nat) :=
  match pc with
  | 931 => !i.test 918 && i.test 974
  | 846 => i.test 834 && i.test 846
  | _ => i.test pc

def reply (i : Input) : Host := fun e => (asks e).map (response i)

def flag (i : Input) := if i.method = .root .permission then i.flag else false

theorem frame (i : Input) : (select i).frame = i.method ∧ enabled (select i) = flag i := by
  cases h : i.method
  case' root a => cases a
  all_goals simp [flag,select,h,Path.frame,enabled]

set_option maxHeartbeats 2000000 in
theorem ready (i : Input) :
    (required (select i)).all (fun (k,b) => response i k == b) = true := by
  cases h : i.method
  case' root a => cases a
  all_goals simp only [select,h,init,seed,pause]
  all_goals repeat' split
  all_goals simp only [required,checks,Init.ctorIdx,Seed.ctorIdx,List.take_succ_cons,List.take_zero,
    List.take_nil,List.map_cons,List.map_nil,List.append_nil,List.nil_append,List.all_cons,List.all_nil]
  all_goals simp_all [answer,response]
  all_goals decide

theorem answers (i : Input) :
    ∀ e ∈ (spec (select i)).log, answer (select i) e = reply i e := by
  intro e hit
  have h := List.all_eq_true.mp (classified _) e hit
  unfold covered at h
  unfold reply
  split at h <;> try contradiction
  · rename_i _ _ qa ab
    rw [qa,ab]; rfl
  · rename_i k b qa ab
    have eq := eq_of_beq (List.all_eq_true.mp (ready i) (k,b) (List.contains_iff_mem.mp h))
    rw [qa,ab,Option.map_some,eq]

def inspect (file : CodeImage.File) (i : Input) :=
  invoke (CodeSeedBlocks.load file) i.method (flag i) (reply i)

theorem actual {x : Loaded} (ok : CodeSeedImage.Checked x) (i : Input) :
    inspect x.file i = some (spec (select i)) := by
  have ran := CodeSeedTrace.image ok (select i)
  unfold interpret execute at ran
  rw [(frame i).1,(frame i).2] at ran
  exact (CodeSeedReplay.replay ran).2 (answers i)

end SoraSwap.CodeSeedGuards
