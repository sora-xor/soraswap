/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSeedGuards

/-! Recognize successful transcripts and check their calls, proposed
payments, counters, grants and returns against explicit effect patterns.
Abort exits cannot produce a successful plan. -/
namespace SoraSwap.CodeSeedDecode
open CodeSeedMachine
open CodeSeedSpec (spec put add ok)
open CodeSeedGuards (Input inspect select)
open CodePolicy (Loaded)

inductive Plan where
  | ownerCheck | skip | transfer | boot | resume | pause | grant | revoke | seed
  | subject | config | state | main | count
  deriving DecidableEq, Repr

def effects (r : Result) : Result :=
  {r with log := r.log.filter fun e => match e with
    | .call .. | .nested .. | .write .. | .payment .. | .permission .. | .readName .. => true
    | _ => false}

def permission (pc op : Nat) :=
  ok [.call 826 .ownerCheck [],.readName .json (.lit 31),.nested 867 (.field 4) (.lit 33) [] 80,
    .permission pc op (.out 867) .json]

def shape : Plan → Result
  | .ownerCheck | .skip => ok []
  | .transfer => ok [.payment 508 0x2c [.src,.dst,.asset,.qty,.raw 0]]
  | .boot => ok [put 16 13 (.lit 15),put 0 1 .authority,put 9 1 .guardian,put 12 13 (.lit 15),
      put 4 5 .pool,put 6 7 .baseAsset,put 8 7 .quoteAsset,put 10 1 .subject,put 11 1 .factory,
      put 18 13 (.lit 17),put 21 20 (.lit 19),put 22 20 (.lit 19),put 23 20 (.lit 19),
      put 24 13 (.lit 17)]
  | .resume => ok [.call 1004 .ownerCheck [],put 12 13 .paused]
  | .pause => ok [put 12 13 .paused]
  | .grant => permission 879 0x34
  | .revoke => permission 905 0x35
  | .seed =>
    ok [.call 639 .move [.field 11,.field 10,.field 6,.baseQty],
        .call 666 .move [.field 11,.field 10,.field 8,.quoteQty],
        .nested 685 (.field 4) (.lit 27) [.baseQty,.quoteQty] 112,
        put 18 13 (.binary 0x10105 (.field 18) (.lit 15)),
        put 21 20 (add (.field 21) .baseQty),put 22 20 (add (.field 22) .quoteQty),
        put 23 20 (add (.field 23) (.out 685)),put 24 13 .height] (.out 685)
  | .subject => ok [] .subject
  | .main => ok [] (.field 16)
  | .count => ok [] (.field 18)
  | .config => ⟨.returned ([4,6,8,0,9,10,11,12].map Cell.field),[]⟩
  | .state => ⟨.returned ([18,21,22,23,24].map Cell.field),[]⟩

def expected : Path → Option Plan
  | .ownerCheck true => some .ownerCheck
  | .move (some false) => some .transfer
  | .move _ => some .skip
  | .initSeed .valid => some .boot
  | .pause .resume => some .resume
  | .pause .owner | .pause .guardian => some .pause
  | .permission (some true) true => some .grant
  | .permission (some true) false => some .revoke
  | .seed .valid => some .seed
  | .config => some .config
  | .state => some .state
  | .main => some .main
  | .subject => some .subject
  | .count => some .count
  | _ => none

def choices : Frame → List Path
  | .ownerCheck => [.ownerCheck true]
  | .move => [.move none,.move (some true),.move (some false)]
  | .root .initSeed => [.initSeed .valid]
  | .root .pause => [.pause .resume,.pause .owner,.pause .guardian]
  | .root .permission => [.permission (some true) true,.permission (some true) false]
  | .root .seed => [.seed .valid]
  | .root .config => [.config]
  | .root .state => [.state]
  | .root .main => [.main]
  | .root .count => [.count]
  | .root .subject => [.subject]

def parse (a : Frame) (r : Result) : Option Plan := do
  let p ← (choices a).find? fun p => spec p == r
  let plan ← expected p
  guard (shape plan = effects r)
  return plan

theorem complete {a r plan} (h : parse a r = some plan) :
    shape plan = effects r ∧ ∃ p ∈ choices a, spec p = r ∧ expected p = some plan := by
  obtain ⟨p,hit,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q,good,rest⟩ := Option.bind_eq_some_iff.mp rest
  unfold guard at rest
  split at rest
  · rename_i eq
    have : q = plan := Option.some.inj rest
    subst q
    have test := List.find?_some hit
    exact ⟨eq,p,List.mem_of_find?_eq_some hit,eq_of_beq test,good⟩
  · contradiction

theorem noAbort {a t n log plan} (h : parse a ⟨.aborted t n,log⟩ = some plan) : False := by
  have eq := congrArg Result.final (complete h).1
  cases plan <;> contradiction

set_option maxHeartbeats 6000000 in
theorem recognized (p : Path) : parse p.frame (spec p) = expected p := by
  cases p <;> repeat' first | decide +kernel | (rename_i x; cases x)

def decode (file : CodeImage.File) (i : Input) := (inspect file i).bind (parse i.method)

theorem decoded {x : Loaded} (h : CodeSeedImage.Checked x) (i : Input) :
    decode x.file i = expected (select i) := by
  rw [decode,CodeSeedGuards.actual h,Option.bind_some]
  conv => lhs; arg 1; rw [← (CodeSeedGuards.frame i).1]
  exact recognized _

end SoraSwap.CodeSeedDecode
