/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Invocation
import NativeC10VerificationExample

/-!
Synthetic nested SALE call. The root borrows AssetOps from a role, its
child has a direct instance grant, and the final burn runs under a second
contract subject. This uses a small test catalog and synthetic public
signer targets. The generated production selector table is separate.
-/
namespace SoraSwap.NativeC10AuthorityExample
open Iroha (AccountId)
open NativeC10Grants (Token Request Grants)
open NativeC10Identity (Snapshot World Binding)
open NativeC10Authority (Invocation Directory context rootValid valid)
open NativeC10Gate (Evidence gate)
open NativeC10Example (batch issuer holder fees domains start fresh)
open NativeC10VerificationExample (sale submitted constants)
open NativeC10PrivacyExample (names)
open NativeC10Host.Example (layout)
open NativeProgramExample (opening)
open CodeC10HostQueue (stamp)

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def root : Snapshot :=
  ⟨"sale",some "issuer",some ⟨"issuer",3⟩,10,101,⟨9⟩,"launch",.permission "AssetOps"⟩

def child : Snapshot :=
  ⟨"holder",none,none,20,202,⟨0⟩,"redeem",.permission "AssetOps"⟩

def directory : Directory where
  frame j :=
    if j = 40 then some (context root ⟨0⟩) else
    if j = 41 then some (context child ⟨1⟩) else none
  grant j :=
    if j = 17 then some [root] else if j = 18 then some [root,child] else none

def invocation : Invocation :=
  ⟨[⟨"factory","launch",12,.kotoage,.permission "AssetOps"⟩,
    ⟨"warehouse","redeem",56,.kotoage,.permission "AssetOps"⟩],⟨9⟩,root,directory⟩

def token (address : String) := (Request.instanceGrant address "AssetOps").token

def grants : Grants where
  direct a := some (if a.id = 0 then [token "holder"] else [])
  roles a := if a.id = 9 then [4,5] else []
  members k := if k = 5 then some [token "sale"] else none

def live : World where
  binding a :=
    if a = "sale" then some ⟨⟨0⟩,10,some 101,some 101⟩ else
    if a = "holder" then some ⟨⟨1⟩,20,some 202,some 202⟩ else none
  current a := if a = "sale" then some 101 else if a = "holder" then some 202 else none
  manifest a code :=
    if a = "sale" ∧ code = 101 then some "factory" else
    if a = "holder" ∧ code = 202 then some "warehouse" else none
  reverse a := if a = "sale" then root.reverse else none
  aliases := [("issuer","sale")]
  present a := decide (a.id = 0 ∨ a.id = 1 ∨ a.id = 9)
  grants := grants

def expected : NativeC10Requests.Target :=
  ⟨⟨9⟩,"Signer",some "Signer",some "sale",some "launch","factory.launch"⟩

def evidence : Evidence :=
  ⟨List.replicate 4 (some expected),
   ["factory.launch","factory.launch","factory.launch","warehouse.redeem"]⟩

def run (i : Invocation) (world : Nat → World) (data : Evidence) :=
  NativeC10Deployment.verify i (fun j _ => world j) layout (fun _ => true)
    (fun _ => 0) domains opening (some fresh) fees start names constants sale data submitted

def boundaries (i : Invocation) (world : Nat → World) (data : Evidence) :
    Nat → List (CodeC10HostQueue.Effect 2) → Bool
  | j,[] => rootValid i (world j)
  | j,e :: es =>
    rootValid i (world j) && (valid i (world j) e.origin && gate i data j (world j) e.origin) &&
      (rootValid i (world (j+1)) &&
        (valid i (world (j+1)) e.origin && gate i data j (world (j+1)) e.origin) &&
        boundaries i world data (j+1) es)

theorem simplify {w es cs rs v} (h : NativeC10Handlers.Handled layout domains w es cs rs v)
    (i : Invocation) (world : Nat → World) (data : Evidence) (j : Nat) :
    NativeC10Live.check i (fun t _ => world t) (gate i data) layout domains j w es =
      boundaries i world data j es := by
  induction h generalizing j with
  | done => rfl
  | cons hit _ step _ ih => simp only [NativeC10Live.check,hit,step.ok,ih,boundaries]

theorem reduced (i : Invocation) (world : Nat → World) (data : Evidence) :
    run i world data =
      (decide (data.requests.length = 4 ∧ data.methods.length = 4) &&
        (NativeC10Live.preflight i (fun j _ => world j) opening batch &&
          boundaries i world data 0 batch)) := by
  have base := NativeC10VerificationExample.validated.1
  unfold NativeC10VerificationExample.validate at base
  unfold run NativeC10Deployment.verify NativeC10Live.verify
  rw [base,Bool.true_and]
  change (_ && (_ && NativeC10Live.check _ _ _ _ _ 0 opening batch)) = _
  rw [simplify NativeC10Example.handled]
  rfl

theorem accepted :
    valid invocation live (stamp issuer) = true ∧
    valid invocation live (stamp holder) = true ∧
    run invocation (fun _ => live) evidence = true := by
  rw [reduced]
  decide +kernel

def revoked : World := {live with grants := {grants with direct := fun _ => some []}}
def rootLost : World := {live with grants := {grants with roles := fun _ => []}}
def changeAt (j : Nat) (w : World) := fun k => if k = j then w else live

theorem lastBurn :
    NativeC10Live.preflight invocation (fun _ _ => live) opening batch = true ∧
    valid invocation revoked (stamp issuer) = true ∧
    valid invocation revoked (stamp holder) = false ∧
    run invocation (changeAt 4 revoked) evidence = false ∧
    run invocation (changeAt 3 revoked) evidence = false ∧
    run invocation (changeAt 4 rootLost) evidence = false ∧
    run invocation (changeAt 1 rootLost) evidence = false ∧
    run invocation (changeAt 0 revoked) evidence = false ∧
    run invocation (changeAt 5 revoked) evidence = true := by
  simp only [reduced]
  decide +kernel

def replacePath (xs : List Snapshot) : Invocation :=
  {invocation with directory := {directory with grant := fun j => if j = 18 then some xs else directory.grant j}}

theorem parent :
    valid (replacePath [child]) live (stamp holder) = false ∧
    valid (replacePath [root,{child with caller := root.caller}]) live (stamp holder) = false ∧
    valid (replacePath [{root with revision := 11},child]) live (stamp holder) = false ∧
    valid (replacePath [root,{child with auth := .anyone}]) live (stamp holder) = false ∧
    valid invocation live {(stamp holder) with grant := some 17} = false ∧
    valid invocation live {(stamp holder) with active := none} = false ∧
    valid invocation live {(stamp holder) with authority := 0} = false ∧
    valid invocation live {(stamp holder) with grant := none} = false := by
  decide +kernel

def moved : World := {live with aliases := [("issuer","holder")]}
def ambiguous : World := {live with aliases := [("issuer","sale"),("other","sale")]}
def stale : World := {live with reverse := fun _ => some ⟨"issuer",4⟩}
def newBinding : World := {live with binding := fun a => if a = "holder" then some ⟨⟨1⟩,21,some 202,some 202⟩ else live.binding a}
def newCode : World := {live with current := fun _ => some 999}
def missing : World := {live with present := fun a => decide (a.id = 0)}

theorem replaced :
    run invocation (changeAt 4 moved) evidence = false ∧
    run invocation (changeAt 4 ambiguous) evidence = false ∧
    run invocation (changeAt 4 stale) evidence = false ∧
    run invocation (changeAt 4 newBinding) evidence = false ∧
    run invocation (changeAt 4 newCode) evidence = false ∧
    run invocation (changeAt 4 missing) evidence = false := by
  simp only [reduced]
  decide +kernel

def request (t : NativeC10Requests.Target) : Evidence :=
  {evidence with requests := List.replicate 4 (some t)}

theorem target :
    run invocation (fun _ => live) (request {expected with account := ⟨0⟩}) = false ∧
    run invocation (fun _ => live) (request {expected with signer := some "Other"}) = false ∧
    run invocation (fun _ => live) (request {expected with address := some "holder"}) = false ∧
    run invocation (fun _ => live) (request {expected with selector := none}) = false ∧
    run invocation (fun _ => live) {evidence with methods := List.replicate 4 "factory.launch"} =
      false := by
  simp only [reduced]
  decide +kernel

def tokens (ts : List Token) := {live with grants :=
  {grants with direct := fun a => if a.id = 0 then some ts else some []}}

theorem exactToken :
    valid invocation (tokens [token "sale"]) (stamp holder) = false ∧
    valid invocation (tokens [⟨"CanUseContractPermission",.literal "null"⟩]) (stamp holder) = false ∧
    valid invocation (tokens [⟨"CanUseContractPermission",.deferred⟩,token "holder"])
      (stamp holder) = false ∧
    valid invocation (tokens [⟨"CanUseContractPermission",.malformed⟩,token "holder"])
      (stamp holder) = true ∧
    valid invocation (tokens [token "holder",⟨"CanUseContractPermission",.deferred⟩])
      (stamp holder) = true := by
  decide +kernel

def site : NativeC10Route.Site := ⟨"factory","launch",14⟩

def nested (pc : Nat) (name : String) : CodeC10TargetRows.Call :=
  ⟨⟨pc,0,name⟩,0,0,0,0,0,0,"redeem",56⟩

theorem siteTable :
    let childName := NativeC10Selection.endpoint live child
    let item := nested 14 "warehouse.redeem"
    NativeC10Route.hit site childName [nested 15 "other",item] = true ∧
    NativeC10Route.hit site childName [nested 15 "warehouse.redeem"] = false ∧
    NativeC10Route.hit site childName [nested 14 "factory.launch"] = false ∧
    NativeC10Route.hit site childName [item,item] = false ∧
    NativeC10Route.hit site none [item] = false := by
  decide +kernel

theorem shapes :
    NativeC10Single.check 1 sale.journal = true ∧
    NativeC10Single.check 2 sale.journal = false ∧
    NativeC10Single.check 0 sale.journal = false ∧
    NativeC10Single.check (n := 2) 1 [] = false ∧
    NativeC10Route.gate [] [] invocation [[]] 0 live (stamp issuer) = true ∧
    NativeC10Route.gate [] [] invocation [[site]] 0 live (stamp issuer) = false ∧
    NativeC10Route.gate [] [] invocation [[]] 0 live (stamp holder) = false ∧
    NativeC10Route.gate [] [] invocation [[site]] 0 live (stamp holder) = false ∧
    NativeC10Route.gate [] [] invocation [[]] 1 live (stamp issuer) = false := by
  decide +kernel

end SoraSwap.NativeC10AuthorityExample
