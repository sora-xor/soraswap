/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBridgeStep

/-!
Ordered host traces by method. The sender and recipient of the custody
transfer are reversed on release. An inbound message addressed to the
vault retires the lock, then marks the message consumed without a transfer.
-/
namespace SoraSwap.CodeBridgeSpec
open CodeBridgeMachine

def key (i : Nat) (arg : Cell) : Cell := .key i (.encoded 3 arg)
def route (i : Nat) := key i .route
def asset (i : Nat) := key i (.field 4)
def ticket (i : Nat) := key i .id
def fallback (present : Bool) (i index : Nat) : Cell := if present then .field i else .lit index

def compareAccounts (a b : Cell) : List Event :=
  [.publish a,.publish b,.test 0x5f b a]

def payment (pc op : Nat) (args : List Cell) : List Event :=
  args.map Event.publish ++ [.payment pc op args]

def transfer (a b coin units : Cell) :=
  payment 3263 44 [a,b,coin,units,.raw 0]

def success (log : List Event) (v : Cell := .raw 0) : Result := ⟨.returned v,log⟩

def abort (log : List Event) (code : Nat) : Result :=
  ⟨.aborted 5 code,log ++ [.publish (.lit 5)]⟩

def registry : List Event :=
  [.lookup (.lit 44),.test 0x1010a (.field 44) (.lit 16),.lookup (key 22 .assetKey),
   .test 0x1010f .domain (.lit 6),.test 0x1010f .decimals (.lit 6),
   .test 0x1010d .decimals (.lit 56),.lookup (.lit 37)] ++
  compareAccounts .authority (.field 37)

def charge : List Event :=
  [.lookup (.lit 37),.lookup (.lit 45),.lookup (.lit 46),.test 0x1014e (.field 46) (.lit 36)]

def listed : List Event :=
  [.write (key 22 .assetKey) (.encoded 31 .asset),
   .write (key 23 .assetKey) (.encoded 19 .authority),
   .write (key 33 .assetKey) (.encoded 14 .domain),
   .write (key 28 .assetKey) (.encoded 14 .decimals),.lookup (.lit 46),
   .write (key 54 .assetKey) (.encoded 35 (.field 46))]

def listing : Listing → Result
  | .disabled => abort (registry.take 2) 4
  | .duplicate => abort (registry.take 3) 6
  | .domain => abort (registry.take 4) 11
  | .low => abort (registry.take 5) 12
  | .high => abort (registry.take 6) 12
  | .treasury => success (registry ++ listed)
  | .free => success (registry ++ charge ++ listed)
  | .paid => success (registry ++ charge ++ compareAccounts .authority (.field 37) ++
      transfer .authority (.field 37) (.field 45) (.field 46) ++ listed)

def proof : List Event := [.lookup (.lit 18)] ++ compareAccounts (.field 18) .authority
def existsRoute : List Event := [.lookup (route 4),.lookup (route 27)]
def resolved : List Event := existsRoute ++ [.lookup (route 57),.lookup (.lit 45)]

def opening (enabled paused : Bool) : List Event :=
  existsRoute ++ [.lookup (route 17),.test 0x1010a (fallback enabled 17 6) (.lit 16)] ++
    resolved ++ [.lookup (.key 32 (.encoded 31 (.field 57))),
      .test 0x1010a (fallback paused 32 6) (.lit 6)]

def denied (inbound : Bool) (why : Denial) : Result :=
  let front := if inbound then proof else []
  match why with
  | .key => abort (front ++ existsRoute.take 1) 14
  | .owner => abort (front ++ existsRoute) 14
  | .disabled b => abort (front ++ (opening b true).take 4) 16
  | .paused => abort (front ++ opening true true) 29

def terms (home : Bool) : List Event :=
  existsRoute ++ [.lookup (route 4)] ++ resolved ++ existsRoute ++
    [.lookup (route 59),.lookup (.lit 37),.lookup (asset 22),.lookup (asset 23),
      .lookup (asset 33),.test 0x1010a (fallback home 33 6) (.lit 6)]

def positive : Event := .test 0x1014e .qty (.lit 36)

def record (b : Bool) : List Event :=
  let nonce := fallback b 48 16
  [.write (ticket 47) (.encoded 3 .route),.write (ticket 49) (.encoded 19 .authority),
   .write (ticket 50) (.encoded 3 .remote),.write (ticket 51) (.encoded 35 .qty),
   .write (ticket 52) (.encoded 14 nonce),.write (ticket 53) (.encoded 14 (.lit 16)),
   .write (route 48) (.encoded 14 (.calc 0x10105 nonce (.lit 16)))]

def lock (paused : Bool) (why : Lock) : Result :=
  let seen := opening true paused ++ [.lookup (ticket 47)]
  let ready := seen ++ [positive,.lookup (route 48)]
  let domestic := [positive] ++ compareAccounts .authority (.field 59)
  match why with
  | .duplicate => abort seen 24
  | .zero => abort (seen ++ [positive]) 26
  | .self _ home => abort (ready ++ terms home ++ domestic) 28
  | .moved b home held =>
    success (ready ++ terms home ++ domestic ++ transfer .authority (.field 59) (.field 57) .qty ++
      [.lookup (asset 34),
        .write (asset 34) (.encoded 35 (.calc 0x10143 (fallback held 34 36) .qty))] ++
      record b) (fallback b 48 16)
  | .burned b =>
    success (ready ++ terms true ++ payment 2694 35 [.authority,.field 57,.qty] ++ record b)
      (fallback b 48 16)

def consumed : Event := .write (ticket 40) (.encoded 14 (.lit 16))

def finalize (paused : Bool) (why : Credit) : Result :=
  let start := proof ++ opening true paused ++ [positive]
  let ready := fun b => start ++ [.lookup (ticket 40),.test 0x1010a (fallback b 40 6) (.lit 6)]
  let reserve := fun b => [Event.lookup (asset 34),.test 0x1014d .qty (fallback b 34 36)]
  let deduct := reserve true ++
    [.write (asset 34) (.encoded 35 (.calc 0x10144 (.field 34) .qty))] ++
    compareAccounts .recipient (.field 59)
  match why with
  | .zero => abort start 26
  | .used => abort (ready true) 27
  | .short b home held => abort (ready b ++ terms home ++ reserve held) 30
  | .vault b home => success (ready b ++ terms home ++ deduct ++ [consumed])
  | .released b home =>
    success (ready b ++ terms home ++ deduct ++ [positive] ++
      compareAccounts (.field 59) .recipient ++
      transfer (.field 59) .recipient (.field 57) .qty ++ [consumed])
  | .minted b =>
    success (ready b ++ terms true ++ payment 2013 34 [.recipient,.field 57,.qty] ++ [consumed])

def spec : Path → Result
  | .register p => listing p
  | .unauthorized => abort proof 3
  | .denied b p => denied b p
  | .lock b p => lock b p
  | .finalize b p => finalize b p

def paths : List Path :=
  [.register .disabled,.register .duplicate,
   .register .domain,.register .low,
   .register .high,.register .treasury,
   .register .free,.register .paid,
   .unauthorized,.denied false .key,
   .denied false .owner,.denied false (.disabled false),
   .denied false (.disabled true),.denied false .paused,
   .lock false .duplicate,.lock false .zero,
   .lock false (.self false false),.lock false (.self true false),
   .lock false (.self false true),.lock false (.self true true),
   .lock false (.moved false false false),.lock false (.moved true false false),
   .lock false (.moved false true false),.lock false (.moved true true false),
   .lock false (.moved false false true),.lock false (.moved true false true),
   .lock false (.moved false true true),.lock false (.moved true true true),
   .lock false (.burned false),.lock false (.burned true),
   .finalize false .zero,.finalize false .used,
   .finalize false (.short false false false),.finalize false (.short true false false),
   .finalize false (.short false true false),.finalize false (.short true true false),
   .finalize false (.short false false true),.finalize false (.short true false true),
   .finalize false (.short false true true),.finalize false (.short true true true),
   .finalize false (.vault false false),.finalize false (.vault true false),
   .finalize false (.vault false true),.finalize false (.vault true true),
   .finalize false (.released false false),.finalize false (.released true false),
   .finalize false (.released false true),.finalize false (.released true true),
   .finalize false (.minted false),.finalize false (.minted true),
   .denied true .key,.denied true .owner,
   .denied true (.disabled false),.denied true (.disabled true),
   .denied true .paused,.lock true .duplicate,
   .lock true .zero,.lock true (.self false false),
   .lock true (.self true false),.lock true (.self false true),
   .lock true (.self true true),.lock true (.moved false false false),
   .lock true (.moved true false false),.lock true (.moved false true false),
   .lock true (.moved true true false),.lock true (.moved false false true),
   .lock true (.moved true false true),.lock true (.moved false true true),
   .lock true (.moved true true true),.lock true (.burned false),
   .lock true (.burned true),.finalize true .zero,
   .finalize true .used,.finalize true (.short false false false),
   .finalize true (.short true false false),.finalize true (.short false true false),
   .finalize true (.short true true false),.finalize true (.short false false true),
   .finalize true (.short true false true),.finalize true (.short false true true),
   .finalize true (.short true true true),.finalize true (.vault false false),
   .finalize true (.vault true false),.finalize true (.vault false true),
   .finalize true (.vault true true),.finalize true (.released false false),
   .finalize true (.released true false),.finalize true (.released false true),
   .finalize true (.released true true),.finalize true (.minted false),
   .finalize true (.minted true)]

set_option maxRecDepth 16384 in
theorem exhaustive (p : Path) : p ∈ paths := by
  cases p with
  | register r => cases r <;> decide +kernel
  | unauthorized => decide +kernel
  | denied b r =>
    cases r with
    | key | owner | paused => cases b <;> decide +kernel
    | disabled c => cases b <;> cases c <;> decide +kernel
  | lock b r =>
    cases r with
    | duplicate | zero => cases b <;> decide +kernel
    | self c d => cases b <;> cases c <;> cases d <;> decide +kernel
    | moved c d e => cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel
    | burned c => cases b <;> cases c <;> decide +kernel
  | finalize b r =>
    cases r with
    | zero | used => cases b <;> decide +kernel
    | short c d e => cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel
    | vault c d | released c d => cases b <;> cases c <;> cases d <;> decide +kernel
    | minted c => cases b <;> cases c <;> decide +kernel

end SoraSwap.CodeBridgeSpec
