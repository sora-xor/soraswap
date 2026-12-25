/- SPDX-License-Identifier: Apache-2.0 -/
import NativeBridgeRestart
import NativeBridgeFixture
import SoraSwap.BridgeVaultExample

/-!
A synthetic registry with two local keys sharing the native escrow.
The release starts from a pending burn in the native model. These values
exercise the accounting checks and do not establish a deployed binding.
-/
namespace SoraSwap.NativeBridgeExamples
open Iroha
open NativeBridgeBatch (Mandate Observation)
open NativeBridgeSteps (Tick Authentic review)
open NativeBridgeReserve (Receipt Backed held sumLocks)
open NativeBridgeLink (Registry vault)
open NativeBridgeFixture (env start finish released beneficiary escrow sink initial asset kusd)
open BridgeVaultExample (permit item registry opening closing balances unit)
set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def account (i : Fin 3) := if i = 0 then beneficiary else if i = 1 then escrow else sink

def layout (scope : Scope) : NativeScale.Layout 3 where
  id a := ⟨a⟩
  key a i := ⟨account i,⟨a⟩,scope⟩
  spec _ := ⟨some 9⟩
  definition _ _ := rfl
  distinct h := congrArg AssetDefId.id h
  separated := by
    intro _ i j eq
    have unique : ∀ i j, account i = account j → i = j := by decide +kernel
    exact unique i j (congrArg AssetKey.account eq)

def book : Registry 3 := ⟨registry,layout .global,10,[0,1],[7],
  fun n r => if n = 7 ∧ r = 3 then some 1 else none,
  fun burn => if burn = 56 then some 4 else none⟩
def mandate : Mandate 3 := ⟨permit,escrow,beneficiary,some sink⟩
def ticks : List (Tick Unit 3) := [.paid item finish]

theorem history : Authentic env start ticks :=
  .paid released (.nil _)

theorem checked : review book env opening start [mandate] ticks = (closing,true) := by
  apply NativeBridgeSteps.accepted.mpr
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  have bound : NativeBridgeBatch.matchesAll env [mandate] (NativeBridgeSteps.select start ticks) =
      true := by decide +kernel
  rw [NativeBridgeBatch.review,if_pos bound]
  exact BridgeVaultExample.posted

theorem receipt : Receipt book env finish opening closing mandate ⟨start,finish,item⟩ := by
  have path := (NativeBridgeSteps.verified history checked).1
  unfold ticks at path
  cases path with
  | paid one tail => cases tail; exact one

theorem matched : NativeScale.Matches book.layout opening.cash.ledger start.ledger := by
  constructor
  · intro a
    change initial.spec ⟨a⟩ = (layout .global).visible a (balances.policy a)
    by_cases h : a = 10 <;> simp [initial,NativeBridgeFixture.asset,h,
      NativeScale.Layout.visible,balances,layout]
  · intro a
    change initial.supply ⟨a⟩ = balances.supply a
    simp [initial,NativeBridgeFixture.asset,balances,unit]
  · intro a i
    change initial.amount ⟨account i,⟨a⟩,.global⟩ = balances.balance a i
    by_cases h : a = 10
    · subst a; revert i; decide +kernel
    · simp [Iroha.Ledger.amount,initial,NativeBridgeFixture.asset,h,balances]

theorem safe : Backed book opening start.ledger := by
  intro a
  by_cases eq : a = vault book 0
  · subst a; decide +kernel
  · have same : vault book 1 = vault book 0 := rfl
    change sumLocks book opening a [0,1] ≤ _
    simp [sumLocks,same,eq]

theorem solvent : Backed book closing finish.ledger ∧
    held book closing (vault book 0) = 2 * unit ∧
    ¬ NativeScale.Matches book.layout closing.cash.ledger finish.ledger :=
  ⟨(NativeBridgeWindow.preserves (NativeBridgeSteps.verified history checked).1 safe).1,
    rfl,NativeBridgeLink.stale receipt.binding receipt.localCall matched⟩

/-- The ticket decoder example and native retry identify the same
    ordinal and the same before and after books. -/
theorem position : BridgeCheckpoint.Position registry 10 opening [permit] [item]
    0 permit item opening closing :=
  ⟨rfl,.nil _,receipt.localCall⟩

theorem refreshed :
    let view := NativeBridgeSnapshot.refresh book env mandate closing.cash.ledger
    NativeScale.Matches book.layout view finish.ledger ∧ SoraSwap.Ledger.Backed view ∧
    view.balance 0 1 = 0 ∧ view.balance 10 0 = (10^9 - 7) * 10^19 ∧
    view.balance 10 1 = 2 * unit ∧ view.balance 10 2 = 7 * 10^19 := by
  refine ⟨NativeBridgeSnapshot.matched receipt matched,
    (NativeBridgeSnapshot.backed_iff receipt matched BridgeVaultExample.funded).mpr ?_,?_⟩
  · decide +kernel
  · decide +kernel

/-- A quiet ending balance alone is insufficient. Here the second tick
    restores the opening ledger while retaining the release marker.
    This is a model transition allowed by Moves.other. -/
def restored : NativeBridgeSteps.Snapshot Unit := {finish with ledger := initial}
def hidden : List (Tick Unit 3) := [.other finish,.other restored]

theorem omitted :
    Authentic env start hidden ∧
    (NativeBridgeSteps.finish start hidden).ledger = start.ledger ∧
    review book env opening start [] hidden = (opening,false) := by
  refine ⟨.other released.moves (.other (.other rfl rfl) (.nil _)),rfl,?_⟩
  have fail : NativeBridgeSteps.track book env start [] hidden = false := by decide +kernel
  simp [review,fail]

def passes (b : Registry 3) (m : Mandate 3) :=
  (review b env opening start [m] ticks).2

theorem rejected :
    passes {book with route := fun _ rev => if rev = 2 then some 1 else none} mandate = false ∧
    passes {book with message := fun _ => some 5} mandate = false ∧
    passes {book with layout := layout (.dataspace ⟨1⟩)} mandate = false ∧
    passes {book with keys := [1]} mandate = false ∧
    passes {book with keys := [0,0]} mandate = false ∧
    passes book {mandate with escrow := sink} = false ∧
    passes book {mandate with beneficiary := sink} = false ∧
    passes book {mandate with sink := none} = false ∧
    (review book env closing start [mandate] ticks).2 = false ∧
    (review book env opening start [mandate,mandate] ticks).2 = false := by decide +kernel

/-- The registry must cover the payout's network, and every network it
    covers must pay its XOR, even with no mandates. Networks 7 and 8 pay
    XOR in the fixture and network 9 pays KUSD. -/
theorem networks :
    passes {book with networks := [7,8]} mandate = true ∧
    passes {book with networks := [8]} mandate = false ∧
    passes {book with networks := [7,9]} mandate = false ∧
    passes {book with networks := []} mandate = false ∧
    (review book env opening start [] []).2 = true ∧
    (review {book with networks := [9]} env opening start [] []).2 = false ∧
    (review {book with networks := []} env opening start [] []).2 = false := by decide +kernel

/-- The same burn, released by a route that pays KUSD from an escrow
    holding both assets. -/
def kusdEnv : Iroha.Isi.Governance.Sccp.Env Unit := {env with
  kernel := ⟨fun _ _ _ _ _ src dst _ => some ⟨src,dst,[],()⟩⟩
  asset := fun network => if network = 7 then kusd else asset}

def kusdStart : NativeBridgeSteps.Snapshot Unit := {start with ledger := {initial with
  spec := fun d => if d = asset ∨ d = kusd then some ⟨some 9⟩ else none
  bal := fun k => if k = ⟨escrow,asset,.global⟩ ∨ k = ⟨escrow,kusd,.global⟩ then some (3 * 10^28) else none
  supply := fun d => if d = asset ∨ d = kusd then 3 * 10^28 else 0}}

def kusdRetry := Iroha.Isi.Governance.Sccp.Settle.exec kusdEnv NativeBridgeFixture.wire beneficiary
  (.inbound NativeBridgeFixture.payout.burn)

def kusdFinish : NativeBridgeSteps.Snapshot Unit :=
  match kusdRetry.run kusdStart with
  | .ok (_,v) => v
  | .error _ => kusdStart

theorem kusdReleased :
    NativeBridgePayout.Release kusdEnv kusdStart NativeBridgeFixture.payout kusdFinish := by
  have applied : kusdRetry.run kusdStart = .ok ((),kusdFinish) := by
    have success : (kusdRetry.run kusdStart).isOk = true := by decide +kernel
    unfold kusdFinish
    cases h : kusdRetry.run kusdStart with
    | error err => rw [h] at success; contradiction
    | ok pair => cases pair; rfl
  exact ⟨.retry (wire := NativeBridgeFixture.wire) (who := beneficiary) applied,
    by decide +kernel,by decide +kernel⟩

/-- The local batch review never sees the native asset. It retires one XOR
    of reserves although the escrow's XOR did not move and it paid KUSD.
    The registry review refuses the interval, with or without a catalog
    that admits the KUSD network. -/
theorem kusdRefused :
    let pair : Observation Unit 3 := ⟨kusdStart,kusdFinish,item⟩
    NativeBridgeBatch.review kusdEnv registry 10 opening [mandate] [pair] = (closing,true) ∧
    closing.cash.locked permit.key + unit = opening.cash.locked permit.key ∧
    NativeBridgeBatch.debits asset [mandate] [pair] permit.key = 0 ∧
    NativeBridgeBatch.debits kusd [mandate] [pair] permit.key = unit ∧
    (review {book with networks := [8]} kusdEnv opening kusdStart [mandate] [.paid item kusdFinish]).2 = false ∧
    (review book kusdEnv opening kusdStart [mandate] [.paid item kusdFinish]).2 = false := by
  intro pair
  refine ⟨?_,by decide +kernel⟩
  have bound : NativeBridgeBatch.matchesAll kusdEnv [mandate] [pair] = true := by decide +kernel
  rw [NativeBridgeBatch.review,if_pos bound]
  exact BridgeVaultExample.posted

/-- The ordinary mandate comparison can succeed for a different local
    account assignment. The cross-ledger review requires the exact key. -/
def exchange (i : Fin 3) : Fin 3 := if i = 1 then 0 else if i = 0 then 1 else i

def swapped : NativeScale.Layout 3 where
  id := (layout .global).id
  key a i := (layout .global).key a (exchange i)
  spec := (layout .global).spec
  definition _ _ := rfl
  distinct := (layout .global).distinct
  separated := by
    intro a i j h
    have unique : ∀ i j, exchange i = exchange j → i = j := by decide +kernel
    exact unique i j ((layout .global).separated h)

theorem otherVault :
    NativeBridgeBatch.review env registry 10 opening [mandate] [⟨start,finish,item⟩] = (closing,true) ∧
    passes {book with layout := swapped} mandate = false :=
  ⟨(NativeBridgeSteps.accepted.mp checked).2.2,by decide +kernel⟩

def charged := {env with kernel := ⟨fun _ _ _ _ _ src dst _ =>
  some ⟨src,dst,[⟨src,dst,1⟩],()⟩⟩}

theorem extraCharge :
    NativeBridgeCredits.check charged mandate ⟨start,finish,item⟩ = false := by decide +kernel

open NativeBridgeCertificate (certify Listed)

theorem listed : Listed opening [0,1] := by
  intro k pos
  by_cases first : k = 0
  · simp [first]
  by_cases second : k = 1
  · simp [second]
  simp [opening,first,second] at pos

theorem certified : certify book env opening [0,1] start [mandate] ticks = (closing,true) := by
  apply (NativeBridgeCertificate.accepted listed).mpr
  exact ⟨fun k _ => listed k,safe,NativeBridgeRefresh.check_iff.mp (by decide +kernel),checked⟩

theorem sharedVault (i : Nat) :
    let count := (NativeBridgeSteps.select start (ticks.take i)).length
    let view := NativeBridgeRefresh.replay book env opening.cash.ledger ([mandate].take count)
    SoraSwap.Ledger.Backed view ∧ ∃ z,
      NativeBridgeSteps.Trace book env finish opening start ([mandate].take count) (ticks.take i) z ∧
      z.cash.locked 0 + z.cash.locked 1 ≤ view.balance 10 1 := by
  obtain ⟨z,h,_,_,backed,all⟩ := NativeBridgeCertificate.prefixes listed history certified
    (by exact True.intro) matched BridgeVaultExample.funded i
  have enough := all 1 [0,1] (by decide) (fun _ _ => rfl)
  refine ⟨backed,z,h,?_⟩
  change z.cash.locked 0 + (z.cash.locked 1 + 0) ≤ _ at enough
  exact enough

/-- Exclude only the fee destination from the native account map. -/
def partialView : NativeScale.Layout 3 where
  id a := ⟨a⟩
  key a i := ⟨account i,⟨a⟩,if i = 2 then .dataspace ⟨1⟩ else .global⟩
  spec _ := ⟨some 9⟩
  definition _ _ := rfl
  distinct h := congrArg AssetDefId.id h
  separated := by
    intro _ i j eq
    have unique : ∀ i j, account i = account j → i = j := by decide +kernel
    exact unique i j (congrArg AssetKey.account eq)

def incomplete := {book with layout := partialView}
def excess : BridgeRetirement.Book 3 :=
  {opening with cash :=
    {opening.cash with locked := fun k => if k = 1 then unit + 1 else opening.cash.locked k}}

theorem missingFee : passes incomplete mandate = true ∧
    NativeBridgeRefresh.deficit incomplete env [mandate] = 7 * 10^19 ∧
    (certify incomplete env opening [0,1] start [mandate] ticks).2 = false := by decide +kernel

theorem badOpening :
    passes {book with keys := [0]} mandate = true ∧
    (certify {book with keys := [0]} env opening [0,1] start [mandate] ticks).2 = false ∧
    (review book env excess start [mandate] ticks).2 = true ∧
    (certify book env excess [0,1] start [mandate] ticks).2 = false := by decide +kernel

theorem initialReady : BridgeRestart.Ready registry [0,1] opening := by
  refine ⟨BridgeVaultExample.funded,by decide,fun k pos => ⟨listed k pos,rfl⟩,?_⟩
  intro a
  by_cases hit : a = 10
  · subst a; decide +kernel
  · have diff := Ne.symm hit
    intro i
    simp [BridgeRestart.keys,registry,diff]

def nextBook := NativeBridgeRestart.checkpoint book env opening closing [mandate]

theorem ready :
    BridgeRestart.Ready registry [0,1] nextBook ∧
    NativeScale.Matches book.layout nextBook.cash.ledger finish.ledger ∧
    nextBook.cash.consumed 4 = true ∧ nextBook.burns = [56] ∧
    BridgeRetirement.review (Settlement.settle registry) registry 10 nextBook
      [permit] [item] = (nextBook,false) := by
  have ok := NativeBridgeRestart.verified initialReady history certified True.intro matched
  exact ⟨ok.1,ok.2,rfl,rfl,rfl⟩

end SoraSwap.NativeBridgeExamples

open Lean in
run_elab do
  for name in #[
      `SoraSwap.NativeBridgeExamples.history,
      `SoraSwap.NativeBridgeExamples.checked,
      `SoraSwap.NativeBridgeExamples.receipt,
      `SoraSwap.NativeBridgeExamples.matched,
      `SoraSwap.NativeBridgeExamples.safe,
      `SoraSwap.NativeBridgeExamples.solvent,
      `SoraSwap.NativeBridgeExamples.position,
      `SoraSwap.NativeBridgeExamples.refreshed,
      `SoraSwap.NativeBridgeExamples.omitted,
      `SoraSwap.NativeBridgeExamples.rejected,
      `SoraSwap.NativeBridgeExamples.networks,
      `SoraSwap.NativeBridgeExamples.kusdReleased,
      `SoraSwap.NativeBridgeExamples.kusdRefused,
      `SoraSwap.NativeBridgeExamples.otherVault,
      `SoraSwap.NativeBridgeExamples.extraCharge,
      `SoraSwap.NativeBridgeExamples.listed,
      `SoraSwap.NativeBridgeExamples.certified,
      `SoraSwap.NativeBridgeExamples.sharedVault,
      `SoraSwap.NativeBridgeExamples.missingFee,
      `SoraSwap.NativeBridgeExamples.badOpening,
      `SoraSwap.NativeBridgeExamples.initialReady,
      `SoraSwap.NativeBridgeExamples.ready] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

