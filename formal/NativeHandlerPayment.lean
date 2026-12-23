/- SPDX-License-Identifier: Apache-2.0 -/
import NativeHandlerSegments
import NativeOwnerPayment

/-!
Run the Iroha transfer handler for the same opening ledger, payer,
destination and whole-unit quantity as the signed cover example. The
family tables and codec observations below are synthetic inputs. No
wallet charges, admission fees or private custody rules are active.
-/
namespace SoraSwap.NativeHandlerPayment

open Iroha Iroha.Isi.Asset Iroha.Isi.Asset.Numeric
open NativeFunding (initial payer vault transfer)
open SignedFunding (unit)
open NativeHandlerSegments (Grant Segmented Posting)

private def empty {α β : Type} (_ : α) : Option β := none
private def missing {α β : Type} (_ : α) : Except Err (Option β) := .ok none
private def absent {α β : Type} (_ : α) : Uid.Cell β := .absent
private def no {α : Type} (_ : α) := false
private def yes {α : Type} (_ : α) := true
private def zero {α : Type} (_ : α) : Nat := 0
private def issuer (_ : AssetDefId) := payer.account

private def controls : Controls.State where
  owner d := if d = payer.definition then some (issuer d) else none
  now := 103
  genesis := false
  label := empty
  directory := ⟨empty, empty, [], fun _ => missing, empty, empty⟩
  raw := missing

private def indices : Maintenance.Indices where
  keys := [payer]
  holder pair := decide (pair = (payer.definition, payer.account))
  nonzero pair := decide (pair = (payer.definition, payer.account))
  partition k := decide (k = payer)
  count d := if d = payer.definition then 1 else 0
  domain := empty
  domainAsset := no
  metadata := empty
  mutations := 0

private def maintenance : Maintenance.State where
  controls := controls
  now := 103
  height := 1
  wallets := missing
  registry := .ok none
  reserve _ := missing
  hashes := ⟨0, Nat.add, fun _ => .ok 0, fun _ => .ok 0, fun _ _ _ => .ok 0, fun _ => .ok 0⟩
  evidence := ⟨missing, missing, empty, empty, ⟨.ok none, missing⟩⟩
  closedThrough := .ok none
  frontier := missing
  indices := indices
  credits := []
  transcripts := []

private def admission : Admission.State where
  policy := .ok none
  createdTx := 0
  createdBlock := 0
  accountClass a := if a = payer.account then .singleKey (some 1) else .multisig
  allowedAlgorithms := .ok [1]
  complianceRole := ⟨0⟩
  serviceClosure := none
  referenceClosure := 0
  implicitMetadata := no
  permissionCacheDirty := no

private def uid : Uid.State where
  owner := issuer
  global := yes
  policies := absent
  bindings := absent
  institutions := absent
  systems := absent
  readers := absent
  enrollments := absent
  escrows := []
  assetKeys d := if d = payer.definition then [payer] else []
  contractInstances := no
  contractSubjects := empty
  subject _ := payer.account
  height := 1
  encPolicy := yes
  encBinding := yes
  encSystem := yes
  encReader := yes
  encEnrollment := yes

private def retail : RetailDay.Tables :=
  ⟨none, none, empty, no, empty, 103, absent, [], yes, zero, fun _ => no⟩

private def custody : Custody where
  bonds := empty
  vaults := no
  games := empty
  sessions := empty
  amx := none
  escrows := []
  vpn := []
  sccpRoutes := []
  fxAccounts := .ok []
  soraReserve := .ok none
  kagemushaIndex := missing
  kagemushaRegistrations := missing
  stake := empty
  funding := .ok none
  challenges := []
  challengeKey := zero
  challengeRows := missing

private def routing : Routing.State where
  nowMs := 103
  selectorHash := zero
  deriveSpace := empty
  canonicalName := some

private def identity : Fi.State :=
  ⟨issuer, yes, empty, empty, empty, empty, no, empty, [], empty,
    empty, empty, empty, AccountId.mk, empty, empty, empty, empty, yes⟩

private def observation : Fi.Observation where
  toState := identity
  wordMax := 2^64 - 1
  ceiling := 65536
  height := 1
  time := 103
  network := 1
  blockHashes := empty
  receipts := empty
  bindingForAddress := empty
  bindingFrameSize := empty
  handshake := none
  handshakeDeferred := false
  addressSpace := empty
  receiptSize := empty
  receiptHash := empty
  targetSize := empty
  snapshotSize := empty
  snapshotHash := empty
  accountSize := empty
  accountCopies := yes
  addressCopies := yes
  policyFrameSize := empty
  offRampFrameSize := empty
  policyHash := empty
  instructionHash := empty
  purposeEncodes _ _ := yes
  sellerIndex _ := []
  appliedTranscripts := zero
  pendingCalls := []

/-- A single ordinary transaction has reserved an empty journal slot.
    Measurements of encoded lengths and hash outputs are model inputs. -/
private def transcript : Transcript.State :=
  let limit : Transcript.Usage := ⟨1, 1, 1, 1024, 1024, 1024⟩
  let entry : Transcript.Entry := ⟨1, 0, none, {entries := 1}, false⟩
  let pool : Transcript.Pool := ⟨[entry], limit, limit, limit, 1⟩
  let quota : Transcript.Quota :=
    ⟨fun kind => if kind = .ordinary then some pool else none, false, none, false, none, false⟩
  let codec : Transcript.Codec := ⟨AccountId.id, fun _ hash => hash, fun _ => some 128,
    fun _ _ => some 256⟩
  ⟨codec, some 1, none, none, none, empty, 1, 1, 0, quota, fun _ => [], [], .healthy false empty⟩

def family : Numeric.State where
  maintenance := maintenance
  admission := admission
  uid := uid
  activity := ⟨fun _ => [], absent, yes⟩
  retail := retail
  custody := custody
  routing := routing
  issuerUsage := ⟨1, empty, no, empty, fun _ => empty⟩
  payment := ⟨[], false, .ok none, ⟨AccountId.mk, fun a =>
    if a = payer.account then some 1 else none⟩, 1, 103, []⟩
  fi := observation
  callHash := some 1
  sameSubject _ := []
  privacy _ := ⟨.transparent, none⟩
  mintability _ := .never
  mintCache := empty
  lastMint := none
  admissionBinding _ _ _ := empty
  linkedBinding := empty
  transcript := transcript

def world : W := ⟨initial, ⟨fun _ => [], fun _ => [], empty⟩, family⟩
def payment := Transfer.exec payer.account payer vault.account unit

def occurrence : Transcript.Occurrence :=
  Transcript.mkOcc family.transcript.codec payer.account 1
    [{src := payer.account, dst := vault.account, asset := payer.definition, amount := unit,
      srcBefore := unit, srcAfter := 0, dstBefore := 0, dstAfter := unit}]

private def observed (u : W) :=
  let idx := u.fam.maintenance.indices
  (u.fam.transcript.pending, idx.keys, idx.count payer.definition, idx.partition payer,
    idx.partition vault)

set_option maxRecDepth 6144 in
private theorem computed :
    (payment.run world).toOption.map (fun x => observed x.2) =
      some ([occurrence], [vault], 1, false, true) ∧
    payment.trace world = [transfer] := by decide +kernel

private theorem singleton {r : NativeEffects.Segment} (eq : r.trace = [transfer]) :
    r = ⟨[], transfer, []⟩ := by
  rcases r with ⟨prior, op, later⟩
  simp [NativeEffects.Segment.trace, List.append_eq_singleton_iff] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  rfl

/-- The full handler accepts and stages this very movement in the ordinary
    transcript. Its ledger trace contains no auxiliary writes. -/
theorem executed :
    ∃ u : W, payment.run world = .ok ((),u) ∧ payment.trace world = [transfer] ∧
      Posting payment world u ⟨[], transfer, []⟩ ∧
      u.fam.transcript.pending = [occurrence] ∧ u.fam.maintenance.indices.keys = [vault] ∧
      u.fam.maintenance.indices.count payer.definition = 1 ∧
      u.fam.maintenance.indices.partition payer = false ∧
      u.fam.maintenance.indices.partition vault = true ∧
      u.ledger.bal payer = none ∧ u.ledger.bal vault = some unit ∧
      u.ledger.supply payer.definition = unit := by
  obtain ⟨seen, events⟩ := computed
  cases ok : payment.run world with
  | error _ => simp [ok, Except.toOption] at seen
  | ok result =>
    obtain ⟨⟨⟩,u⟩ := result
    simp only [ok, Except.toOption, Option.map_some, Option.some.injEq, observed,
      Prod.mk.injEq] at seen
    obtain ⟨pending, keys, size, removed, installed⟩ := seen
    obtain ⟨r, post, actual⟩ := NativeHandlerSegments.posting (.send ..) ok
    have run := run_replay ok
    rw [events] at run
    rw [singleton (actual.symm.trans events)] at post
    exact ⟨u,rfl,events,post,pending,keys,size,removed,installed,NativeFunding.final_balances run⟩

theorem runs : ∃ v, Segmented initial [⟨[], transfer, []⟩] v := by
  obtain ⟨u, ok, events, post, _⟩ := executed
  have one : Grant initial ⟨[], transfer, []⟩ u.ledger := .issued (.send ..) ok post events
  exact ⟨_, .cons one (.empty _)⟩

/-- Equality of replay results identifies the handler's final ledger with
    the one used by the signed principal receipt. -/
theorem of_replay {v : Ledger} (ok : replay [transfer] initial = .ok v) :
    Segmented initial [⟨[], transfer, []⟩] v := by
  obtain ⟨w, rows⟩ := runs
  have actual : replay [transfer] initial = .ok w := rows.replayed
  cases ok.symm.trans actual
  exact rows

end SoraSwap.NativeHandlerPayment

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeHandlerPayment.executed, `SoraSwap.NativeHandlerPayment.runs,
      `SoraSwap.NativeHandlerPayment.of_replay] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked full transfer handler, transcript, indices and signed payment replay"
