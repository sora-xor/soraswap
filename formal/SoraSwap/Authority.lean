/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BrowserIdentity
import SoraSwap.I105Readings
import SoraSwap.SignerDiagnostics

/-!
Bind the CLI's untrusted output for a recognized Ed25519 signing key to
the exact account ID computed by the request signer. The native side uses
the checksum and byte decoder with its own discriminant and its separately
loaded key. No equality of the two discriminants or keys is assumed.
-/
namespace SoraSwap.Authority

open SigningBoundary (Seed)
open SignerDiagnostics (Run Flags)
open SignerDiagnostics.Projection (convert load)
open SignerCommitment (Collision)
open SignerCommitment.Projection (Key account ed binds)
open I105Readings.Projection (decode)
open BrowserSubmission (Delivery)

namespace Projection

def authority (chain : UInt16) (pk : Seed) :=
  I105.Projection.render chain (AccountHeader.identifier pk.val)

/-- The public key parser is the same as the one used at signing. A
    mismatch uses the existing generic conversion failure. -/
def accept (pub : String) (chain : UInt16) (line : String) : Bool :=
  match SigningKeys.Projection.parse .verification pub with
  | none => true
  | some pk => line == authority chain pk

def checked (pub : String) (chain : UInt16) (run : Run) : Run :=
  match run with
  | .finished code lines _ =>
    match lines.reverse with
    | [] => run
    | last :: _ =>
      if code = 0 ∧ accept pub chain last = false then .finished 1 [] "" else run
  | _ => run

def readBinding (pub : String) (chain : UInt16) (p : Flags) (r : Run) :=
  load p (.parsed (checked pub chain r))

end Projection

open Projection

variable {pk : Seed} {s pub : String} {chain other : UInt16}

theorem read_iff :
    decode chain s = account AccountHeader.blake (ed pk) ↔ s = authority chain pk := by
  rw [SignerCommitment.header_derivation, I105Readings.decode_eq, I105Payload.native_iff,
    and_iff_right (I105.ed_valid _), eq_comm]
  rfl

theorem agree {q : Seed} (same : authority chain pk = authority other q) :
    chain = other ∧ (pk = q ∨ Collision AccountHeader.blake (ed pk) (ed q)) := by
  obtain ⟨network, identifier⟩ := I105.unique (I105.ed_valid pk.val) (I105.ed_valid q.val) same
  have h := SignerCommitment.header_derivation pk
  rw [identifier] at h
  refine ⟨network, (SignerCommitment.agreement h (SignerCommitment.header_derivation q)).2.imp_left ?_⟩
  intro keys
  exact Subtype.ext (congrArg Key.payload keys)

/-- Native acceptance on a key-derived authority is equivalent to the
    expected chain and a successful account lookup. This covers failures
    too, before any browser delivery is assumed. -/
theorem binding_iff {borrowed : Option Key} :
    binds AccountHeader.blake (decode other (authority chain pk)) borrowed = true ↔
    other = chain ∧ ∃ key, borrowed = some key ∧
      account AccountHeader.blake key = some (AccountHeader.identifier pk.val) := by
  rw [SignerCommitment.bound_iff, I105Readings.decode_eq, I105Payload.native_eq]
  constructor
  · rintro ⟨key, id, found, parsed, matched⟩
    obtain ⟨same, rfl⟩ := (I105.parse_render_iff (I105.ed_valid pk.val)).mp parsed
    exact ⟨same, key, found, matched⟩
  · rintro ⟨rfl, key, found, matched⟩
    exact ⟨key, _, found, I105.round_trip _ (I105.ed_valid _), matched⟩

/-- Every chain and verification key admits the matching native check.
    No other chain can accept it, even with the correct key. -/
theorem matching (pk : Seed) (chain other : UInt16) :
    binds AccountHeader.blake (decode other (authority chain pk)) (some (ed pk)) =
      decide (other = chain) := by
  rw [Bool.eq_iff_iff, binding_iff, decide_eq_true_eq]
  exact ⟨And.left, fun h => ⟨h, ed pk, rfl, SignerCommitment.header_derivation pk⟩⟩

theorem converted (r : Run)
    (parsed : SigningKeys.Projection.parse .verification pub = some pk) :
    (convert (checked pub chain r)).1 = some s ↔
    (convert r).1 = some s ∧ s = authority chain pk := by
  cases r with
  | finished code lines stderr =>
    by_cases status : code = 0
    · subst code
      cases h : lines.reverse with
      | nil => simp [checked, convert, h]
      | cons last xs =>
        by_cases same : last = authority chain pk
        · simp [checked, h, accept, parsed, convert, same, eq_comm]
        · simp [checked, h, accept, parsed, convert, same]
          grind
    · cases h : lines.reverse <;> simp [checked, h, status, convert]
  | _ => simp [checked, convert]

/-- Any rejected final line has exactly the public result of a failed
    converter, independent of its contents and any preceding output. -/
theorem rejected (p : Flags) (lines : List String) (err : String)
    (parsed : SigningKeys.Projection.parse .verification pub = some pk)
    (mismatch : s ≠ authority chain pk) :
    readBinding pub chain p (.finished 0 (lines ++ [s]) err) =
    load p (.parsed (.finished 1 [] "")) := by
  simp [readBinding, checked, accept, parsed, mismatch]

theorem load_exact (p : Flags) (lines : List String) (err : String)
    (real : p.publicPlaceholder = false)
    (parsed : SigningKeys.Projection.parse .verification pub = some pk)
    (requested : p.requested = none ∨ p.requested = some (authority chain pk)) :
    readBinding pub chain p (.finished 0 (lines ++ [authority chain pk]) err) =
      .ok (SignerDiagnostics.Projection.finish p (some (authority chain pk)) none) := by
  rcases requested with h | h <;>
    simp [readBinding, checked, accept, parsed, load, convert, SignerDiagnostics.Projection.bind, real, h]

theorem loaded {p : Flags} {r : Run} {warnings : List String}
    (real : p.publicPlaceholder = false)
    (parsed : SigningKeys.Projection.parse .verification pub = some pk)
    (success : readBinding pub chain p r = .ok (some s, warnings)) :
    (convert r).1 = some s ∧ s = authority chain pk ∧
      (p.requested = none ∨ p.requested = some s) := by
  have raw : (convert (checked pub chain r)).1 = some s ∧
      (p.requested = none ∨ p.requested = some s) := by
    simp only [readBinding, load, SignerDiagnostics.Projection.bind, real,
      Bool.false_eq_true, ite_false, SignerDiagnostics.Projection.finish] at success
    cases h : p.requested <;> simp [h] at success <;> grind
  exact ⟨(converted r parsed |>.mp raw.1).1, (converted r parsed |>.mp raw.1).2, raw.2⟩

variable {c : SignedCalls.Context} {d : Delivery c} {borrowed : Option Key}

structure Exact (d : Delivery c) (cliChain nativeChain : UInt16) (borrowed : Option Key) : Prop where
  discriminant : cliChain = nativeChain
  selected : d.exchange.selected = authority cliChain c.pk
  wire : d.wire.fields "authority" = some (authority cliChain c.pk)
  network : d.input.call.network = d.exchange.nativeNetwork
  controller : SignatureEncoding.decode d.wire.headers.publicKey = some c.pk.val
  identifier : decode nativeChain d.exchange.selected = some (AccountHeader.identifier c.pk.val)
  header : d.wire.headers.account = AccountHeader.encode c.pk.val
  agreement : ∃ key, borrowed = some key ∧ key.curve = 1 ∧
    account AccountHeader.blake key = some (AccountHeader.identifier c.pk.val) ∧
    (key = ed c.pk ∨ Collision AccountHeader.blake (ed c.pk) key)

/-- Successful native verification forces the converter and native parser
    to use the same chain. This does not infer the network hash from it. -/
theorem delivered
    (cli : d.input.prep.raw.scope.account = authority chain c.pk)
    (verifier : d.exchange.keyBound =
      binds AccountHeader.blake (decode other d.exchange.selected) borrowed) :
    Exact d chain other borrowed := by
  obtain ⟨_, bound⟩ := BrowserSubmission.submitted d
  have selected := bound.selected.trans cli
  obtain ⟨_, _, _, keyBound, _⟩ :=
    Privacy.intent_before_signature _ _ _ _ _ _ _ _ _ _ _ _ d.exchange.native d.exchange.reached
  rw [verifier, selected] at keyBound
  have same := (binding_iff.mp keyBound).1
  subst other
  obtain ⟨wire, network, controller, _, _, identifier, header, key, found, made, result⟩ :=
    BrowserIdentity.delivered (d := d) (read_iff.mpr cli) verifier
  have curve := (SignerCommitment.agreement (SignerCommitment.header_derivation c.pk) made).1
  exact ⟨rfl, selected, wire.trans (congrArg some selected), network, controller, identifier,
    header, key, found, curve.symm, made, result⟩

/-- The converter need not be trusted to output a public account. Even
    arbitrary stdout must pass the check for a successful signed delivery. -/
theorem from_loader {p : Flags} {r : Run} {warnings : List String}
    (real : p.publicPlaceholder = false)
    (success : readBinding d.input.pub chain p r =
      .ok (some d.input.prep.raw.scope.account, warnings))
    (verifier : d.exchange.keyBound =
      binds AccountHeader.blake (decode other d.exchange.selected) borrowed) :
    Exact d chain other borrowed := by
  exact delivered (loaded real d.input.controller success).2.1 verifier

end SoraSwap.Authority
