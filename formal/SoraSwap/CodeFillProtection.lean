/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFillVisibility

/-!
Compare complete payment observations when key-dependent scratch inputs
vary. The optional diagnostic output appends relative read offsets in
decimal. Scan those bytes together with the payment and its surroundings.
Never include the allocation address in this rendering.
-/
namespace SoraSwap.CodeFillProtection
open CodePolicy (Loaded)
open CodePoolBundle (Checked)
open CodeRouteAttribution (History Source)
open CodePoolSettlement (Result venue)
open CodePoolExecution (Snapshot)
open CodeQuoteEval (Inputs)
open CodeBinWalk (Trace)
open CodeBinTranscript (Row)
open CodePoolApproval (caller)
open CodePoolPrivacy (Chunks projected passes)
open CodeFillVisibility (disclose captured)
open CodePublicFrame (Names)
open FillHeap (Heap Allocated)
open FillReader (Reg)
open CodeRoutePublication (Safe)
open MultiSigner (events)
open CanonicalRequest (Bytes)
open Privacy (Secrets)

variable {p : SignerTimeline.Population} {n : Nat} {h : History p n}
  {x router : Loaded} {s : Source p n} {u z : SwapHistory.State n} {host : CodeBinEval.Host}
  {e : Inputs} {t : Trace} {rows : List Row}
  {names : Names n} {scope : String} {prior later : Chunks}
  {c : ResponseTokens.Codecs} {creds : ClientEcho.Credentials}
  {idle : List Nat} {texts : List String}

def offsets (xs : List Nat) : Chunks :=
  xs.map fun x => (true,ClientEcho.utf8 (toString x))

def diagnostic (t : Trace) := offsets (List.range' 16 (4*t.changes.length) 8)

def output (x : Loaded) (h : History p n) (s : Source p n) (u : SwapHistory.State n)
    (e : Inputs) (handle : Trace → Nat) (old : Heap) (r : Reg)
    (names : Names n) (scope : String) (prior later : Chunks) :=
  (disclose x h s u e handle old r names scope).map fun (fields,addresses) =>
    prior ++ fields ++ (offsets addresses ++ later)

theorem observed (image : Checked x) (result : Result x router host h s u z t rows)
    (snap : Snapshot (venue h s) e (caller (venue h s) s.route s.amounts))
    (handle : Trace → Nat) (old : Heap) (r : Reg) (region : Allocated (handle t))
    (names : Names n) (scope : String) (prior later : Chunks) :
    output x h s u e handle old r names scope prior later =
      some (prior ++ projected h s names scope ++ (diagnostic t ++ later)) := by
  rw [output,captured image result snap handle old r region]
  rfl

theorem independent (image : Checked x) (result : Result x router host h s u z t rows)
    (env : Secrets → Inputs) (handle : Secrets → Trace → Nat)
    (old : Secrets → Heap) (regs : Secrets → Reg)
    (snap : ∀ k, Snapshot (venue h s) (env k) (caller (venue h s) s.route s.amounts))
    (region : ∀ k, Allocated (handle k t))
    (names : Names n) (scope : String) (prior later : Chunks) (a b : Secrets) :
    output x h s u (env a) (handle a) (old a) (regs a) names scope prior later =
      output x h s u (env b) (handle b) (old b) (regs b) names scope prior later := by
  rw [observed image result (snap a) _ _ _ (region a),observed image result (snap b) _ _ _ (region b)]

theorem protectedOutput (image : Checked x) (result : Result x router host h s u z t rows)
    (snap : Snapshot (venue h s) e (caller (venue h s) s.route s.amounts))
    (handle : Trace → Nat) (old : Heap) (r : Reg) (region : Allocated (handle t))
    (ok : passes h s names scope prior (diagnostic t ++ later) c creds idle texts = true)
    {decode : Bytes → Option String} {prod : Bool} {first second : KeyContinuity.Reading}
    {key : String} {user : Nat} {out : KeyContinuity.Export}
    (loaded : KeyContinuity.Loaded decode prod first second key s.delivery)
    (clock : KeyContinuity.SameClock first second)
    (written : KeyContinuity.Published user key out) (source : creds.privateKey = decode first.raw) :
    ∃ files, output x h s u e handle old r names scope prior later = some files ∧
      let raw := (files.map Prod.snd).flatten
      Safe p s.approval.ticket.key c texts raw ∧ Safe p s.profile c texts raw ∧
      (∀ i, CredentialBinding.Uses (events h.steps) i ∨ i ∈ idle → Safe p i c texts raw) ∧
      SigningKeys.Projection.parse .secret (ClientEcho.Projection.signerKey key) =
        some (p.secret s.approval.ticket.key) ∧
      PrivateRecordPrivacy.TextSafe (p.secret s.approval.ticket.key) raw ∧
      ∀ view ∈ [raw,OutputEscapes.decode raw],
        ¬ List.IsInfix (KeyContinuity.written out) view ∧
        ¬ List.IsInfix (SigningBoundary.der (p.secret s.approval.ticket.key)) view := by
  obtain ⟨fields,exactly,safe,signer,all⟩ :=
    CodePoolPrivacy.protectedOutput result.toPayment snap handle ok
  have same := CodePoolPrivacy.rendered result.toPayment snap handle names scope
  obtain rfl := Option.some.inj (same.symm.trans exactly)
  exact ⟨_,observed image result snap handle old r region _ _ _ _,safe,signer,all,
    WriterKey.protectedOutput result.signed loaded clock written source
      (PrivateCoverage.scan_iff.mp ok).2⟩

end SoraSwap.CodeFillProtection
