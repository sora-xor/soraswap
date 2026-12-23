/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMoveHistory
import SoraSwap.CodeRoutePublication

/-!
Modeled disclosure of helper receipts. The scan covers a complete
rendering, including prior and following chunks. The projection includes
the failed call and its intermediate publications even after rollback.
-/
namespace SoraSwap.CodeMoveRelease
open CodeMoveSpec (Call Host)
open CodeMoveReceipt (Item Receipt)
open CodeMoveImage (Bundle)
open CodeMoveHistory (reports walk)
open CodePublicFrame (Names)
open CodeRoutePublication (Safe)
open CodePolicy (Loaded)
open ClientEcho (Credentials utf8)
open ResponseTokens (Codecs)
open SignerTimeline (Population)
open SigningFiles (Bytes)
open Ledger (Admit State)
open PrivateCoverage (scan)

abbrev Chunks := List (Bool × Bytes)

variable {n : Nat} {p : Population} {images : List Loaded} {auth : Admit n} {h : Host}
  {s : State n} {xs : List (Call n)} {render : Receipt n → Chunks}
  {prior later chunks : Chunks} {c : Codecs} {creds : Credentials}
  {idle : List Nat} {texts : List String} {es : List (SignerTimeline.Event p)}

def fields (names : Names n) : Item n → List String
  | .account id => [names.account id]
  | .asset id => [names.asset id]
  | .quantity q => [AssetNumber.magnitude q]
  | .whole z => [toString z]
  | .scope i | .table i => [toString i]
  | .lookup field key => toString field :: key.toList
  | .convert => ["convert"]
  | .allocate => ["allocate"]
  | .write op => "transfer" :: (CodePublicFrame.render names op ["0"]).2.getD []

def display (names : Names n) (r : Receipt n) : Chunks :=
  let status := match r.final with
    | .returned => ["return"]
    | .aborted tbl code => ["abort",toString tbl,toString code]
  (r.kind.name :: (r.values.flatMap (fields names) ++ status)).map fun v => (true,utf8 v)

def output (images : List Loaded) (auth : Admit n) (h : Host) (s : State n) (xs : List (Call n))
    (render : Receipt n → Chunks) (prior later : Chunks) : Option Chunks := do
  let (rows,_) ← walk images auth h s xs
  return prior ++ rows.flatMap render ++ later

def release (images : List Loaded) (auth : Admit n) (h : Host) (s : State n) (xs : List (Call n))
    (render : Receipt n → Chunks) (prior later : Chunks) (c : Codecs) (creds : Credentials)
    (es : List (SignerTimeline.Event p)) (idle : List Nat) (texts : List String) : Option Chunks := do
  let all ← output images auth h s xs render prior later
  guard (scan c creds es idle texts all)
  return all

theorem exact_output (ok : Bundle images) :
    output images auth h s xs render prior later =
      some (prior ++ (reports auth h s xs).flatMap render ++ later) := by
  rw [output,CodeMoveHistory.walked ok]
  rfl

theorem released (ok : Bundle images) :
    release images auth h s xs render prior later c creds es idle texts = some chunks ↔
      chunks = prior ++ (reports auth h s xs).flatMap render ++ later ∧
      scan c creds es idle texts chunks = true := by
  rw [release,exact_output ok]
  generalize prior ++ (reports auth h s xs).flatMap render ++ later = raw
  simp only [Option.bind_eq_bind,Option.bind_some,guard,Option.pure_def]
  split
  · rename_i pass
    constructor
    · intro eq
      obtain rfl := Option.some.inj eq
      exact ⟨rfl,pass⟩
    · rintro ⟨rfl,_⟩
      rfl
  · rename_i fail
    constructor
    · intro eq
      contradiction
    · rintro ⟨rfl,pass⟩
      exact (fail pass).elim

theorem protected_output (ok : Bundle images)
    (published : release images auth h s xs render prior later c creds es idle texts = some chunks) :
    PrivateCoverage.Complete c creds es idle texts ∧
      ∀ i, CredentialBinding.Uses es i ∨ i ∈ idle →
        Safe p i c texts (chunks.map Prod.snd).flatten := by
  have pass := ((released ok).mp published).2
  exact ⟨(PrivateCoverage.scan_iff.mp pass).1,fun _ used =>
    ⟨PrivateCoverage.signer pass used,PrivateCoverage.signer_text pass used,
      fun _ hit _ live choices => PrivateCoverage.sensitive pass hit live choices⟩⟩

theorem writer_key (ok : Bundle images)
    (published : release images auth h s xs render prior later c creds es idle texts = some chunks)
    {users : MultiSigner.Directory} {k j : Nat} {req : CanonicalRequest.Accepted} {i : WriterBody.Input}
    {delivery : BrowserSubmission.Delivery (p.context j)}
    (signed : WriterKey.Signed (p := p) users k req i j delivery)
    {decode : Bytes → Option String} {prod : Bool} {first second : KeyContinuity.Reading}
    {key : String} {user : Nat} {out : KeyContinuity.Export}
    (loaded : KeyContinuity.Loaded decode prod first second key delivery)
    (clock : KeyContinuity.SameClock first second) (written : KeyContinuity.Published user key out)
    (source : creds.privateKey = decode first.raw) :
    let raw := (chunks.map Prod.snd).flatten
    SigningKeys.Projection.parse .secret (ClientEcho.Projection.signerKey key) = some (p.secret k) ∧
    PrivateRecordPrivacy.TextSafe (p.secret k) raw ∧
    ∀ view ∈ [raw,OutputEscapes.decode raw],
      ¬ List.IsInfix (KeyContinuity.written out) view ∧
      ¬ List.IsInfix (SigningBoundary.der (p.secret k)) view :=
  WriterKey.protectedOutput signed loaded clock written source
    (PrivateCoverage.scan_iff.mp ((released ok).mp published).2).2

end SoraSwap.CodeMoveRelease
