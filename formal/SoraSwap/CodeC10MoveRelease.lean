/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10MoveReleaseHistory
import SoraSwap.CodeC10Intervals

/-!
An offline diagnostic rendering of the observed C10 helpers. The strings
below describe the selected observer, not the VM's wire format. All
fields, earlier and later bytes and the commit outcome are joined before
checking every contiguous interval, including intervals starting within
an escape. Releasing a receipt and committing a payment are independent.
-/
namespace SoraSwap.CodeC10MoveRelease
open CodeC10Policy (Loaded)
open CodeC10Moves (Bundle)
open CodeMoveSpec (Host Call)
open CodeMoveLedger (Agree)
open CodeMoveHistory (Visible)
open CodePublicFrame (Names)
open Ledger (State Admit Asset)
open ClientEcho (Credentials Covered utf8)
open ResponseTokens (Codecs)
open SignerTimeline (Population Event)
open SigningFiles (Bytes)
open PrivateCoverage (scan Complete)
open CodeC10Intervals (check)
open CurlRelease (Reading)

variable {n : Nat} {files more : List Loaded} {h g : Host} {s t u : State n}
  {auth other : Admit n} {xs first last : List (Call n)} {call : Call n}
  {view : Asset → Fin n → Prop} {names : Names n}
  {p : Population} {es : List (Event p)} {idle : List Nat} {texts : List String}
  {c : Codecs} {k : Credentials} {prior later raw bs decoded part : Bytes}

def fields (names : Names n) : Field n → List String
  | .item i => CodeMoveRelease.fields names i
  | .positive pc q slot =>
    ["positive",toString pc,AssetNumber.magnitude q,toString slot,AssetNumber.magnitude 0]
  | .equal pc dst src => ["equal",toString pc,names.account dst,names.account src]

def render (names : Names n) (r : Row n) : Bytes :=
  let status := match r.final with
    | .returned => ["return"]
    | .aborted tbl id => ["abort",toString tbl,toString id]
  (r.kind.name :: (r.fields.flatMap (fields names) ++ status)).flatMap utf8

def status (paid : Bool) := utf8 (if paid then "committed" else "rolled-back")

def stream (names : Names n) (prior later : Bytes) (rows : List (Row n)) (paid : Bool) :=
  prior ++ rows.flatMap (render names) ++ status paid ++ later

def output (files : List Loaded) (auth : Admit n) (h : Host) (s : State n)
    (xs : List (Call n)) (names : Names n) (prior later : Bytes) : Option Bytes :=
  (walk files auth h s xs).map fun r => stream names prior later r.1 r.2.isSome

def release (files : List Loaded) (auth : Admit n) (h : Host) (s : State n)
    (xs : List (Call n)) (names : Names n) (prior later : Bytes)
    (c : Codecs) (k : Credentials) (es : List (Event p)) (idle : List Nat) (texts : List String) :=
  (output files auth h s xs names prior later).filter (check c k es idle texts)

theorem exact_output (ok : Bundle files) :
    output files auth h s xs names prior later =
      some (stream names prior later (reports auth h s xs) (CodeC10Moves.run files auth h s xs).isSome) := by
  rw [output,walked ok]
  rfl

/-- The same reads and visible funding decisions give the same actual
    output and release decision under a fixed credential policy. -/
theorem independent (left : Bundle files) (right : Bundle more)
    (initial : Agree view s t) (seen : Visible view auth other h g xs) :
    output files auth h s xs names prior later = output more other g t xs names prior later ∧
    release files auth h s xs names prior later c k es idle texts =
      release more other g t xs names prior later c k es idle texts ∧
    Agree view (CodeC10Moves.commit files auth h s xs) (CodeC10Moves.commit more other g t xs) := by
  obtain ⟨same,final⟩ := private_history left right initial seen
  have shown := congrArg (Option.map (fun r => stream names prior later r.1 r.2)) same
  rw [Option.map_map,Option.map_map] at shown
  exact ⟨shown,congrArg (Option.filter (check c k es idle texts)) shown,final⟩

theorem released :
    release files auth h s xs names prior later c k es idle texts = some raw ↔
      output files auth h s xs names prior later = some raw ∧ check c k es idle texts raw = true :=
  Option.filter_eq_some_iff

theorem accepted (ok : Bundle files) :
    release files auth h s xs names prior later c k es idle texts = some raw ↔
      raw = stream names prior later (reports auth h s xs) (CodeC10Moves.run files auth h s xs).isSome ∧
      ∀ b, List.IsInfix b raw → scan c k es idle texts [(true,b)] = true := by
  rw [released,exact_output ok,Option.some.injEq,eq_comm,CodeC10Intervals.accepted]

theorem rejected :
    release files auth h s xs names prior later c k es idle texts = none ↔
      output files auth h s xs names prior later = none ∨
      ∃ raw, output files auth h s xs names prior later = some raw ∧
        ∃ b, List.IsInfix b raw ∧ scan c k es idle texts [(true,b)] = false := by
  rw [release,Option.filter_eq_none_iff]
  cases output files auth h s xs names prior later <;> simp [CodeC10Intervals.accepted]

theorem missingCapture (lost : walk files auth h s xs = none) :
    release files auth h s xs names prior later c k es idle texts = none := by
  simp [release,output,lost]

theorem missingSigner {i : Nat} (used : CredentialBinding.Uses es i ∨ i ∈ idle)
    (absent : ∀ text, ClientEcho.Seed c k text →
      SigningKeys.Projection.parse .secret text ≠ some (p.secret i)) :
    release files auth h s xs names prior later c k es idle texts = none := by
  apply Option.filter_eq_none_iff.mpr
  intro bytes _ pass
  obtain ⟨word,selected,parsed⟩ :=
    (PrivateCoverage.scan_iff.mp (CodeC10Intervals.accepted.mp pass bytes (by simp))).1.2.1 i used
  exact absent word selected parsed

theorem protected_output
    (shown : release files auth h s xs names prior later c k es idle texts = some raw) :
    Complete c k es idle texts ∧
    ∀ b, List.IsInfix b raw → CodeC10Slices.Safe c es idle texts b := by
  have pass := (released.mp shown).2
  exact ⟨(PrivateCoverage.scan_iff.mp (CodeC10Intervals.accepted.mp pass raw (by simp))).1,
    fun _ cut => CodeC10Intervals.safe pass cut⟩

theorem signer
    (shown : release files auth h s xs names prior later c k es idle texts = some raw)
    (cut : List.IsInfix bs raw) (seen : Reading bs decoded) (fragment : List.IsInfix part decoded)
    {i : Nat} (used : CredentialBinding.Uses es i ∨ i ∈ idle) {word : Bytes}
    (form : SignerSpelling.Spelling (p.secret i) word) : ¬ List.IsInfix word part :=
  CodeC10Intervals.signer (released.mp shown).2 cut seen fragment used form

theorem credential
    (shown : release files auth h s xs names prior later c k es idle texts = some raw)
    (cut : List.IsInfix bs raw) (seen : Reading bs decoded) (fragment : List.IsInfix part decoded)
    {word : String} (covered : Covered c k word) : ¬ List.IsInfix (utf8 word) part :=
  CodeC10Intervals.covered (released.mp shown).2 cut seen fragment covered

/-- A protected token spanning fields, calls or the context boundary
    blocks the whole output, even when decoding starts inside an escape. -/
theorem blocked (captured : output files auth h s xs names prior later = some raw)
    (cut : List.IsInfix bs raw) (seen : Reading bs decoded)
    {word : String} (covered : Covered c k word) (hit : List.IsInfix (utf8 word) decoded) :
    release files auth h s xs names prior later c k es idle texts = none := by
  apply Option.filter_eq_none_iff.mpr
  intro bytes found pass
  rw [captured] at found
  cases Option.some.inj found
  exact CodeC10Intervals.covered pass cut seen (part := decoded) (by simp) covered hit

/-- Every interval receives the same written-key and DER guarantee
    when the separately modeled writer read, export and key binding hold. -/
theorem writer_key
    (shown : release files auth h s xs names prior later c k es idle texts = some raw)
    (cut : List.IsInfix bs raw)
    {users : MultiSigner.Directory} {i j : Nat} {req : CanonicalRequest.Accepted}
    {input : WriterBody.Input} {delivery : BrowserSubmission.Delivery (p.context j)}
    (signed : WriterKey.Signed (p := p) users i req input j delivery)
    {decode : Bytes → Option String} {prod : Bool} {a b : KeyContinuity.Reading}
    {key : String} {user : Nat} {out : KeyContinuity.Export}
    (loaded : KeyContinuity.Loaded decode prod a b key delivery)
    (clock : KeyContinuity.SameClock a b) (written : KeyContinuity.Published user key out)
    (source : k.privateKey = decode a.raw) :
    SigningKeys.Projection.parse .secret (ClientEcho.Projection.signerKey key) = some (p.secret i) ∧
    PrivateRecordPrivacy.TextSafe (p.secret i) bs ∧
    ∀ stream ∈ [bs,OutputEscapes.decode bs],
      ¬ List.IsInfix (KeyContinuity.written out) stream ∧
      ¬ List.IsInfix (SigningBoundary.der (p.secret i)) stream := by
  have pass := CodeC10Intervals.accepted.mp (released.mp shown).2 bs cut
  simpa only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil] using
    WriterKey.protectedOutput signed loaded clock written source (PrivateCoverage.scan_iff.mp pass).2

theorem failure (ok : Bundle files)
    (pre : CodeC10Moves.run files auth h s first = some u)
    (bad : CodeC10Moves.run files auth h u [call] = none) :
    output files auth h s (first ++ call :: last) names prior later =
      some (prior ++ (reports auth h s first).flatMap (render names) ++
        render names (projected h call) ++ status false ++ later) ∧
    CodeC10Moves.commit files auth h s (first ++ call :: last) = s := by
  obtain ⟨rows,rolled⟩ := stopped (last := last) ok pre bad
  exact ⟨by simp [output,rows,stream,List.append_assoc],rolled⟩

theorem failed_interval (ok : Bundle files)
    (pre : CodeC10Moves.run files auth h s first = some u)
    (bad : CodeC10Moves.run files auth h u [call] = none)
    (shown : release files auth h s (first ++ call :: last) names prior later c k es idle texts =
      some raw)
    (cut : List.IsInfix bs (render names (projected h call))) :
    CodeC10Slices.Safe c es idle texts bs := by
  have eq := (released.mp shown).1
  rw [(failure ok pre bad).1,Option.some.injEq] at eq
  apply (protected_output shown).2 bs
  apply cut.trans
  exact ⟨prior ++ (reports auth h s first).flatMap (render names),status false ++ later,
    by rw [← eq]; simp [List.append_assoc]⟩

theorem failed_rejection (ok : Bundle files)
    (pre : CodeC10Moves.run files auth h s first = some u)
    (bad : CodeC10Moves.run files auth h u [call] = none)
    (cut : List.IsInfix bs (render names (projected h call)))
    (refused : scan c k es idle texts [(true,bs)] = false) :
    release files auth h s (first ++ call :: last) names prior later c k es idle texts = none := by
  refine rejected.mpr (.inr ⟨_,(failure ok pre bad).1,bs,cut.trans ?_,refused⟩)
  exact ⟨prior ++ (reports auth h s first).flatMap (render names),status false ++ later,
    by simp [List.append_assoc]⟩

/-- A bundle-level certificate for a generated C10 image comparison.
    The service trace determines the selected receipt bytes even when
    committing the proposed batch fails. -/
def Disclosure (images : List Loaded) : Prop :=
  ∀ {n : Nat} {p : Population} (auth : Admit n) (h : Host) (s : State n) (xs : List (Call n))
    (names : Names n) (prior later : Bytes) (c : Codecs) (k : Credentials)
    (es : List (Event p)) (idle : List Nat) (texts : List String) (raw : Bytes),
    release images auth h s xs names prior later c k es idle texts = some raw →
      raw = stream names prior later (reports auth h s xs) (CodeMoveLedger.run auth h s xs).isSome ∧
      Complete c k es idle texts ∧
      ∀ b, List.IsInfix b raw →
        CodeC10Slices.Safe c es idle texts b ∧
        ∀ word, Covered c k word → ∀ decoded part, Reading b decoded → List.IsInfix part decoded →
          ¬ List.IsInfix (utf8 word) part

theorem disclosure (ok : Bundle files) : Disclosure files := by
  intro n p auth h s xs names prior later c k es idle texts raw shown
  have exactBytes := ((accepted ok).mp shown).1
  rw [CodeC10Moves.realized ok] at exactBytes
  obtain ⟨complete,safe⟩ := protected_output shown
  exact ⟨exactBytes,complete,fun b cut => ⟨safe b cut,fun _ secret _ _ seen fragment =>
    credential shown cut seen fragment secret⟩⟩

end SoraSwap.CodeC10MoveRelease
