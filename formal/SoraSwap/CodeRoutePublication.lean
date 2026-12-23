/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRouteRelease

/-!
Scan a chronological publication across payment and profile boundaries.
Use the independent history projection to check the journal fields, the
complete write/event log, final head and all newly readable records.
The bytes are an explicit concatenation of UTF-8 fields. Protection of
other formats requires checking those formats separately.
-/
namespace SoraSwap.CodeRoutePublication
open CodeRouteBundle (Checked)
open CodeRouteRecord (Input Action head observe receipts)
open CodeRouteMirror (Snapshot readHead readRow words written)
open CodeRouteRelease (Released)
open CodePolicy (Loaded)
open CodePublicFrame (Names render)
open PrivateCoverage (Protected scan)
open ClientEcho (Credentials utf8)
open ResponseTokens (Codecs)
open SignerTimeline (Population)
open PostedHistory (Policy Batch posted)
open SwapPosted (Pool)
open SwapHistory (State)
open SwapIntent (Route Quote)
open MultiSigner (Step Call ledger journal events)
open AssetPermit (Approval)
open CanonicalRequest (Accepted Bytes)
open BrowserSubmission (Delivery)

variable {n : Nat} {x : Loaded} {hash : CodeTargets.Hash} {dir : CodeTargets.Directory}

def readAll (f : CodeImage.File) (s : Snapshot) : Nat → Nat → Option (List (List Nat))
  | _,0 => some []
  | id,count+1 => do
    let .returned data ← readRow f s (.ofNat id) | none
    return data :: (← readAll f s (id+1) count)

theorem interval (image : Checked x hash dir) (base : Snapshot) (before after : List Input) :
    (written x.file base (before ++ after)).bind (fun s =>
      readAll x.file s (base.state head + before.length + 1) after.length) =
      some (after.map words) := by
  induction after generalizing before with
  | nil =>
    rw [CodeRouteMirror.fromLog image.history]
    rfl
  | cons i rest ih =>
    have first := image.mirrors.bound.readBack image.history base before rest i
    have tail := ih (before ++ [i])
    rw [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton,
      ← Nat.add_assoc] at tail
    rw [CodeRouteMirror.fromLog image.history,Option.bind_some] at first tail ⊢
    rw [List.length_cons,readAll,first]
    simp only [Option.bind_eq_bind,Option.bind_some,tail,List.map_cons]
    rfl

structure Log where
  changes : List (List Action)
  counter : List Nat
  records : List (List Nat)

def capture (x : Loaded) (base : Snapshot) (xs : List Input) : Option Log := do
  let log ← observe x.file base.state xs
  let final ← written x.file base xs
  let [id] ← readHead x.file final | none
  let data ← readAll x.file final (base.state head + 1) (id - base.state head)
  return ⟨log,[id],data⟩

def projection (base : Snapshot) (xs : List Input) : Log :=
  ⟨receipts base.state xs,[base.state head + xs.length],xs.map words⟩

theorem captured (image : Checked x hash dir) (base : Snapshot) (xs : List Input) :
    capture x base xs = some (projection base xs) := by
  have counter := image.mirrors.bound.headAfter image.history base xs
  have data := interval image base [] xs
  simp only [List.nil_append,List.length_nil,Nat.add_zero] at data
  rw [CodeRouteMirror.fromLog image.history,Option.bind_some] at counter data
  rw [capture,CodeRouteMirror.fromLog image.history,observe,image.history.replay]
  simp [counter,data,projection]

def chunks (names : Names n) (scope : String) (ops : List (Ledger.Op n)) (log : Log) :=
  let frames := ops.map fun op => render names op [scope]
  let writes := log.changes.flatMap fun row => row.flatMap CodeRoutePrivacy.fields
  CodeLogProtection.chunks frames ++
    (writes ++ log.counter ++ log.records.flatten).map fun w => (true,utf8 (toString w))

variable {p : Population} {d : Policy n} {pool : Pool n}
  {u v start : State n} {t : Ledger.State n} {a : Approval n}
  {xs l r : List (Step p n)} {y : Call n} {allow : EffectAudit.Permits n}
  {route : Route} {q : Quote n} {req : Accepted} {who : Nat} {delivery : Delivery (p.context who)}
  {names : Names n} {scope : String} {codecs : Codecs} {creds : Credentials}
  {height : Batch n → Nat} {base : Snapshot} {idle : List Nat} {texts : List String}

def output (x : Loaded) (names : Names n) (scope : String) (base : Snapshot)
    (d : Policy n) (pool : Pool n) (height : Batch n → Nat) (start : State n)
    (xs : List (Step p n)) :=
  (capture x base (CodeRoutePosted.rows d pool height (posted start.ledger xs))).map
    (chunks names scope ((journal start.ledger xs).map MultiSigner.Row.op))

def passes (names : Names n) (scope : String) (base : Snapshot) (d : Policy n) (pool : Pool n)
    (height : Batch n → Nat) (start : State n) (xs : List (Step p n))
    (codecs : Codecs) (creds : Credentials) (idle : List Nat) (texts : List String) :=
  scan codecs creds (events xs) idle texts
    (chunks names scope ((journal start.ledger xs).map MultiSigner.Row.op)
      (projection base (CodeRoutePosted.rows d pool height (posted start.ledger xs))))

structure Safe (p : Population) (k : Nat) (codecs : Codecs) (texts : List String)
    (raw : Bytes) : Prop where
  key : Protected (p.secret k) raw
  text : PrivateRecordPrivacy.TextSafe (p.secret k) raw
  sensitive : ∀ s ∈ texts, ∀ token, token ≠ "" →
    (token = s ∨ token = codecs.jsonEscape s ∨ token = codecs.urlQuote s ∨
      token = codecs.base64 s) →
    ¬ List.IsInfix (utf8 token) raw ∧ ¬ List.IsInfix (utf8 token) (OutputEscapes.decode raw)

theorem protectedInterval (image : Checked x hash dir)
    (release : Released x d pool height base start u v t xs l r y allow route a q req who delivery)
    (ok : passes names scope base d pool height start xs codecs creds idle texts = true) :
    ∃ files, output x names scope base d pool height start xs = some files ∧
      let raw := (files.map Prod.snd).flatten
      Safe p a.ticket.key codecs texts raw ∧
      ∀ k, CredentialBinding.Uses (events xs) k ∨ k ∈ idle → Safe p k codecs texts raw := by
  rw [output,captured image,Option.map_some]
  refine ⟨_,rfl,?_,?_⟩
  · have key := release.signed.signed.same
    refine ⟨?_,?_,fun _ hit _ nonempty form => PrivateCoverage.sensitive ok hit nonempty form⟩
    · rw [key]; exact PrivateCoverage.signer ok (.inl release.used)
    · rw [key]; exact PrivateCoverage.signer_text ok (.inl release.used)
  · intro k use
    exact ⟨PrivateCoverage.signer ok use,PrivateCoverage.signer_text ok use,
      fun _ hit _ nonempty form => PrivateCoverage.sensitive ok hit nonempty form⟩

theorem stableKey (image : Checked x hash dir)
    (release : Released x d pool height base start u v t xs l r y allow route a q req who delivery)
    (ok : passes names scope base d pool height start xs codecs creds idle texts = true)
    {decode : Bytes → Option String} {prod : Bool} {first second : KeyContinuity.Reading}
    {key : String} {user : Nat} {out : KeyContinuity.Export}
    (loaded : KeyContinuity.Loaded decode prod first second key delivery)
    (clock : KeyContinuity.SameClock first second)
    (published : KeyContinuity.Published user key out) (source : creds.privateKey = decode first.raw) :
    ∃ files, output x names scope base d pool height start xs = some files ∧
      let raw := (files.map Prod.snd).flatten
      SigningKeys.Projection.parse .secret (ClientEcho.Projection.signerKey key) =
        some (p.secret a.ticket.key) ∧
      PrivateRecordPrivacy.TextSafe (p.secret a.ticket.key) raw ∧
      ∀ view ∈ [raw,OutputEscapes.decode raw],
        ¬ List.IsInfix (KeyContinuity.written out) view ∧
        ¬ List.IsInfix (SigningBoundary.der (p.secret a.ticket.key)) view := by
  rw [output,captured image,Option.map_some]
  exact ⟨_,rfl,WriterKey.protectedOutput release.signed.signed loaded clock published source
    (PrivateCoverage.scan_iff.mp ok).2⟩

end SoraSwap.CodeRoutePublication
