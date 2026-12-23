/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFillProtection

/-!
Each approved payment carries its own population, settlement witness and
credential selection. Every scan covers the entire concatenated byte
stream, including the surrounding chunks and the relative read offsets.
-/
namespace SoraSwap.CodeFillBatch
open CodePolicy (Loaded)
open CodePoolBundle (Checked)
open CodeRouteAttribution (History Source)
open CodePoolSettlement (Result venue)
open CodePoolExecution (Snapshot)
open CodeQuoteEval (Inputs)
open CodeBinWalk (Trace)
open CodeBinTranscript (Row)
open CodePoolApproval (caller)
open CodePoolPrivacy (Chunks projected)
open CodePublicFrame (Names)
open FillHeap (Allocated Heap)
open FillReader (Reg)
open CodeRoutePublication (Safe)
open MultiSigner (events)
open CanonicalRequest (Bytes)
open ClientEcho (utf8)

structure Payment where
  p : SignerTimeline.Population
  n : Nat
  h : History p n
  s : Source p n
  x : Loaded
  router : Loaded
  host : CodeBinEval.Host
  u : SwapHistory.State n
  z : SwapHistory.State n
  t : Trace
  rows : List Row
  image : Checked x
  result : Result x router host h s u z t rows
  e : Inputs
  snap : Snapshot (venue h s) e (caller (venue h s) s.route s.amounts)
  handle : Trace → Nat
  old : Heap
  r : Reg
  region : Allocated (handle t)
  names : Names n
  scope : String
  codecs : ResponseTokens.Codecs
  creds : ClientEcho.Credentials
  idle : List Nat
  texts : List String

def Payment.output (a : Payment) :=
  CodeFillProtection.output a.x a.h a.s a.u a.e a.handle a.old a.r a.names a.scope [] []

def Payment.render (a : Payment) :=
  projected a.h a.s a.names a.scope ++ CodeFillProtection.diagnostic a.t

theorem Payment.exact (a : Payment) : a.output = some a.render := by
  rw [output,CodeFillProtection.observed a.image a.result a.snap a.handle a.old a.r a.region,
    List.nil_append,List.append_nil]
  rfl

def output (xs : List Payment) (prior later : Chunks) :=
  (xs.mapM Payment.output).map fun receipts => prior ++ receipts.flatten ++ later

def render (xs : List Payment) (prior later : Chunks) :=
  prior ++ xs.flatMap Payment.render ++ later

theorem rendered (xs : List Payment) (prior later : Chunks) :
    output xs prior later = some (render xs prior later) := by
  have each : xs.mapM Payment.output = some (xs.map Payment.render) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [List.mapM_cons,a.exact,ih]; rfl
  rw [output,each,render,List.flatMap_def]
  rfl

def Payment.scan (a : Payment) (files : Chunks) :=
  PrivateCoverage.scan a.codecs a.creds (events a.h.steps) a.idle a.texts files

def release (xs : List Payment) (prior later : Chunks) : Option Chunks := do
  let files ← output xs prior later
  guard (!xs.isEmpty && xs.all fun a => a.scan files)
  return files

theorem empty (prior later : Chunks) : release [] prior later = none := by rfl

variable {xs : List Payment} {prior later files : Chunks}

theorem released :
    release xs prior later = some files ↔
      files = render xs prior later ∧ xs ≠ [] ∧ ∀ a ∈ xs, a.scan files = true := by
  rw [release,rendered]
  simp only [Option.bind_eq_bind,Option.bind_some,guard,Bool.and_eq_true,Bool.not_eq_true',
    List.isEmpty_eq_false_iff,List.all_eq_true]
  split
  · rename_i ok
    constructor
    · intro eq
      cases eq
      exact ⟨rfl,ok⟩
    · rintro ⟨rfl,_⟩
      rfl
  · rename_i denied
    constructor
    · intro eq
      contradiction
    · rintro ⟨rfl,ok⟩
      contradiction

structure Protected (a : Payment) (raw : Bytes) : Prop where
  complete : PrivateCoverage.Complete a.codecs a.creds (events a.h.steps) a.idle a.texts
  approved : Safe a.p a.s.approval.ticket.key a.codecs a.texts raw
  profile : Safe a.p a.s.profile a.codecs a.texts raw
  signers : ∀ i, CredentialBinding.Uses (events a.h.steps) i ∨ i ∈ a.idle →
    Safe a.p i a.codecs a.texts raw
  credentials : ∀ token, ClientEcho.Covered a.codecs a.creds token →
    ¬ List.IsInfix (utf8 token) raw ∧ ¬ List.IsInfix (utf8 token) (OutputEscapes.decode raw)
  seeds : ∀ token, ClientEcho.Seed a.codecs a.creds token →
    ∀ seed, SigningKeys.Projection.parse .secret token = some seed →
      PrivateCoverage.Protected seed raw ∧ PrivateRecordPrivacy.TextSafe seed raw
  stable : ∀ {decode : Bytes → Option String} {prod : Bool} {first second : KeyContinuity.Reading}
    {key : String} {user : Nat} {out : KeyContinuity.Export},
    KeyContinuity.Loaded decode prod first second key a.s.delivery →
    KeyContinuity.SameClock first second → KeyContinuity.Published user key out →
    a.creds.privateKey = decode first.raw →
    SigningKeys.Projection.parse .secret (ClientEcho.Projection.signerKey key) =
      some (a.p.secret a.s.approval.ticket.key) ∧
    PrivateRecordPrivacy.TextSafe (a.p.secret a.s.approval.ticket.key) raw ∧
    ∀ view ∈ [raw,OutputEscapes.decode raw],
      ¬ List.IsInfix (KeyContinuity.written out) view ∧
      ¬ List.IsInfix (SigningBoundary.der (a.p.secret a.s.approval.ticket.key)) view

theorem Payment.protectedOutput {a : Payment} (ok : a.scan files = true) :
    Protected a (files.map Prod.snd).flatten := by
  unfold scan at ok
  obtain ⟨complete,passed⟩ := PrivateCoverage.scan_iff.mp ok
  have all : ∀ i, CredentialBinding.Uses (events a.h.steps) i ∨ i ∈ a.idle →
      Safe a.p i a.codecs a.texts (files.map Prod.snd).flatten :=
    fun _ use => ⟨PrivateCoverage.signer ok use,PrivateCoverage.signer_text ok use,
      fun _ hit _ nonempty form => PrivateCoverage.sensitive ok hit nonempty form⟩
  have signer := all _ (.inl a.result.toPayment.used)
  refine ⟨complete,?_,signer,all,((ClientEcho.passed_iff files).mp passed).2.2.1,?_,?_⟩
  · refine ⟨?_,?_,signer.sensitive⟩
    · rw [a.result.signed.same]
      exact signer.key
    · rw [a.result.signed.same]
      exact signer.text
  · intro token source seed parsed
    have safe := ClientEcho.signing_seed passed source parsed
    exact ⟨⟨safe.1,safe.2,PrivateRecordPrivacy.both safe⟩,PrivateRecordPrivacy.text_safe safe⟩
  · intro decode prod first second key user out loaded clock published source
    exact WriterKey.protectedOutput a.result.signed loaded clock published source passed

theorem protectedOutput (ok : release xs prior later = some files) :
    output xs prior later = some files ∧ files = render xs prior later ∧
    ∀ a ∈ xs, Protected a (files.map Prod.snd).flatten := by
  obtain ⟨eq,_,all⟩ := released.mp ok
  exact ⟨by rw [rendered,eq],eq,fun a mem => Payment.protectedOutput (all a mem)⟩

/-- A private token crossing any chunk boundaries blocks the entire release. -/
theorem blocked {a : Payment} {text token : String} (mem : a ∈ xs) (hit : text ∈ a.texts)
    (nonempty : token ≠ "") (form : token = text ∨ token = a.codecs.jsonEscape text ∨
      token = a.codecs.urlQuote text ∨ token = a.codecs.base64 text)
    (leak : let raw := ((render xs prior later).map Prod.snd).flatten
      List.IsInfix (utf8 token) raw ∨ List.IsInfix (utf8 token) (OutputEscapes.decode raw)) :
    release xs prior later = none := by
  cases status : release xs prior later with
  | none => rfl
  | some result =>
    obtain ⟨_,rfl,all⟩ := protectedOutput status
    have safe := (all a mem).approved.sensitive text hit token nonempty form
    exact False.elim (leak.elim safe.1 safe.2)

end SoraSwap.CodeFillBatch
