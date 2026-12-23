/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrincipalAudit
import SoraSwap.SignerRoster

/-! Local history check for disclosures across different profiles.
A field from one caller is checked against the full selection, including
later users, idle profiles and additional confidential strings. -/
namespace SoraSwap.PrincipalPrivacy
open PrincipalAudit (Inputs)
open SignerTimeline (Population Event)
open Privacy (Bytes)
open CredentialBinding (Uses)
open CurlRelease.Projection (codecs)
open CurlRelease (Reading)
open SigningBoundary (Seed)
open ClientEcho (utf8)

structure Selection where
  derive : CredentialBinding.Derive
  encoding : ResponseTokens.Codecs
  credentials : ClientEcho.Credentials
  idle : List Nat
  confidential : List String

variable {p : Population} {a : Selection} {inputs : Inputs p}
    {es fs : List (Event p)} {i : Nat} {key : Seed} {raw part view : Bytes}

def visible {c : SignedCalls.Context} (a : SignerJournal.Inputs c) (s : SignedCalls.Sent c) :=
  let d := a.destination s
  [a.initial s,c.json s.call.original,s.wire.body,d.url,d.unquoted,d.formDecoded,d.accept]

def basic (inputs : Inputs p) : Event p → Option Bytes
  | .send i e => match e.project with
    | .call s => ((inputs i).destination s).basic
    | .other _ => none
  | _ => none

-- The private input may contain the configured Basic pair. It is never
-- exempt from screening against signing keys or protected files.
def signing (a : Selection) : Selection :=
  {a with credentials := {a.credentials with login := none}, confidential := []}

def configured (a : Selection) (raw : Bytes) :=
  a.credentials.login.any fun (name,pass) => decide (raw = utf8 (name ++ ":" ++ pass))

def outputs (inputs : Inputs p) : Event p → List Bytes
  | .send i e => match e.project with
    | .call s => visible (inputs i) s
    | .other _ => []
  | _ => []

def inspect (a : Selection) (raw : Bytes) :=
  FragmentGuard.check (codecs a.encoding) a.credentials raw

/-- Common to both authorization policies. Even private Basic input must
pass the key and file screen across the entire audited population. -/
def screen (a : Selection) (inputs : Inputs p) (es : List (Event p)) :=
  CredentialBinding.accept a.derive es &&
    PrivateCoverage.ready (codecs a.encoding) a.credentials es a.idle a.confidential &&
    es.all (fun e => (outputs inputs e).all (inspect a)) &&
    PrivateCoverage.ready (codecs a.encoding) (signing a).credentials es a.idle [] &&
    es.all (fun e => (basic inputs e).all (inspect (signing a)))

theorem screened : screen a inputs es = true ↔
    CredentialBinding.accept a.derive es = true ∧
    PrivateCoverage.Complete (codecs a.encoding) a.credentials es a.idle a.confidential ∧
    (∀ e ∈ es, ∀ field ∈ outputs inputs e, inspect a field = true) ∧
    PrivateCoverage.Complete (codecs a.encoding) (signing a).credentials es a.idle [] ∧
    ∀ e ∈ es, ∀ b, basic inputs e = some b →
      inspect (signing a) b = true := by
  simp only [screen,Bool.and_eq_true,PrivateCoverage.ready_iff,List.all_eq_true,Option.all_eq_true,and_assoc]

theorem screen_append : screen a inputs (es ++ fs) = (screen a inputs es && screen a inputs fs) := by
  rw [Bool.eq_iff_iff]
  simp only [screen,CredentialBinding.append,PrivateCoverage.ready,List.all_append,
    Bool.and_eq_true]
  grind

def accept (a : Selection) (inputs : Inputs p) (es : List (Event p)) :=
  screen a inputs es && es.all (fun e => (basic inputs e).all (configured a))

theorem accepted : accept a inputs es = true ↔
    screen a inputs es = true ∧
    ∀ e ∈ es, ∀ b, basic inputs e = some b → configured a b = true := by
  simp only [accept,Bool.and_eq_true,List.all_eq_true,Option.all_eq_true]

theorem append : accept a inputs (es ++ fs) = (accept a inputs es && accept a inputs fs) := by
  simp only [accept,screen_append,List.all_append]
  grind

def Hidden (key : Seed) (view : Bytes) :=
  CurlRelease.Hidden key view ∧ PrivateRecordPrivacy.Excludes key view ∧
    (∀ word, SignerSpelling.Spelling key word → ¬ List.IsInfix word view) ∧ SeedScreen.Hidden key view

theorem signer (ok : inspect a raw = true)
    (enrolled : PrivateCoverage.includes (codecs a.encoding) a.credentials key = true)
    (inside : List.IsInfix part raw) (read : Reading part view) : Hidden key view := by
  obtain ⟨token,sel,parsed⟩ := PrivateCoverage.includes_iff.mp enrolled
  obtain ⟨guarded,encoded⟩ := FragmentGuard.protectedPart ok inside
  have scanned := (SeedApproval.checked.mp (FragmentGuard.fragments.mp ok _ inside)).1
  have safe : SeedEcho.Safe key part ∧ SeedEcho.Safe key (OutputEscapes.decode part) := by
    simpa using ClientEcho.signing_seed scanned sel parsed
  refine ⟨(guarded.2 view read).2 token sel key parsed,?_,
    SignerSpelling.excludes_iff.mp (SignerSpelling.reading (PrivateRecordPrivacy.text_safe safe) read),
    encoded token sel key parsed view read⟩
  cases read with
  | literal => exact PrivateRecordPrivacy.excluded safe.1
  | decoded => exact PrivateRecordPrivacy.excluded safe.2
  | quoted hit enc =>
    exact PrivateRecordPrivacy.substream (PrivateRecordPrivacy.excluded safe.2)
      (OutputEscapes.quoted enc _ hit)

def Form (a : Selection) (t word : String) :=
  let c := codecs a.encoding
  word = t ∨ word = c.jsonEscape t ∨ word = c.urlQuote t ∨ word = c.base64 t

def Protected (a : Selection) (es : List (Event p)) (raw : Bytes) :=
  ∀ part, List.IsInfix part raw → ∀ view, Reading part view →
    (∀ i, Uses es i ∨ i ∈ a.idle → Hidden (p.secret i) view) ∧
    (∀ t ∈ a.confidential, ∀ word, word ≠ "" → Form a t word → ¬ List.IsInfix (utf8 word) view)

theorem inspected (ok : screen a inputs es = true)
    (pass : inspect a raw = true) : Protected a es raw := by
  obtain ⟨_,ready,_⟩ := screened.mp ok
  intro part inside view read
  refine ⟨fun i used => signer pass
    (PrivateCoverage.includes_iff.mpr (ready.2.1 i used)) inside read,?_⟩
  intro t present word nonempty form
  exact ((FragmentGuard.protectedPart pass inside).1.2 view read).1 word
    ⟨nonempty,t,(ready.2.2 t present).2,form⟩

theorem protect (ok : screen a inputs es = true) {e : Event p}
    (seen : e ∈ es) (field : raw ∈ outputs inputs e) : Protected a es raw :=
  inspected ok ((screened.mp ok).2.2.1 e seen raw field)

theorem browser (ok : screen a inputs es = true) {d : BrowserSubmission.Delivery (p.context i)}
    (seen : Event.send i (.browser d) ∈ es) :
    ∀ raw ∈ visible (inputs i) d.sent, Protected a es raw :=
  fun _ hit => protect ok seen hit

theorem basicHidden (ok : screen a inputs es = true) {e : Event p}
    (seen : e ∈ es) (field : basic inputs e = some raw) :
    ∀ part, List.IsInfix part raw → ∀ view, Reading part view →
      ∀ i, Uses es i ∨ i ∈ a.idle → Hidden (p.secret i) view := by
  obtain ⟨_,_,_,ready,checked⟩ := screened.mp ok
  exact fun _ inside _ read i used =>
    signer (checked e seen _ field) (PrivateCoverage.includes_iff.mpr (ready.2.1 i used)) inside read

theorem basicSafe (ok : accept a inputs es = true) {e : Event p}
    (seen : e ∈ es) (field : basic inputs e = some raw) :
    (∃ name password, a.credentials.login = some (name,password) ∧
      raw = utf8 (name ++ ":" ++ password)) ∧
    ∀ part, List.IsInfix part raw → ∀ view, Reading part view →
      ∀ i, Uses es i ∨ i ∈ a.idle → Hidden (p.secret i) view := by
  obtain ⟨safe,allowed⟩ := accepted.mp ok
  have pair := allowed _ seen _ field
  simp only [configured,Option.any_eq_true,Prod.exists,decide_eq_true_eq] at pair
  exact ⟨pair,basicHidden safe seen field⟩

end SoraSwap.PrincipalPrivacy
