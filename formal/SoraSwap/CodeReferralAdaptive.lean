/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeReferralSession
import SoraSwap.CodeReferralRelease

/-! A caller chooses its next action from prior replies. For equal
public book data, links and claim-visible owners, acceptance bits
explain every possible difference in the modeled responses. -/
namespace SoraSwap.CodeReferralAdaptive
open CodeReferralSession (Scope Same within context masked preserve)
open CodeReferralHistory (Attempt)
open CodeReferralPrivacy (observe)
open CodeReferralReceipt (Receipt)
open CodeReferralRelease (Chunks)
open CodeReferralRead (View ask)
open CodeReferralCommit (commit)
open CodePolicy (Loaded)
open ReferralExecution (Config Registry)

variable {n m : Nat}

abbrev Reply (n m : Nat) := Option (Receipt n m) × Bool

inductive Response (n m : Nat) where
  | view (data : Option (List Nat))
  | writer (r : Reply n m)

def bit : Response n m → Option Bool
  | .view _ => none
  | .writer r => some r.2

inductive Plan (n : Nat) (b : Scope m) where
  | done
  | read (f : CodeReferralSelect.Frame n m) (v : View m) (next : Option (List Nat) → Plan n b)
  | write (a : Attempt n m) (access : within b a) (next : Reply n m → Plan n b)

abbrev Policy (n m : Nat) := Registry n m → Attempt n m → Ledger.Admit n

variable {d : Option Nat} {b : Scope m} {cfg : Config n}

def read (file : CodeImage.File) (cfg : Config n) (s : Registry n m)
    (f : CodeReferralSelect.Frame n m) (v : View m) :=
  ask file {f with config := cfg,book := s.book} v

def collect (file : CodeImage.File) (d : Option Nat) (cfg : Config n) (grant : Policy n m) :
    Registry n m → Plan n b → List (Response n m)
  | _,.done => []
  | s,.read f v next =>
    let data := read file cfg s f v
    .view data :: collect file d cfg grant s (next data)
  | s,.write a _ next =>
    let active := context a (grant s a)
    let row := observe file d cfg s active
    .writer row :: collect file d cfg grant (commit file d cfg s active) (next row)

theorem visible {x : Loaded} (ok : CodeReferralImage.Checked x) {s t : Registry n m}
    (same : Same b s.book t.book) (f : CodeReferralSelect.Frame n m) (v : View m) :
    read x.file cfg s f v = read x.file cfg t f v := by
  rw [read,read,CodeReferralRead.exactView ok,CodeReferralRead.exactView ok]
  exact congrArg some (CodeReferralSession.view same {f with config := cfg} v)

theorem disclosure {x : Loaded} (ok : CodeReferralImage.Checked x)
    (grant other : Policy n m) {s t : Registry n m} (same : Same b s.book t.book) (plan : Plan n b) :
    collect x.file d cfg grant s plan = collect x.file d cfg other t plan ↔
      (collect x.file d cfg grant s plan).filterMap bit =
      (collect x.file d cfg other t plan).filterMap bit := by
  refine ⟨fun eq => congrArg (List.filterMap bit) eq,?_⟩
  induction plan generalizing s t with
  | done => exact fun _ => rfl
  | read f v next ih =>
    simp only [collect,visible (cfg := cfg) ok same f v,List.filterMap_cons,bit,List.cons.injEq,true_and]
    exact ih _ same
  | write a access next ih =>
    simp only [collect,List.filterMap_cons,bit,List.cons.injEq]
    rintro ⟨decision,tail⟩
    have first : observe x.file d cfg s (context a (grant s a)) =
        observe x.file d cfg t (context a (other t a)) :=
      (CodeReferralPrivacy.admission (a := context a (grant s a)) (b := context a (other t a))
        (d := d) (g := d) (c := cfg) (e := cfg) (s := s) (t := t) ok rfl (masked same access)).mpr decision
    have later := preserve (a := a) (d := d) (c := cfg) (grant := grant s a) (other := other t a)
      ok same decision
    rw [first] at tail ⊢
    exact ⟨rfl,ih _ later tail⟩

def release (file : CodeImage.File) (d : Option Nat) (cfg : Config n) (grant : Policy n m) (s : Registry n m) (plan : Plan n b)
    (render : List (Response n m) → Chunks) (prior later : Chunks)
    (c : ResponseTokens.Codecs) (creds : ClientEcho.Credentials)
    {p : SignerTimeline.Population} (es : List (SignerTimeline.Event p))
    (idle : List Nat) (texts : List String) : Option Chunks := do
  let all := prior ++ render (collect file d cfg grant s plan) ++ later
  guard (PrivateCoverage.scan c creds es idle texts all)
  return all

variable {file : CodeImage.File} {grant : Policy n m} {s : Registry n m} {plan : Plan n b}
  {render : List (Response n m) → Chunks} {prior later chunks : Chunks}
  {c : ResponseTokens.Codecs} {creds : ClientEcho.Credentials}
  {p : SignerTimeline.Population} {es : List (SignerTimeline.Event p)}
  {idle : List Nat} {texts : List String}

theorem safe
    (emitted : release file d cfg grant s plan render prior later c creds es idle texts = some chunks) :
    chunks = prior ++ render (collect file d cfg grant s plan) ++ later ∧
      PrivateCoverage.Complete c creds es idle texts ∧
      ∀ i, CredentialBinding.Uses es i ∨ i ∈ idle →
        CodeRoutePublication.Safe p i c texts (chunks.map Prod.snd).flatten := by
  unfold release at emitted
  simp [guard] at emitted
  split at emitted
  · rename_i pass
    simp at emitted
    subst chunks
    exact ⟨by simp only [List.append_assoc],(PrivateCoverage.scan_iff.mp pass).1,fun _ used =>
      ⟨PrivateCoverage.signer pass used,PrivateCoverage.signer_text pass used,
        fun _ hit _ live choices => PrivateCoverage.sensitive pass hit live choices⟩⟩
  · contradiction

end SoraSwap.CodeReferralAdaptive
