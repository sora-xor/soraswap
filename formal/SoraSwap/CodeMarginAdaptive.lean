/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginSession
import SoraSwap.CodeMarginRelease

/-! A caller chooses its next action from prior replies. For equal
public row data and owners of keys subject to comparison, acceptance bits
explain every possible difference in the modeled responses. -/
namespace SoraSwap.CodeMarginAdaptive
open CodeMarginScope (Scope Same within context masked)
open CodeMarginSession (commit preserve book)
open CodeMarginHistory (Attempt)
open CodeMarginPrivacy (observe)
open CodeMarginPublic (Receipt)
open CodeMarginRelease (Chunks)
open CodeMarginRead (View ask)
open CodePolicy (Loaded)
open MarginExecution (Config State)

variable {n m : Nat}

abbrev Reply (n : Nat) := Option (Receipt n) × Bool

inductive Response (n : Nat) where
  | view (data : Option (List Nat))
  | writer (r : Reply n)

def bit : Response n → Option Bool
  | .view _ => none
  | .writer r => some r.2

inductive Plan (n : Nat) (b : Scope m) where
  | done
  | read (f : Fin n) (v : View m 1) (next : Option (List Nat) → Plan n b)
  | write (a : Attempt n m) (access : within b a) (next : Reply n → Plan n b)

abbrev Policy (n m : Nat) := State n m → Attempt n m → Ledger.Admit n

variable {d : CodeMarginCommit.Presence} {b : Scope m} {cfg : Config n}

def read (file : CodeImage.File) (cfg : Config n) (s : State n m)
    (f : Fin n) (v : View m 1) :=
  ask file f (book cfg s) v

def collect (file : CodeImage.File) (d : CodeMarginCommit.Presence) (cfg : Config n) (grant : Policy n m) :
    State n m → Plan n b → List (Response n)
  | _,.done => []
  | s,.read f v next =>
    let data := read file cfg s f v
    .view data :: collect file d cfg grant s (next data)
  | s,.write a _ next =>
    let active := context a (grant s a)
    let row := observe file d cfg s active
    .writer row :: collect file d cfg grant (commit file d cfg s active) (next row)

theorem visible {x : Loaded} (ok : CodeMarginImage.Checked x) {s t : State n m}
    (same : Same b s t) (f : Fin n) (v : View m 1) :
    read x.file cfg s f v = read x.file cfg t f v := by
  rw [read,read,CodeMarginRead.exactView ok,CodeMarginRead.exactView ok]
  exact congrArg some (CodeMarginSession.view same v)

theorem disclosure {x : Loaded} (ok : CodeMarginImage.Checked x)
    (grant other : Policy n m) {s t : State n m} (same : Same b s t) (plan : Plan n b) :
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
      (CodeMarginPrivacy.admission (a := context a (grant s a)) (b := context a (other t a))
        (d := d) (g := d) (c := cfg) (v := cfg) (s := s) (t := t) ok rfl (CodeMarginScope.masked same access _ _ _)).mpr decision
    have later := preserve (a := a) (d := d) (c := cfg) (grant := grant s a) (other := other t a)
      ok same decision
    rw [first] at tail ⊢
    exact ⟨rfl,ih _ later tail⟩

def release (file : CodeImage.File) (d : CodeMarginCommit.Presence) (cfg : Config n) (grant : Policy n m) (s : State n m) (plan : Plan n b)
    (render : List (Response n) → Chunks) (prior later : Chunks)
    (c : ResponseTokens.Codecs) (creds : ClientEcho.Credentials)
    {p : SignerTimeline.Population} (es : List (SignerTimeline.Event p))
    (idle : List Nat) (texts : List String) : Option Chunks := do
  let all := prior ++ render (collect file d cfg grant s plan) ++ later
  guard (PrivateCoverage.scan c creds es idle texts all)
  return all

variable {file : CodeImage.File} {grant : Policy n m} {s : State n m} {plan : Plan n b}
  {render : List (Response n) → Chunks} {prior later chunks : Chunks}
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

end SoraSwap.CodeMarginAdaptive
