/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorSession
import SoraSwap.CodeOperatorRelease

/-! A caller chooses its next action from prior replies. For equal
public views and matching records in the writer scope, acceptance bits
explain every possible difference in the modeled responses. -/
namespace SoraSwap.CodeOperatorAdaptive
open CodeOperatorSession (Scope Same within context inputs advance score preserve)
open CodeOperatorHistory (Attempt)
open CodeOperatorPrivacy (observe)
open CodeOperatorReceipt (Receipt)
open CodeOperatorRelease (Chunks)
open CodeOperatorRead (View ask)
open CodeOperatorSelect (Registry)
open CodePolicy (Loaded)
open OperatorExecution (State Context)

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
  | read (f : Context n) (v : View m) (next : Option (List Nat) → Plan n b)
  | write (a : Attempt n m) (access : within b a) (next : Reply n → Plan n b)

abbrev Policy (n m : Nat) := State n m → Attempt n m → Ledger.Admit n

variable {d : Registry} {b : Scope m}

def collect (file : CodeImage.File) (d : Registry) (grant : Policy n m) :
    State n m → (Fin m → Nat) → Plan n b → List (Response n)
  | _,_,.done => []
  | s,h,.read f v next =>
    let data := ask file f s h v
    .view data :: collect file d grant s h (next data)
  | s,h,.write a _ next =>
    let active := context a (grant s a)
    let row := observe file d s active
    .writer row :: collect file d grant (advance file d s active)
      (score file d s active h) (next row)

theorem visible {x : Loaded} (ok : CodeOperatorImage.Checked x) {s t : State n m}
    (same : Same b s t) (f : Context n) (h : Fin m → Nat) (v : View m) :
    ask x.file f s h v = ask x.file f t h v := by
  rw [CodeOperatorRead.exactView ok,CodeOperatorRead.exactView ok]
  exact congrArg some (CodeOperatorSession.view same h v)

theorem disclosure {x : Loaded} (ok : CodeOperatorImage.Checked x)
    (grant other : Policy n m) {s t : State n m} (same : Same b s t) (h : Fin m → Nat) (plan : Plan n b) :
    collect x.file d grant s h plan = collect x.file d other t h plan ↔
      (collect x.file d grant s h plan).filterMap bit =
      (collect x.file d other t h plan).filterMap bit := by
  refine ⟨fun eq => congrArg (List.filterMap bit) eq,?_⟩
  induction plan generalizing s t h with
  | done => exact fun _ => rfl
  | read f v next ih =>
    simp only [collect,visible ok same f h v,List.filterMap_cons,bit,List.cons.injEq,true_and]
    exact ih _ same h
  | write a access next ih =>
    simp only [collect,List.filterMap_cons,bit,List.cons.injEq]
    rintro ⟨decision,tail⟩
    have first : observe x.file d s (context a (grant s a)) =
        observe x.file d t (context a (other t a)) :=
      (CodeOperatorPrivacy.admission (a := context a (grant s a)) (b := context a (other t a))
        (d := d) (g := d) (s := s) (t := t) ok rfl (congrArg CodeOperatorPrivacy.mask (inputs same access))).mpr decision
    obtain ⟨later,eq⟩ := preserve (a := a) (file := x.file) (d := d) (grant := grant s a)
      (other := other t a) same access decision
    rw [first,eq] at tail ⊢
    exact ⟨rfl,ih _ later _ tail⟩

def release (file : CodeImage.File) (d : Registry) (grant : Policy n m) (s : State n m)
    (h : Fin m → Nat) (plan : Plan n b)
    (render : List (Response n) → Chunks) (prior later : Chunks)
    (c : ResponseTokens.Codecs) (creds : ClientEcho.Credentials)
    {p : SignerTimeline.Population} (es : List (SignerTimeline.Event p))
    (idle : List Nat) (texts : List String) : Option Chunks := do
  let all := prior ++ render (collect file d grant s h plan) ++ later
  guard (PrivateCoverage.scan c creds es idle texts all)
  return all

variable {file : CodeImage.File} {grant : Policy n m} {s : State n m} {h : Fin m → Nat} {plan : Plan n b}
  {render : List (Response n) → Chunks} {prior later chunks : Chunks}
  {c : ResponseTokens.Codecs} {creds : ClientEcho.Credentials}
  {p : SignerTimeline.Population} {es : List (SignerTimeline.Event p)}
  {idle : List Nat} {texts : List String}

theorem safe
    (emitted : release file d grant s h plan render prior later c creds es idle texts = some chunks) :
    chunks = prior ++ render (collect file d grant s h plan) ++ later ∧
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

end SoraSwap.CodeOperatorAdaptive
