/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBridgeSession
import SoraSwap.CodeBridgeRelease

/-!
Adaptive callers may branch on any receipt, including errors. The
sequence of admission bits captures the entire difference between two
observations when their public inputs and scoped storage agree.
-/
namespace SoraSwap.CodeBridgeAdaptive
open CodeBridgeSession (Scope Same within masked update preserve)
open CodeBridgeSelect (Encoding)
open CodeBridgeReceipt (Receipt observe)
open CodeBridgeRelease (Chunks)
open CodePolicy (Loaded)
open BridgePosted (Manager State Action)
open Ledger (Admit)

variable {n : Nat}

abbrev Response (n : Nat) := Option (Receipt n) × Bool

inductive Plan (n : Nat) (b : Scope) where
  | done
  | ask (z : Encoding) (c : Manager n) (a : Fin n) (op : Action n)
      (access : within b c op) (next : Response n → Plan n b)

variable {b : Scope}

def collect (file : CodeImage.File) (grant : Admit n) :
    State n → Plan n b → List (Response n)
  | _,.done => []
  | s,.ask z c a op _ next =>
    let row := observe file z c grant s a op
    row :: collect file grant (update file z c grant s a op) (next row)

theorem disclosure {x : Loaded} (ok : CodeBridgeImage.Checked x)
    (grant other : Admit n) {s t : State n} (same : Same b s t) (plan : Plan n b) :
    collect x.file grant s plan = collect x.file other t plan ↔
      (collect x.file grant s plan).map Prod.snd = (collect x.file other t plan).map Prod.snd := by
  refine ⟨fun eq => congrArg (List.map Prod.snd) eq,?_⟩
  induction plan generalizing s t with
  | done => exact fun _ => rfl
  | ask z c a op access next ih =>
    simp only [collect,List.map_cons,List.cons.injEq]
    rintro ⟨bit,tail⟩
    have first : observe x.file z c grant s a op = observe x.file z c other t a op :=
      (CodeBridgePrivacy.admission ok (masked same access)).mpr bit
    have later := preserve (c := c) (op := op) (a := a) (z := z)
      (grant := grant) (other := other) ok same bit
    rw [first] at tail ⊢
    exact ⟨rfl,ih _ later tail⟩

def release (file : CodeImage.File) (grant : Admit n) (s : State n) (plan : Plan n b)
    (render : List (Response n) → Chunks) (prior later : Chunks)
    (c : ResponseTokens.Codecs) (creds : ClientEcho.Credentials)
    {p : SignerTimeline.Population} (es : List (SignerTimeline.Event p))
    (idle : List Nat) (texts : List String) : Option Chunks := do
  let all := prior ++ render (collect file grant s plan) ++ later
  guard (PrivateCoverage.scan c creds es idle texts all)
  return all

variable {file : CodeImage.File} {grant : Admit n} {s : State n} {plan : Plan n b}
  {render : List (Response n) → Chunks} {prior later chunks : Chunks}
  {c : ResponseTokens.Codecs} {creds : ClientEcho.Credentials}
  {p : SignerTimeline.Population} {es : List (SignerTimeline.Event p)}
  {idle : List Nat} {texts : List String}

theorem safe
    (emitted : release file grant s plan render prior later c creds es idle texts = some chunks) :
    chunks = prior ++ render (collect file grant s plan) ++ later ∧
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

end SoraSwap.CodeBridgeAdaptive
