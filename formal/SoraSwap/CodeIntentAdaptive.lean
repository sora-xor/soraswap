/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentSession
import SoraSwap.CodeIntentRelease

/-!
A caller can mix public queries and writes and branch on all previous
answers. Replay may vary balances and admission policies. Under the
scoped agreement, the only possible distinction in these responses is
explained by the sequence of admission decisions.
-/
namespace SoraSwap.CodeIntentAdaptive
open CodeIntentSession (Scope Same within context masked preserve)
open CodeIntentPrivacy (observe)
open CodeIntentReceipt (Receipt)
open CodeIntentRelease (Chunks)
open CodeIntentRead (query)
open CodeIntentCommit (commit)
open CodePolicy (Loaded)
open Escrow (Config State)
open EscrowExecution (Context Call)
open Ledger (Admit)
open CodeIntentSelect (Registry)

variable {n : Nat}

abbrev Reply (n : Nat) := Option (Receipt n) × Bool

inductive Response (n : Nat) where
  | view (data : Option (List Nat))
  | writer (r : Reply n)

def bit : Response n → Option Bool
  | .view _ => none
  | .writer r => some r.2

inductive Plan (n : Nat) (b : Scope) where
  | done
  | read (ctx : Context n) (i : Nat) (access : b.view i) (next : Option (List Nat) → Plan n b)
  | ask (ctx : Context n) (i : Nat) (op : Call n)
      (access : within b ctx i op) (next : Reply n → Plan n b)

abbrev Policy (n : Nat) := State n → Context n → Nat → Call n → Admit n

variable {m : Registry} {b : Scope} {cfg : Config n}

def collect (file : CodeImage.File) (m : Registry) (cfg : Config n) (grant : Policy n) :
    State n → Plan n b → List (Response n)
  | _,.done => []
  | s,.read ctx i _ next =>
    let data := query file m cfg ctx s i
    .view data :: collect file m cfg grant s (next data)
  | s,.ask ctx i op _ next =>
    let active := context ctx (grant s ctx i op)
    let row := observe file m cfg active s i op
    .writer row :: collect file m cfg grant (commit file m cfg active s i op) (next row)

theorem disclosure {x : Loaded} (ok : CodeIntentImage.Checked x)
    (grant other : Policy n) {s t : State n} (same : Same b s t) (plan : Plan n b) :
    collect x.file m cfg grant s plan = collect x.file m cfg other t plan ↔
      (collect x.file m cfg grant s plan).filterMap bit =
      (collect x.file m cfg other t plan).filterMap bit := by
  refine ⟨fun eq => congrArg (List.filterMap bit) eq,?_⟩
  induction plan generalizing s t with
  | done => exact fun _ => rfl
  | read ctx i access next ih =>
    simp only [collect,CodeIntentRead.read ok,same.visible _ access,List.filterMap_cons,
      bit,List.cons.injEq,true_and]
    exact ih _ same
  | ask ctx i op access next ih =>
    simp only [collect,List.filterMap_cons,bit,List.cons.injEq]
    rintro ⟨decision,tail⟩
    have first : observe x.file m cfg (context ctx (grant s ctx i op)) s i op =
        observe x.file m cfg (context ctx (other t ctx i op)) t i op :=
      (CodeIntentPrivacy.admission ok (masked same access)).mpr decision
    have later := preserve (m := m) (c := cfg) (grant := grant s ctx i op) (other := other t ctx i op)
      ok same access decision
    rw [first] at tail ⊢
    exact ⟨rfl,ih _ later tail⟩

def release (file : CodeImage.File) (m : Registry) (cfg : Config n) (grant : Policy n) (s : State n) (plan : Plan n b)
    (render : List (Response n) → Chunks) (prior later : Chunks)
    (c : ResponseTokens.Codecs) (creds : ClientEcho.Credentials)
    {p : SignerTimeline.Population} (es : List (SignerTimeline.Event p))
    (idle : List Nat) (texts : List String) : Option Chunks := do
  let all := prior ++ render (collect file m cfg grant s plan) ++ later
  guard (PrivateCoverage.scan c creds es idle texts all)
  return all

variable {file : CodeImage.File} {grant : Policy n} {s : State n} {plan : Plan n b}
  {render : List (Response n) → Chunks} {prior later chunks : Chunks}
  {c : ResponseTokens.Codecs} {creds : ClientEcho.Credentials}
  {p : SignerTimeline.Population} {es : List (SignerTimeline.Event p)}
  {idle : List Nat} {texts : List String}

theorem safe
    (emitted : release file m cfg grant s plan render prior later c creds es idle texts = some chunks) :
    chunks = prior ++ render (collect file m cfg grant s plan) ++ later ∧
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

end SoraSwap.CodeIntentAdaptive
