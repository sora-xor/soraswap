/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CurlDispatch

/-!
Observable results of release_curl_output. The fanout status is exposed
only after the capture checks pass. Even the final scan can depend on
a credential, so equality of payloads alone cannot imply secrecy.
-/
namespace SoraSwap.CurlTranscript
open CurlDelivery (Delivery Entry deliver observe)
open CurlRelease.Projection (release outputs)
open CurlDispatch (dispatch)
open Privacy (Bytes)

structure Attempt where
  enc : ResponseTokens.Codecs
  credentials : ClientEcho.Credentials
  pipe : Option Bytes
  capture : CurlRelease.Capture
  curlOK : Bool
  fanoutOK : Bool

/-- Result before any attempt to open a destination. -/
inductive Verdict where
  | suppressed
  | incomplete
  | publish
  deriving DecidableEq

def Attempt.initial (a : Attempt) :=
  release a.enc a.credentials a.pipe a.capture false true

def Attempt.payload (a : Attempt) (paths : List String) :=
  dispatch paths a.enc a.credentials a.pipe a.capture a.curlOK a.fanoutOK

def Attempt.verdict (a : Attempt) (paths : List String) : Verdict :=
  if paths.length == a.capture.bodies.length && a.initial.isSome && a.curlOK && !a.fanoutOK then .incomplete
  else if (a.payload paths).isSome then .publish else .suppressed

def Attempt.answer (a : Attempt) (d : Delivery) : Nat × List Entry :=
  match a.verdict d.paths with
  | .suppressed => (1,[])
  | .incomplete => (3,[])
  | .publish =>
    let written := deliver d (a.payload d.paths)
    (if written.1 then 0 else 4,written.2)

def Attempt.shape (a : Attempt) (d : Delivery) :=
  ((a.answer d).1,(a.answer d).2.map Entry.shape)

def disclosed (status : Nat) : Verdict :=
  if status = 1 then .suppressed else if status = 3 then .incomplete else .publish

variable {a b : Attempt} {d : Delivery} {paths : List String} {out : List Bytes}

theorem publish (ok : a.payload paths = some out) :
    a.verdict paths = .publish ∧ out = outputs a.capture := by
  have first := (CurlDispatch.accepted.mp ok).1
  have valid := (CurlRelease.released_iff.mp first).2.2.2.1
  refine ⟨?_,CurlRelease.exact_output first⟩
  by_cases success : a.curlOK = true
  · simp [Attempt.verdict,ok,valid success]
  simp [Attempt.verdict,ok,success]

theorem publish_iff : a.verdict paths = .publish ↔ (a.payload paths).isSome = true := by
  cases h : a.payload paths with
  | some out => simp [(publish h).1]
  | none =>
    unfold Attempt.verdict
    rw [h]
    split <;> simp

theorem fanout :
    a.answer d = (3,[]) ↔ d.paths.length = a.capture.bodies.length ∧
    a.initial.isSome = true ∧ a.curlOK = true ∧ a.fanoutOK = false := by
  suffices a.answer d = (3,[]) ↔ a.verdict d.paths = .incomplete by
    rw [this]
    simp only [Attempt.verdict,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true']
    grind
  unfold Attempt.answer
  cases a.verdict d.paths <;> simp
  split <;> simp

theorem writes : (a.answer d).2 = (deliver d (a.payload d.paths)).2 := by
  cases h : a.payload d.paths with
  | some out => simp [Attempt.answer,(publish h).1,h]
  | none =>
    have bad : a.verdict d.paths ≠ .publish := by simp [publish_iff,h]
    cases v : a.verdict d.paths <;> simp [Attempt.answer,v,deliver] at *

theorem readback {part : Bytes} (seen : CurlDispatch.Slice d.paths (a.answer d).2 part) :
    ClientEcho.Projection.passed (CurlRelease.Projection.codecs a.enc) a.credentials
      [(true,part)] = true := by
  rw [writes] at seen
  exact CurlDispatch.prefix_scan seen

theorem observed : disclosed (a.answer d).1 = a.verdict d.paths := by
  unfold Attempt.answer
  cases a.verdict d.paths
  · rfl
  · rfl
  · dsimp only
    split <;> rfl

theorem payload_eq (same : a.verdict paths = b.verdict paths)
    (publicBytes : a.verdict paths = .publish → outputs a.capture = outputs b.capture) :
    a.payload paths = b.payload paths := by
  cases left : a.payload paths <;> cases right : b.payload paths
  · rfl
  · have yes := same.trans (publish right).1
    simp [publish_iff,left] at yes
  · have yes := same.symm.trans (publish left).1
    simp [publish_iff,right] at yes
  rw [(publish left).2,(publish right).2,publicBytes (publish left).1]

theorem answers (same : a.verdict d.paths = b.verdict d.paths)
    (publicBytes : a.verdict d.paths = .publish → outputs a.capture = outputs b.capture) :
    a.answer d = b.answer d := by
  unfold Attempt.answer
  rw [same,payload_eq same publicBytes]

theorem shapes (same : a.verdict d.paths = b.verdict d.paths)
    (lengths : a.verdict d.paths = .publish →
      (outputs a.capture).map List.length = (outputs b.capture).map List.length) :
    a.shape d = b.shape d := by
  have sizes : (a.payload d.paths).map (List.map List.length) =
      (b.payload d.paths).map (List.map List.length) := by
    cases left : a.payload d.paths <;> cases right : b.payload d.paths
    · rfl
    · have yes := same.trans (publish right).1
      simp [publish_iff,left] at yes
    · have yes := same.symm.trans (publish left).1
      simp [publish_iff,right] at yes
    simp only [Option.map_some,(publish left).2,(publish right).2,lengths (publish left).1]
  have writes := CurlDelivery.lengths_suffice d sizes
  simp only [observe,Prod.mk.injEq] at writes
  unfold Attempt.shape Attempt.answer
  rw [same]
  cases b.verdict d.paths <;> simp [writes.1,writes.2]

/-- Each next attempt and its writer samples can depend on the previous
    observations, in newest-first order. The two environments must agree
    on writer choices and each next public disclosure at a common history. -/
def transcript {α : Type} (next : List α → α) : Nat → List α
  | 0 => []
  | n + 1 => let prior := transcript next n; next prior :: prior

theorem adaptive {α : Type} (observe : Attempt → Delivery → α)
    (writer : List α → Delivery) (left right : List α → Attempt)
    (agree : ∀ past, observe (left past) (writer past) = observe (right past) (writer past))
    (n : Nat) :
    transcript (fun past => observe (left past) (writer past)) n =
      transcript (fun past => observe (right past) (writer past)) n := by
  exact congrArg (fun next => transcript next n) (funext agree)

theorem repeated (writer : List (Nat × List Entry) → Delivery)
    (left right : List (Nat × List Entry) → Attempt)
    (same : ∀ past, (left past).verdict (writer past).paths =
      (right past).verdict (writer past).paths)
    (bytes : ∀ past, (left past).verdict (writer past).paths = .publish →
      outputs (left past).capture = outputs (right past).capture) (n : Nat) :
    transcript (fun past => (left past).answer (writer past)) n =
      transcript (fun past => (right past).answer (writer past)) n :=
  adaptive Attempt.answer writer left right (fun past => answers (same past) (bytes past)) n

abbrev Shape := Nat × List (CurlDelivery.Target × Option FileIdentity.Stamp × List Nat)

theorem repeated_shapes (writer : List Shape → Delivery) (left right : List Shape → Attempt)
    (same : ∀ past, (left past).verdict (writer past).paths =
      (right past).verdict (writer past).paths)
    (lengths : ∀ past, (left past).verdict (writer past).paths = .publish →
      (outputs (left past).capture).map List.length = (outputs (right past).capture).map List.length)
    (n : Nat) :
    transcript (fun past => (left past).shape (writer past)) n =
      transcript (fun past => (right past).shape (writer past)) n :=
  adaptive Attempt.shape writer left right (fun past => shapes (same past) (lengths past)) n

/-- Equal observed traces necessarily reveal the same coarse verdict. -/
theorem observable (same : a.shape d = b.shape d) : a.verdict d.paths = b.verdict d.paths := by
  have status : (a.answer d).1 = (b.answer d).1 := congrArg (fun r : Shape => r.1) same
  exact observed.symm.trans ((congrArg disclosed status).trans observed)

end SoraSwap.CurlTranscript
