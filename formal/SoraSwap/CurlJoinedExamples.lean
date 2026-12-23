/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CurlJoined

/-!
Examples of the initial capture pass only. CurlDispatchExamples checks
the final decision before writing. Synthetic bytes only. A two-character Basic password shows the difference
between adjacent and separated bodies. The JSON and URL encoders here are
identity functions. The release scanner supplies the standard Base64 encoder.
-/
namespace SoraSwap.CurlJoinedExamples
open CurlJoined
open CurlDelivery (Delivery Sample deliver Observed)
open CurlRelease (Capture)
open CurlRelease.Projection (release)
open CurlBinding.Projection (read descriptor)
open ClientEcho (Credentials utf8)
open Privacy (Bytes)

def codec : ResponseTokens.Codecs := ⟨id,id,id⟩
def creds : Credentials := ⟨none, some ("u","ab"), []⟩

def scan (out err : Bytes) (payloads : List Bytes) :=
  let capture : Capture := ⟨(true,out), (true,err), (true,[]), payloads.map (true, ·)⟩
  release codec creds (read creds.login (some (descriptor creds.login))) capture true true

def stamp (ino : Nat) : FileIdentity.Stamp := ⟨7,ino,9,0,32768,384,1,0,0,0⟩
def file (ino : Nat) : Sample := ⟨some (stamp ino),true,[1],true⟩
def stream (sizes : List Nat) : Sample := ⟨none,false,sizes,false⟩

/-- Stdout finishes and stderr stops after one byte. -/
def terminal : Delivery := ⟨9,stamp 1,[],[stream [1,1],stream [1,0]]⟩

theorem split_blocked :
    scan [97] [98] [] = none ∧ scan [] [] [[97],[98]] = none := by
  decide

theorem short_write :
    scan [111,107] [33,63] [] = some [[111,107],[33,63]] ∧
    (deliver terminal (scan [111,107] [33,63] [])).1 = false ∧
    joined streams (deliver terminal (scan [111,107] [33,63] [])).2 = [111,107,33] := by
  decide

def complete : Delivery := ⟨9,stamp 1,[],[stream [1,1],stream [1,1]]⟩

/-- The opening quote and backslash are on stdout, the escape code and
    closing quote on stderr. The observer can see the decoded newline. -/
theorem across_streams :
    scan [34,92] [110,34] [] = some [[34,92],[110,34]] ∧
    Observed (joined streams (deliver complete (scan [34,92] [110,34] [])).2) [10] := by
  refine ⟨by decide, .quoted (wire := [92,110]) ?_ ?_⟩
  · exact ⟨[],[34],rfl⟩
  · exact OutputEscapes.simple 110 10 rfl .nil

def receipt := bodies (· == "receipt")

def adjacent : Delivery :=
  ⟨9,stamp 1,["receipt","receipt","other"],[file 2,file 2,file 3,stream [],stream []]⟩

/-- The observer records two successive writes to a single path. -/
theorem repeated :
    Audience adjacent.paths receipt ∧
    (deliver adjacent (scan [] [] [[111],[107],[33]])).1 = true ∧
    joined receipt (deliver adjacent (scan [] [] [[111],[107],[33]])).2 = utf8 "ok" := by
  exact ⟨one_path "receipt" [] ["other"] 2 (by decide) (by decide), by decide⟩

def separated : Delivery :=
  ⟨9,stamp 1,["receipt","other","receipt"],[file 2,file 3,file 2,stream [],stream []]⟩

/-- The scanner checks a-b. An observer ignoring the middle destination
    can combine the other writes to recover the synthetic password. -/
theorem skipped_body :
    scan [] [] [[97],[45],[98]] = some [[97],[45],[98],[],[]] ∧
    (deliver separated (scan [] [] [[97],[45],[98]])).1 = true ∧
    joined receipt (deliver separated (scan [] [] [[97],[45],[98]])).2 = utf8 "ab" ∧
    ¬ Audience separated.paths receipt := by
  have permit : scan [] [] [[97],[45],[98]] = some [[97],[45],[98],[],[]] := by decide
  refine ⟨permit, by decide, by decide, ?_⟩
  intro audience
  have seen : Observed (joined receipt (deliver separated (some [[97],[45],[98],[],[]])).2)
      (utf8 "ab") := .literal ⟨[],[],rfl⟩
  exact (protected_output permit audience seen).1 "ab"
    ⟨by decide, _, .password (user := "u") rfl, .inl rfl⟩ ⟨[],[],rfl⟩

def mixed : Delivery := ⟨9,stamp 1,["receipt"],[file 2,stream [1],stream []]⟩

/-- The body precedes stdout in delivery but follows it in capture. -/
theorem reordered :
    scan [98] [] [[97]] = some [[97],[98],[]] ∧
    (deliver mixed (scan [98] [] [[97]])).1 = true ∧
    joined (fun _ => true) (deliver mixed (scan [98] [] [[97]])).2 = utf8 "ab" := by
  decide

end SoraSwap.CurlJoinedExamples
