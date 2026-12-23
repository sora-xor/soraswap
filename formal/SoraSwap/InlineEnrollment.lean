/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.InlineSource

/-!
Use raw source correspondence to discharge the signers' coverage check.
The signer's successful history excludes exposures. Browser releases
also compare the two private inputs. Other signatures need their own
observed source. Idle keys and additional text stay separate choices.
-/
namespace SoraSwap.InlineEnrollment

open ClientEcho (Credentials)
open InlineSource (Input load Supplied Admitted)
open PrivateHistory (Observation Stable event passed)
open PrivateCoverage (ready scan includes)
open SignerTimeline (Population)
open CredentialBinding (Derive)
open ResponseTokens (Codecs)
open SigningFiles (Bytes)

def SuppliedKey (derive : Derive) (creds : Credentials) (key : SigningBoundary.Seed) :=
  ∃ x, Admitted derive x key ∧ Supplied creds x

def present (derive : Derive) (creds : Credentials) {p : Population} : Observation p → Prop
  | .browser _ _ a => ∃ x, load derive x = some a ∧ Supplied creds x
  | .other i _ | .detached i _ => SuppliedKey derive creds (p.secret i)
  | .key _ | .password _ => True

def Provided (derive : Derive) (creds : Credentials) {p : Population}
    (xs : List (Observation p)) :=
  ∀ x ∈ xs, present derive creds x

variable {p : Population} {derive : Derive} {xs ys : List (Observation p)}
  {creds : Credentials} {c : Codecs} {extra : List Nat} {secrets : List String}
  {files : List (Bool × Bytes)}

theorem append :
    Provided derive creds (xs ++ ys) ↔ Provided derive creds xs ∧ Provided derive creds ys := by
  simp only [Provided,List.forall_mem_append]

theorem supplied (inputs : Provided derive creds xs) (ok : passed derive xs = true) :
    (xs.map event).all (PrivateCoverage.covered c creds) = true := by
  have good := ok
  rw [PrivateHistory.split_check,Bool.and_eq_true,PrivateHistory.stable_iff] at good
  have same := good.1
  rw [List.all_eq_true]
  intro e mem
  obtain ⟨x,hit,rfl⟩ := List.mem_map.mp mem
  have source := inputs _ hit
  have inspected := List.all_eq_true.mp ok _ hit
  cases x with
  | browser i d a =>
    obtain ⟨x,read,provided⟩ := source
    exact InlineSource.supplied (InlineSource.loaded.mp ⟨_,read,same i d a hit⟩) provided
  | other | detached =>
    all_goals
      obtain ⟨_,admitted,supplied⟩ := source
      exact InlineSource.supplied admitted supplied
  | key | password => contradiction

theorem reduction (inputs : Provided derive creds xs) (ok : passed derive xs = true) :
    ready c creds (xs.map event) extra secrets = ready (p := p) c creds [] extra secrets := by
  rw [ready,supplied inputs ok,ready,List.all_nil]

theorem scan_iff (inputs : Provided derive creds xs) (ok : passed derive xs = true) :
    scan c creds (xs.map event) extra secrets files = true ↔
      ready (p := p) c creds [] extra secrets = true ∧ ClientEcho.Projection.passed c creds files = true := by
  rw [scan,reduction inputs ok,Bool.and_eq_true]

theorem automatic (inputs : Provided derive creds xs) (ok : passed derive xs = true) :
    scan c creds (xs.map event) [] [] files = ClientEcho.Projection.passed c creds files := by
  rw [scan,reduction inputs ok]; rfl

theorem browser (inputs : Provided derive creds xs) (same : Stable xs)
    {i : Nat} {d : BrowserSubmission.Delivery (p.context i)} {a : PrivateSelection.Material}
    (seen : Observation.browser i d a ∈ xs) :
    ∃ x, load derive x = some a ∧ Supplied creds x ∧ Admitted derive x (p.secret i) := by
  obtain ⟨x,raw,provided⟩ := inputs _ seen
  exact ⟨x,raw,provided,InlineSource.loaded.mp ⟨_,raw,same i d a seen⟩⟩

end SoraSwap.InlineEnrollment
