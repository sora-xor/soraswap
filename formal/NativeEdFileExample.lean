/- SPDX-License-Identifier: Apache-2.0 -/
import NativeEdRelease
import NativeEdChecked

/-!
Both file endings release the same approved, signed payment. Omitting
the file from inspection or splitting the seed anywhere across two
inspected streams prevents release, including at either endpoint.
-/
namespace SoraSwap.NativeEdFileExample

open EdPublic (derive)
open SignedExample (sk pk)
open NativeSeriesExample (fund settings)
open NativePortfolioExample (main idle)
open NativePortfolioProof (events)
open SignedFunding (start root)
open NativePolicyExample (opening)
open NativeFunding (transfer)
open NativePrivateExample (keys log inspection selected covered chosen)
open NativePrivateRelease (Inspection)
open NativeEdExample (linked)
open NativeEdChecked (signatures)
open NativePrivateHistory (Linked)
open NativeEdVerify (output)
open NativeEdRelease (release Report Checked)
open InlineEnrollment (Provided)
open PrivateRecord (wire)
open AssetAccess (Entry)
open AssetPath (Rule)

theorem provided (lf : Bool) :
    Provided derive (inspection true).credentials (log sk lf) := by
  intro x hit
  obtain rfl := List.mem_singleton.mp hit
  refine ⟨⟨none,some (some (wire sk lf)),pk⟩,?_,?_⟩
  · simp [InlineSource.load,PrivateAdmission.admitted keys.1 lf,NativePrivateExample.source]
  · refine ⟨fun _ h => by contradiction,?_⟩
    intro bytes eq
    have same := Option.some.inj (Option.some.inj eq)
    exact ⟨_,selected lf,List.mem_singleton.mpr same.symm⟩

theorem hidden {n : Nat} {p : SignerTimeline.Population} {i : Nat}
    {table fs} {d : NativeSeries.Settings n} {plans s w bs}
    {xs : List (PrivateHistory.Observation p)} {a : Inspection}
    (used : CredentialBinding.Uses (xs.map PrivateHistory.event) i ∨ i ∈ a.idle)
    (bad : ¬ InlinePrivacy.Shielded (p.secret i) (NativePrivateRelease.stream a)) :
    release table fs d plans s w bs xs a = none := by
  rw [NativeEdRelease.filtered]
  split
  · rename_i ok
    exact (bad (InlinePrivacy.protected_iff.mpr (PrivateCoverage.signer ok used))).elim
  · rfl

def echo (cut : Nat) : Inspection :=
  { inspection true with files := [(true,sk.val.take cut),(true,sk.val.drop cut)] }

theorem suppressed {d : NativeSeries.Settings 2} {table fs plans s w bs} (lf : Bool) (cut : Nat) :
    release table fs d plans s w bs (log sk lf) (echo cut) = none := by
  apply hidden (i := 0)
  · exact .inl (.inl ⟨.browser NativeOwnerDelivery.delivery,List.mem_singleton_self _⟩)
  · intro safe
    exact safe.1.1.1 ⟨[],[],by simp [NativePrivateRelease.stream,echo,PermitFunding.people]⟩

def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out, ∀ k v h, ∃ z, ∀ v' h' pad,
    let d := settings v' h' pad
    let bs := [fund e k v h z]
    events [out] = [transfer] ∧ NativeFundingExample.Values [out] ∧
    ∀ lf, let publish := release table fs d [main,idle] start opening bs (log sk lf)
          Linked derive bs (log sk lf) ∧
          Report entries table fs d [main,idle] start opening bs z [out] (log sk lf) (inspection true) ∧
          publish (inspection true) = some [out] ∧ publish (inspection false) = none ∧
          ∀ cut, publish (echo cut) = none

theorem verified {entries table fs} (prior : NativePortfolioExample.Example entries table fs)
    (full : Checked entries table fs) : Example entries table fs := by
  obtain ⟨e,mem,identity,out,each⟩ := prior
  refine ⟨e,mem,identity,out,?_⟩
  intro k v h
  obtain ⟨z,test⟩ := each k v h
  refine ⟨z,?_⟩
  intro v' h' pad
  let d := settings v' h' pad
  let bs := [fund e k v h z]
  obtain ⟨exec,movement,_,_,_,accepted,_⟩ := test v' h' pad
  refine ⟨movement,NativeFundingExample.values movement,?_⟩
  intro lf
  have read := linked lf e k v h z
  have stable : PrivateHistory.Stable (log sk lf) := by
    intro i delivery a hit
    have same := List.mem_singleton.mp hit
    cases same
    exact chosen keys.1 lf
  have ok : output table fs d [main,idle] start opening bs (log sk lf) = some [out] := by
    refine NativeEdVerify.output_iff.mpr ⟨signatures lf,?_⟩
    apply (NativePrivateHistory.output_iff read).mpr
    refine ⟨stable,?_⟩
    have yes := (NativeCredentialExample.exact_key e k v h z).mpr NativeEdExample.pair
    rw [NativeCredentialPrivacy.output,yes,NativeCredentials.run,ite_eq_left rfl]
    exact accepted
  have report := full d [main,idle] start opening bs z [out] (log sk lf) (inspection true)
    read (provided lf) (fun _ => rfl) NativeFunding.matches_initial NativeFunding.safe
    exec ok rfl (covered lf true).1
  refine ⟨read,report,report.released,?_,suppressed lf⟩
  rw [NativeEdRelease.filtered,(covered lf false).2]
  rfl

end SoraSwap.NativeEdFileExample
