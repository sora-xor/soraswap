/- SPDX-License-Identifier: Apache-2.0 -/
import NativePrivateRelease

/-!
Two private reads of the same synthetic browser release. The fixture's
constant derivation deliberately maps distinct seeds to one public key.
No cryptographic operation, file I/O or real credential is involved.
-/
namespace SoraSwap.NativePrivateExample

open PrivateHistory (Observation Authentic event passed)
open PrivateSelection (Material Chosen config)
open PrivateRecord (Nonzero wire)
open NativeCredentialExample (fixture)
open NativePrivateHistory (Linked output)
open NativePrivatePayment (Via)
open NativePrivateRelease (Checked Report release)
open SignedExample (sk pk)
open PermitFunding (people)
open NativeOwnerDelivery (delivery)
open NativeSeriesExample (fund settings)
open NativePortfolioExample (main idle)
open NativePortfolioProof (events)
open SignedFunding (start root)
open NativePolicyExample (opening)
open NativeFunding (transfer)
open AssetAccess (Entry)
open AssetPath (Rule)

def source (k : SigningBoundary.Seed) (lf : Bool) : Material :=
  ⟨none,some (some (wire k lf)),pk⟩

def log (k : SigningBoundary.Seed) (lf : Bool) : List (Observation people) :=
  [.browser 0 delivery (source k lf)]

theorem keys : Nonzero sk ∧ Nonzero pk ∧ pk ≠ sk := by
  exact ⟨⟨0x9d,by decide +kernel,by decide⟩,⟨0xd7,by decide +kernel,by decide⟩,
    NativeCredentialExample.pair.2⟩

theorem chosen {k : SigningBoundary.Seed} (good : Nonzero k) (lf : Bool) :
    Chosen (source k lf) k :=
  .inr ⟨rfl,good,lf,rfl⟩

theorem authentic {k : SigningBoundary.Seed} (good : Nonzero k) (lf : Bool) :
    Authentic fixture (log k lf) := by
  intro x hit
  obtain rfl := List.mem_singleton.mp hit
  exact ⟨369,369,NativeCredentialReceipt.read_ok
    (PrivateSelection.borrowed.mpr ⟨k,chosen good lf,rfl,rfl⟩)⟩

theorem linked {seed : SigningBoundary.Seed} (good : Nonzero seed) (lf : Bool) (e k v h z) :
    Linked fixture [fund e k v h z] (log seed lf) :=
  ⟨authentic good lf,rfl⟩

theorem matching (lf : Bool) : passed fixture (log sk lf) = true := by
  have good : PrivateHistory.Stable (log sk lf) := by
    intro i d a hit
    have eq := List.mem_singleton.mp hit
    cases eq
    exact chosen keys.1 lf
  rw [PrivateHistory.split_check,PrivateHistory.stable_iff.mpr good,Bool.true_and]
  change CredentialReceipt.check [.browser pk pk] = true
  decide +kernel

/-- Equal event projections and identical public keys can still have
    different input bytes. The private read must be picked by index. -/
theorem repeated :
    let xs := log sk false ++ log sk true
    let send := SignerTimeline.Event.send (p := people) 0 (.browser delivery)
    xs.map event = [send,send] ∧ passed fixture xs = true ∧
    PrivatePosition.At fixture xs [] 0 delivery [send] ∧
    PrivatePosition.At fixture xs [send] 0 delivery [] ∧
    xs[0]? = some (.browser 0 delivery (source sk false)) ∧
    xs[1]? = some (.browser 0 delivery (source sk true)) ∧
    (source sk false).file ≠ (source sk true).file := by
  intro xs send
  have native : Authentic fixture xs := by
    intro x mem
    exact (List.mem_append.mp mem).elim (authentic keys.1 false x) (authentic keys.1 true x)
  have yes : passed fixture xs = true := by
    rw [PrivateHistory.append,matching,matching]; rfl
  have same := ((PrivateHistory.passed_iff native).mp yes).1
  refine ⟨rfl,yes,PrivatePosition.located native same rfl,
    PrivatePosition.located native same rfl,rfl,rfl,?_⟩
  intro eq
  exact Bool.false_ne_true (PrivateRecord.unique
    (Option.some.inj (Option.some.inj eq))).2

theorem changed (lf : Bool) :
    (log pk lf).map event = (log sk lf).map event ∧
    (log pk lf).map (PrivateHistory.receipt fixture) =
      (log sk lf).map (PrivateHistory.receipt fixture) ∧
    passed fixture (log pk lf) = false := by
  refine ⟨rfl,rfl,?_⟩
  have bad : (log pk lf).all PrivateHistory.stable = false :=
    (PrivateHistory.changed_iff (authentic keys.2.1 lf)).mpr
      ⟨0,delivery,source pk lf,pk,List.mem_singleton_self _,chosen keys.2.1 lf,rfl,keys.2.2⟩
  rw [PrivateHistory.split_check,bad,Bool.false_and]

theorem later (lf : Bool) (rest : List (Observation people)) :
    passed fixture (log sk lf ++ log pk lf ++ rest) = false := by
  rw [PrivateHistory.append,PrivateHistory.append,(changed lf).2.2,Bool.and_false,Bool.false_and]

/-- Two public braces, identity text codecs and one optional synthetic token.
    The binary, hex and Base64 seed checks are the ordinary CLI models. -/
def inspection (supplied : Bool) : NativePrivateRelease.Inspection :=
  ⟨⟨id,id,id⟩,⟨none,none,if supplied then [PrivateRecord.text sk] else []⟩,
    [],[],[(true,[123,125])]⟩

theorem selected (lf : Bool) :
    [wire sk lf].mapM PrivateToken.token = some (inspection true).credentials.files := by
  simp only [List.mapM_cons,List.mapM_nil,PrivateToken.native (PrivateAdmission.admitted keys.1 lf)]
  rfl

theorem covered (lf : Bool) (supply : Bool) :
    let a := inspection supply
    ClientEcho.Projection.passed a.codecs a.credentials a.files = true ∧
    PrivateCoverage.scan a.codecs a.credentials ((log sk lf).map event)
      a.idle a.privateText a.files = supply := by
  intro a
  have raw : ClientEcho.Projection.passed a.codecs a.credentials a.files = true := by
    cases supply <;> decide +kernel
  refine ⟨raw,?_⟩
  rw [PrivateCoverage.scan,raw,Bool.and_true]
  cases supply
  · rfl
  · have hit : PrivateCoverage.includes (inspection true).codecs
        (inspection true).credentials sk = true :=
      PrivateCoverage.supplied (selected lf) (List.mem_singleton_self _)
        (PrivateAdmission.admitted keys.1 lf)
    change (PrivateCoverage.includes (inspection true).codecs (inspection true).credentials sk &&
      true && true && true) = true
    rw [hit]; rfl

def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out, ∀ k v h, ∃ z, ∀ v' h' pad lf,
    let d := settings v' h' pad
    let bs := [fund e k v h z]
    let check := output table fs fixture d [main,idle] start opening bs
    let publish := release table fs fixture d [main,idle] start opening bs (log sk lf)
    events [out] = [transfer] ∧
    Linked fixture bs (log sk lf) ∧ Linked fixture bs (log pk lf) ∧
    check (log sk lf) = some [out] ∧ check (log pk lf) = none ∧
    publish (inspection true) = some [out] ∧ publish (inspection false) = none ∧
    Report entries table fs fixture d [main,idle] start opening bs z [out] (log sk lf) (inspection true) ∧
    NativeCredentials.Authorized fixture d start bs [] transfer []
      (Via fixture d [main,idle] start bs (log sk lf) [] transfer)

theorem verified {entries table fs} (prior : NativePortfolioExample.Example entries table fs)
    (full : Checked entries table fs) : Example entries table fs := by
  obtain ⟨e,mem,identity,out,each⟩ := prior
  refine ⟨e,mem,identity,out,?_⟩
  intro k v h
  obtain ⟨z,test⟩ := each k v h
  refine ⟨z,?_⟩
  intro v' h' pad lf
  let d := settings v' h' pad
  let bs := [fund e k v h z]
  obtain ⟨exec,movement,_,_,_,accepted,_⟩ := test v' h' pad
  have seen := linked keys.1 lf e k v h z
  have yes : output table fs fixture d [main,idle] start opening bs (log sk lf) = some [out] := by
    rw [output,matching,NativeCredentials.run,ite_eq_left rfl]
    exact accepted
  have publish : release table fs fixture d [main,idle] start opening bs (log sk lf)
      (inspection true) = some [out] :=
    (NativePrivateRelease.permitted (xs := log sk lf) (a := inspection true)
      (covered lf true).2).trans yes
  have report := full fixture d [main,idle] start opening bs z [out] (log sk lf) (inspection true) seen
    (fun _ => rfl) NativeFunding.matches_initial NativeFunding.safe exec publish
  exact ⟨movement,seen,linked keys.2.1 lf e k v h z,yes,
    by rw [output,(changed lf).2.2]; rfl,publish,
    NativePrivateRelease.denied (xs := log sk lf) (a := inspection false) (covered lf false).2,report,
    report.payments.every [] transfer [] movement (by decide)⟩

end SoraSwap.NativePrivateExample
