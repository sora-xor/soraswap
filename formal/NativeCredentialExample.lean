/- SPDX-License-Identifier: Apache-2.0 -/
import NativeCredentials
import NativePortfolioExample

/-!
A password exposure is invisible to the payment packet but visible to
the credential check. Compare two executions of the generated funding
example, with identical financial inputs and the same ledger.
-/
namespace SoraSwap.NativeCredentialExample

open NativeCredentials (run clean Checked Report Authorized)
open NativeSeries (Block Settings Runs packets steps)
open NativePortfolioExample (main idle)
open NativePortfolioProof (events)
open NativeSeriesExample (settings fund)
open NativePolicyExample (opening)
open NativeFunding (transfer)
open CredentialBinding (Derive)
open NativeOwnerDelivery (delivery)
open PermitFunding (people)
open SignedFunding (start root)
open SignedExample (sk pk)
open AssetAccess (Entry)
open AssetPath (Rule)
open SignerTimeline (Population)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {derive : Derive}
  {s : Ledger.State n} {w z : NativeProgram.Store} {d : Settings n}
  {b : Block p n}

def password (id : Nat) (b : Block p n) : Block p n :=
  { b with steps := .observe (.exposePassword id) :: b.steps }

theorem same_packet (id : Nat) (b : Block p n) :
    packets table d s w [password id b] = packets table d s w [b] :=
  rfl

theorem same_execution (id : Nat) (h : Runs d s w [b] z) :
    Runs d s w [password id b] z := by
  cases h with
  | cons first tail => exact .cons ⟨first.initial,first.budget,first.execution⟩ tail

theorem rejected (id : Nat) (b : Block p n) :
    clean derive [password id b] = false :=
  rfl

theorem insufficient (id : Nat) (ok : clean derive [b] = true) :
    ¬ ∃ f : List (NativeSeries.Packet n) → Bool,
      ∀ a : Block p n, f (packets table d s w [a]) = clean derive [a] := by
  rintro ⟨f,all⟩
  have eq := all (password id b)
  rw [same_packet,all,ok,rejected] at eq
  contradiction

theorem exact_key (e k v h z) :
    clean derive [fund e k v h z] = true ↔ pk = derive sk := by
  let msg := BrowserSubmission.Event.browser delivery
  have eq : clean derive [fund e k v h z] = CredentialBinding.sent derive msg :=
    by
      have projected : MultiSigner.events (fund e k v h z).steps =
          [SignerTimeline.Event.send (p := people) 0 msg] := rfl
      simp only [clean,List.all_cons,List.all_nil,Bool.and_true,projected,
        CredentialBinding.accept,CredentialBinding.binding,CredentialGuard.passed,
        CredentialGuard.clear,Bool.true_and]
      rfl
  rw [eq]
  exact CredentialBinding.sent_iff msg

/-- Deliberately synthetic key pair for a concrete nonempty example. -/
def fixture : Derive := fun _ => pk

theorem pair : pk = fixture sk ∧ pk ≠ id sk := by
  decide +kernel

def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out, ∀ k v h, ∃ z, ∀ v' h' pad,
    let d := settings v' h' pad
    let a := fund e k v h z
    let input := fun b => packets table d start opening [b]
    let check := fun f b => run table fs d [main,idle] (clean f [b]) (input b)
    events [out] = [transfer] ∧
    check fixture a = some [out] ∧ check id a = none ∧
    Report entries table fs fixture d [main,idle] start opening [a] z [out] ∧
    Authorized fixture d start [a] [] transfer [] ∧
    ∀ token, Runs d start opening [password token a] z ∧
      input (password token a) = input a ∧ check fixture (password token a) = none

theorem verified (prior : NativePortfolioExample.Example entries table fs)
    (full : Checked entries table fs) : Example entries table fs := by
  obtain ⟨e,mem,identity,out,each⟩ := prior
  refine ⟨e,mem,identity,out,?_⟩
  intro k v h
  obtain ⟨z,test⟩ := each k v h
  refine ⟨z,?_⟩
  intro v' h' pad
  let d := settings v' h' pad
  let a := fund e k v h z
  let ps := packets table d start opening [a]
  obtain ⟨exec,movement,_,_,_,accepted,_⟩ := test v' h' pad
  have good : clean fixture [a] = true := (exact_key ..).mpr pair.1
  have bad : clean id [a] = false :=
    Bool.eq_false_iff.mpr fun ok => pair.2 ((exact_key ..).mp ok)
  have yes : run table fs d [main,idle] (clean fixture [a]) ps = some [out] := by
    rw [good,run,ite_eq_left rfl]
    exact accepted
  have report := full fixture d [main,idle] start opening [a] z [out]
    (fun _ => rfl) NativeFunding.matches_initial NativeFunding.safe exec yes
  dsimp only
  refine ⟨movement,yes,?_,report,report.every [] transfer [] movement (by decide +kernel),?_⟩
  · rw [bad]; rfl
  · intro token
    refine ⟨same_execution token exec,same_packet ..,?_⟩
    rw [rejected]; rfl

end SoraSwap.NativeCredentialExample
