/- SPDX-License-Identifier: Apache-2.0 -/
import NativeCurlPayment
import NativeInlineExample
import SoraSwap.InlineCurlExample

/-!
One protected curl account, one synthetic reserve transfer. Even a
failed curl can return diagnostics. Its status makes no assertion about
ledger execution, which has independent evidence in this example.
-/
namespace SoraSwap.NativeCurlExample

open NativeCurlPayment (Request release Report Checked)
open NativeCredentialExample (fixture)
open NativeOwnerDelivery (delivery)
open NativeSeriesExample (fund settings)
open NativePortfolioExample (main idle)
open NativePortfolioProof (events)
open SignedFunding (start root)
open NativePolicyExample (opening)
open NativeFunding (transfer)
open NativePrivateHistory (output)
open NativeInlineExample (log matching linked)
open InlineCurlExample (capture echo failed)
open InlineExamples (account pair)
open SignedExample (sk)
open AssetAccess (Entry)
open AssetPath (Rule)

def input (x : CurlRelease.Capture) : Request :=
  ⟨InlineCurlExample.c,account pair,none,x,false,false,[],[]⟩

def bytes := [ClientEcho.utf8 "ok",[],[]]

def divided (i : Nat) : CurlRelease.Capture :=
  let raw := PrivateRecord.utf8 InlineExamples.mismatch
  { capture with stderr := (true,raw.take i), headers := (true,raw.drop i) }

theorem included : InlineAccount.check fixture (account pair) log = true := by
  have ok := matching
  rw [PrivateHistory.split_check,Bool.and_eq_true,PrivateHistory.stable_iff] at ok
  have same := ok.1
  exact (InlineAccount.check_iff same).mpr ⟨rfl,NativeInlineExample.provided
    (s := pair) (.inr (.inr rfl)) []⟩

def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out, ∀ k v h, ∃ z, ∀ v' h' pad,
    let d := settings v' h' pad
    let bs := [fund e k v h z]
    let run := release table fs fixture d [main,idle] start opening bs
    events [out] = [transfer] ∧
    run log (input capture) = some ([out],bytes) ∧
    Report entries table fs fixture d [main,idle] start opening bs z [out] log (input capture) bytes ∧
    run log (input echo) = none ∧ run log (input failed) = none ∧
    (∀ i, run log (input (divided i)) = none) ∧
    ∀ lf, run (NativePrivateExample.log sk lf) (input capture) = none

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
  have yes : output table fs fixture d [main,idle] start opening bs log = some [out] := by
    rw [output,matching,NativeCredentials.run,ite_eq_left rfl]
    exact accepted
  have pass : release table fs fixture d [main,idle] start opening bs log (input capture) =
      some ([out],bytes) :=
    NativeCurlPayment.success.mpr ⟨included,rfl,InlineCurlExample.success,yes⟩
  have report := full fixture d [main,idle] start opening bs z [out] log (input capture) bytes
    (linked e k v h z) trivial trivial (fun _ => rfl) NativeFunding.matches_initial
    NativeFunding.safe exec pass
  refine ⟨movement,pass,report,NativeCurlPayment.withheld (a := input echo) InlineCurlExample.echo_refused,
    NativeCurlPayment.withheld (a := input failed) InlineCurlExample.failed_read,?_,?_⟩
  · intro i
    let raw := PrivateRecord.utf8 InlineExamples.mismatch
    have form : SignerSpelling.Spelling sk (raw.take i ++ raw.drop i) := by
      rw [List.take_append_drop]
      have bad : sk ≠ InlineExamples.derive sk := by decide
      have norm := (InlineAdmission.wrong_half (s := InlineExamples.mismatch)
        (k := sk) (.inr rfl) bad).1
      exact .alias norm (SigningKeys.parse_encode .secret true sk)
    exact NativeCurlPayment.adjacent (i := 0) (left := [capture.stdout])
      (right := capture.bodies) (f := (divided i).stderr) (g := (divided i).headers)
      (a := input (divided i)) (.inl (.inl ⟨.browser delivery,List.mem_singleton_self _⟩))
      rfl form (List.suffix_refl _) (List.prefix_refl _)
  intro lf
  exact NativeCurlPayment.missing_file (i := 0) (delivery := delivery)
    (m := NativePrivateExample.source sk lf) (List.mem_singleton_self _) (by simp [NativePrivateExample.source])

end SoraSwap.NativeCurlExample
