/- SPDX-License-Identifier: Apache-2.0 -/
import NativeSignerSource
import NativeRequestExample

/-!
Use the single synthetic reserve payment to pin the first credential
read to profile zero and its actual delivery. Both file endings and all
four inline spellings reach the same transfer. Replacing the private
observation or echoing the seed across two files precludes protection.
-/
namespace SoraSwap.NativeImageSigningExample
open SignedExample (sk pk)
open NativeOwnerDelivery (delivery)
open NativeOwnerPayment (accepted history)
open NativeSeriesExample (settings fund)
open NativePortfolioExample (main idle)
open NativePortfolioProof (events)
open SignedFunding (start root)
open NativePolicyExample (opening)
open NativeFunding (transfer)
open NativePrivateExample (log inspection keys chosen)
open NativeEdInlineExample (Four four)
open NativeSignerSource (Protected protected_read)
open PermitFunding (people)
open AssetAccess (Entry)
open AssetPath (Rule)

variable {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}
  {entry : Entry} {k : CoverExecution.Controls 2} {z : NativeProgram.Store}
  {v : AssetIntent.Ticket → SwapIntent.Venue 2} {h : AssetIntent.Ticket → N3xIntent.Snapshot 2}
  {out : NativeCompact.Record} {xs : List (PrivateHistory.Observation people)}
  {a : NativePrivateRelease.Inspection} {d : NativeSeries.Settings 2}
  {bs : List (NativeSeries.Block people 2)}

def Paid (d : NativeSeries.Settings 2) (bs : List (NativeSeries.Block people 2))
    (xs : List (PrivateHistory.Observation people)) (a : NativePrivateRelease.Inspection) :=
  Protected d [main,idle] start bs xs a [] transfer
    [.observe (.send 0 (.browser delivery))] [] 0 (accepted delivery) 0 delivery

theorem single {input : BrowserSubmission.Delivery BrowserExample.context}
    (cut : NativeSeries.steps bs = history entry input)
    (movement : events [out] = [transfer])
    (report : NativeRequest.Report entries table fs d [main,idle] start opening bs z [out] xs a) :
    Protected d [main,idle] start bs xs a [] transfer
      [.observe (.send 0 (.browser input))] [] 0 (accepted input) 0 input := by
  obtain ⟨l,call,r,first,op,last,t,i,req,j,msg,sig,prior,b,later,approval,_,_,loc,_,_,_,_,_,
    tag,early,_,_,_,_,_,_,_,_,_,_,_,_,_,via,_⟩ := report.every [] transfer [] movement rfl
  rw [cut] at loc
  simp [history,List.cons_eq_append_iff] at loc
  rcases loc with ⟨_,rfl,rfl,rfl,rfl⟩
  cases tag
  obtain ⟨left,right,cut,_⟩ := early.2
  have sent : SignerTimeline.Event.send (p := people) j (.browser msg) =
      .send 0 (.browser input) := by
    apply List.mem_singleton.mp
    rw [← show left ++ .send j (.browser msg) :: right =
      [SignerTimeline.Event.send (p := people) 0 (.browser input)] from cut.symm]
    exact List.mem_append_right _ List.mem_cons_self
  cases sent
  exact protected_read report via

theorem paid (movement : events [out] = [transfer])
    (report : NativeRequest.Report entries table fs d [main,idle] start opening
      [fund entry k v h z] z [out] xs a) :
    Paid d [fund entry k v h z] xs a := by
  exact single (entry := entry) (input := delivery) rfl movement report

theorem changed (lf : Bool) : ¬ Paid d bs (log pk lf) a := by
  intro ok
  obtain ⟨_,_,_,_,_,_,_,read,_⟩ := ok.source
  have same := List.mem_singleton.mp (List.mem_of_getElem? read.position)
  cases same
  exact keys.2.2 (CredentialReads.unique (PrivateSelection.source_iff.mpr (chosen keys.2.1 lf))
    (PrivateSelection.source_iff.mpr read.selected))

theorem echo (cut : Nat) : ¬ Paid d bs xs (NativeEdFileExample.echo cut) := by
  intro ok
  exact ok.charged.1.1.1 ⟨[],[],by
    simp [NativePrivateRelease.stream,NativeEdFileExample.echo,people]⟩

def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out, ∀ k v h, ∃ z, ∀ v' h' pad,
    let d := settings v' h' pad
    let bs := [fund e k v h z]
    let publish := NativeRequest.release table fs d [main,idle] start opening bs
    events [out] = [transfer] ∧
    (∀ lf, Paid d bs (log sk lf) (inspection true) ∧
      publish (log sk lf) (inspection true) = some [out] ∧
      ¬ Paid d bs (log pk lf) (inspection true) ∧
      ∀ cut, ¬ Paid d bs (log sk lf) (NativeEdFileExample.echo cut) ∧
        publish (log sk lf) (NativeEdFileExample.echo cut) = none) ∧
    Four fun text =>
      let input := NativeInlineExample.inspection text (ClientEcho.utf8 "ok")
      Paid d bs NativeInlineExample.log input ∧ publish NativeInlineExample.log input = some [out]

theorem verified (prior : NativeRequestExample.Example entries table fs) :
    Example entries table fs := by
  obtain ⟨e,mem,name,out,each⟩ := prior
  refine ⟨e,mem,name,out,?_⟩
  intro k v h
  obtain ⟨z,good⟩ := each k v h
  refine ⟨z,?_⟩
  intro v' h' pad
  obtain ⟨movement,_,files,inline⟩ := good v' h' pad
  refine ⟨movement,?_,four.mpr ?_⟩
  · intro lf
    obtain ⟨report,issued,_,blocked⟩ := files lf
    exact ⟨paid movement report,issued,changed lf,fun cut => ⟨echo cut,blocked cut⟩⟩
  · intro text form
    obtain ⟨report,issued,_⟩ := (four.mp inline) text form
    exact ⟨paid movement report,issued⟩

end SoraSwap.NativeImageSigningExample
