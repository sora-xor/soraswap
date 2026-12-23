/- SPDX-License-Identifier: Apache-2.0 -/
import NativePortfolioProof
import NativeSeriesExample

/-!
A generated funded reserve with a second protected asset for the same
account. The idle asset has zero capacity. Its own check passes, but
submitting only that policy omits the payer and the joint check refuses.
-/
namespace SoraSwap.NativePortfolioExample

open NativePortfolio (Plan key fits allow select one check)
open NativePortfolioProof (events run Report Checked)
open NativeSeries (Settings Block packets audit)
open NativeSeriesExample (settings fund)
open NativeIntent.Reserve (approval request resolver compiled)
open NativeOwnerPayment (users protect encoding)
open NativeDisclosure (verifier)
open NativeDisclosureExample (receipt)
open NativeScaleExamples (m)
open NativePolicyExample (opening)
open NativeFunding (transfer payer)
open NativeCompact (Record)
open NativeProgram (Store)
open SignedFunding (start unit root)
open PermitFunding (people payment)
open NativeFinite (Defaults)
open CoverExecution (Controls)
open AssetAccess (Entry)
open AssetPath (Rule)
open AssetIntent (Ticket)

variable {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}
  {e : Entry} {k : Controls 2} {v v' : Ticket → SwapIntent.Venue 2}
  {h h' : Ticket → N3xIntent.Snapshot 2} {pad : Defaults} {z : Store} {out : Record}

def main : Plan 2 := ⟨⟨people.verification 0,7,0,fun _ => unit⟩,unit⟩
def idle : Plan 2 := ⟨⟨people.verification 0,8,0,fun _ => 0⟩,0⟩
def unused : NativeShared.Limit 2 := ⟨people.verification 0,8,0,[request,request],fun _ => 0⟩

theorem within (e : Entry) :
    NativeShared.within (verifier people) request.network users resolver
      (NativeIntentFocus.select (receipt e).notices [approval]) unused = true := by
  have same : (verifier people).verification approval.ticket.key = unused.key := rfl
  have zero : SharedBudget.gross unused.asset unused.account [payment] = 0 := rfl
  rw [NativeIntentFocus.select,List.filter_cons,List.filter_nil]
  split
  · simp only [NativeShared.within,SharedBudget.check,List.all_cons,same,ite_true,compiled,zero]
    simp
  · rfl

theorem permitted (e : Entry) (k : Controls 2) (z : Store)
    (v v' : Ticket → SwapIntent.Venue 2) (h h' : Ticket → N3xIntent.Snapshot 2) (pad : Defaults) :
    let d := settings v' h' pad
    let ps := packets table d start opening [fund e k v h z]
    fits d ps main = true → fits d ps idle = true := by
  intro d ps accepted
  let x := (fund e k v h z).packet table d start opening
  have data : x.localData = some (NativeFinite.reduce (verifier people) users [approval] (receipt e)) := by
    have eq : (fund e k v h z).receipt d start opening = receipt e := rfl
    unfold x Block.packet
    rw [eq]
    dsimp only [NativeSeries.pack,fund]
    rw [NativeShared.reduce,ite_eq_left (NativeSharedExample.guard e).1]
  have screen : x.localData.any (NativeSharedWallet.screen encoding protect m unused) = true := by
    change fits d [x] main = true at accepted
    simp only [fits,List.all_cons,List.all_nil,Bool.and_true,allow,Bool.and_eq_true] at accepted
    exact accepted.2.1
  have reserve : NativeSeries.capacity (select d idle) ps = 0 := NativeSharedExample.single 0
  have extra : x.localData.any
      (fun y => NativeShared.projected pad request.network resolver y unused) = true := by
    rw [data,Option.any_some,NativeShared.limit_replay _ _ _ _ _ (fun _ => rfl)]
    exact within e
  rw [fits,reserve]
  have decomp : ps = [x] := rfl
  rw [decomp]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,allow]
  have net : x.network = request.network := by
    dsimp only [x,Block.packet,NativeSeries.pack,fund]
  have res : x.resolve = resolver := rfl
  have lim : (select d idle).policy x.requests = unused := rfl
  rw [net,res,lim]
  exact ⟨by decide,screen,extra⟩

def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out, ∀ k v h, ∃ z, ∀ v' h' pad,
    let d := settings v' h' pad
    let bs := [fund e k v h z]
    let ps := packets table d start opening bs
    let result := fun xs => run table fs d xs ps
    NativeSeries.Runs d start opening bs z ∧ events [out] = [transfer] ∧
    check table fs d [idle] ps = some [out] ∧
    result [idle] = none ∧ result [main,main] = none ∧
    result [main,idle] = some [out] ∧ result [idle,main] = some [out] ∧
    Report entries table fs d [main,idle] start opening bs z [out]

theorem verified (prior : NativeSeriesExample.Example entries table fs)
    (single : NativeLabelIssuer.Checked entries table fs)
    (full : Checked entries table fs) : Example entries table fs := by
  obtain ⟨initial,safe,e,mem,identity,out,_,each⟩ := prior
  refine ⟨e,mem,identity,out,?_⟩
  intro k v h
  obtain ⟨z,test⟩ := each k v h
  refine ⟨z,?_⟩
  intro v' h' pad
  let d := settings v' h' pad
  let bs := [fund e k v h z]
  let ps := packets table d start opening bs
  obtain ⟨observed,accepted,_⟩ := test v' h' pad
  have ok : audit table fs d unit ps = some [out] := accepted
  have yes : NativeLabelIssuer.run table fs d unit ps =
      some (NativeLabelIssuer.view d ps,[out]) := by
    rw [NativeLabelIssuer.run_eq,ok]; rfl
  have shape := (single d start opening bs z [out] unit _
    (fun _ _ _ _ _ => rfl) (fun _ => rfl) initial safe observed yes).2.2.2.assembled.shape
  have movement : events [out] = [transfer] := by
    rw [events,shape]
    rfl
  have first : one table fs d main ps =
      some (NativeLabelIssuer.view (select d main) ps,[out]) := yes
  have ready := NativePortfolio.one_iff.mp first
  have extra : fits d ps idle = true := permitted e k z v v' h h' pad ready.1
  have second := NativePortfolio.one_iff.mpr ⟨extra,ready.2⟩
  have alone : check table fs d [idle] ps = some [out] := by
    rw [check,second]
    rfl
  have repeatCheck : check table fs d [main,main] ps = some [out] := by
    simp only [check,List.all_cons,List.all_nil,ready.1,Bool.and_true,ite_true,first,Option.map_some]
  have joint : check table fs d [main,idle] ps = some [out] := by
    simp only [check,List.all_cons,List.all_nil,extra,Bool.and_true,ite_true,first,Option.map_some]
  have pass : run table fs d [main,idle] ps = some [out] := by
    rw [run,joint,Option.filter,movement]
    rfl
  dsimp only
  refine ⟨observed,movement,alone,?_,?_,pass,?_,full d [main,idle] start opening bs z [out]
    (fun _ _ _ _ _ => rfl) (fun _ => rfl) initial safe observed pass⟩
  · rw [run,alone,Option.filter,movement]
    rfl
  · rw [run,repeatCheck,Option.filter,movement]
    rfl
  · exact (NativePortfolioProof.ordered (List.Perm.swap _ _ [])).trans pass

end SoraSwap.NativePortfolioExample
