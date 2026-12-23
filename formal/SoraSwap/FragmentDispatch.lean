/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FragmentGuard

/-! Staged curl files keep their capture checks. Every delivered body
and each joined view additionally passes the fragment check before the
first write, including nonconsecutive writes to the same target. -/
namespace SoraSwap.FragmentDispatch
open Privacy (Bytes)
open CurlDelivery (Delivery targets deliver)
open CurlRelease (Capture)
open CurlRelease.Projection (files codecs outputs)
open CurlJoined (select)
open CurlDispatch (views Slice)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open FragmentGuard (check Protected)

def dispatch (paths : List String) (c : Codecs) (k : Credentials) (fd : Option Bytes)
    (x : Capture) (curlOK fanoutOK : Bool) :=
  (SeedDispatch.dispatch paths c k fd x curlOK fanoutOK).filter fun out =>
    out.all (check (codecs c) k) &&
    (views paths).all (fun keep => check (codecs c) k (select keep ((targets paths).zip out)))

variable {c : Codecs} {k : Credentials} {paths : List String} {fd : Option Bytes}
    {out : List Bytes} {x : Capture} {curlOK fanoutOK : Bool} {d : Delivery}
    {part view : Bytes}

theorem accepted :
    dispatch paths c k fd x curlOK fanoutOK = some out ↔
    SeedDispatch.dispatch paths c k fd x curlOK fanoutOK = some out ∧
    (∀ b ∈ out, check (codecs c) k b = true) ∧
    ∀ keep ∈ views paths, check (codecs c) k (select keep ((targets paths).zip out)) = true := by
  simp [dispatch,Option.filter_eq_some_iff]

theorem exactDispatch :
    dispatch paths c k fd x curlOK fanoutOK = some out ↔
    fd = some (CurlBinding.Projection.descriptor k.login) ∧
    SeedScreen.passed (codecs c) k (files x) = true ∧
    (∀ f ∈ files x, SeedScreen.passed (codecs c) k [f] = true) ∧
    (curlOK = true → fanoutOK = true) ∧ out = outputs x ∧
    (targets paths).length = out.length ∧
    (∀ b ∈ out, check (codecs c) k b = true) ∧
    ∀ keep ∈ views paths, check (codecs c) k (select keep ((targets paths).zip out)) = true := by
  rw [accepted,SeedApproval.exactDispatch]
  constructor
  · rintro ⟨⟨auth,all,each,fan,eq,count,_⟩,body,group⟩
    exact ⟨auth,all,each,fan,eq,count,body,group⟩
  · rintro ⟨auth,all,each,fan,eq,count,body,group⟩
    exact ⟨⟨auth,all,each,fan,eq,count,fun b m => FragmentGuard.original (body b m),
      fun g m => FragmentGuard.original (group g m)⟩,body,group⟩

theorem rejected (bad : dispatch d.paths c k fd x curlOK fanoutOK = none) :
    deliver d (dispatch d.paths c k fd x curlOK fanoutOK) = (false,[]) := by
  rw [bad]
  rfl

theorem emitted (ok : dispatch d.paths c k fd x curlOK fanoutOK = some out)
    (seen : Slice d.paths (deliver d (some out)).2 view) (inside : List.IsInfix part view) :
    Protected c k part := by
  obtain ⟨permit,one,group⟩ := accepted.mp ok
  have old := (SeedDispatch.accepted.mp permit).1
  cases seen with
  | single hit pre =>
    rw [← old] at hit
    obtain ⟨ys,yes,_,payload,there,honest⟩ := CurlDispatch.entry hit
    cases Option.some.inj (yes.symm.trans old)
    exact FragmentGuard.protectedPart (one _ there)
      (inside.trans (pre.trans honest.2.2.2).isInfix)
  | @group _ keep _ _ choose pre =>
    have cut := CurlJoined.prefix_of_trace
      (CurlDelivery.delivered (d := d) (CurlDispatch.accepted.mp old).2.1) keep
    exact FragmentGuard.protectedPart (group _ choose) (inside.trans (pre.trans cut).isInfix)

end SoraSwap.FragmentDispatch
