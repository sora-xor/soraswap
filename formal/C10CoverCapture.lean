/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverOperands
import C10CoverReads

/-! Recover the single writer position and the canonical public account
and asset names for the signed cover transaction. -/
namespace CoverPayment
open SoraSwap
open GuestCover (observation payment senderId)
open CodeC10PrincipalChecks (coin user)
open CodeC10Capture (At Capture)
open MultiSigner (journal)
open Ledger (State Admit)
open PostedHistory (Approved batch lookup lookup_iff)
set_option maxRecDepth 10000
set_option Elab.async false
set_option maxHeartbeats 2000000

def names : CodePublicFrame.Names 2 :=
  ⟨fun _ => Identifier.text 369 coin,fun i =>
    if i = 0 then Identifier.text 369 senderId else Identifier.text 369 (user 18)⟩

def literals : CodeC10Exposure.Literals := ⟨"0","","",""⟩

theorem fixed : CodeC10Exposure.Fixed literals observation := rfl

theorem canonical (op : Ledger.Op 2) (p : CodePublicFrame.Packet) :
    CodePublicFrame.Canonical resolution names op p := by
  intro slot v _ raw _ meaning
  cases v with
  | quantity => trivial
  | asset id =>
    change (if raw = Identifier.text 369 coin then some 7 else none) = some id at meaning
    split at meaning
    · exact Eq.symm (by assumption)
    · contradiction
  | account id =>
    change (if raw = Identifier.text 369 senderId then some 0 else
      if raw = Identifier.text 369 (user 18) then some 1 else none) = some id at meaning
    split at meaning
    · cases meaning; exact Eq.symm (by assumption)
    · split at meaning
      · cases meaning; exact Eq.symm (by assumption)
      · contradiction

theorem readback : ∃ source, CodeC10Recording.Reads observation.image.file observation.card
    observation.machine source ∧ Interpret source := by
  obtain ⟨src,h,who,dst,qty,asset⟩ := reads
  exact ⟨src,h,interpret who dst qty asset⟩

variable {s t : State 2} {allow : Admit 2}

private theorem identified {l r : List (MultiSigner.Step users 2)} {x : MultiSigner.Call 2}
    {a : AssetPermit.Approval 2} (seq : steps allow = l ++ .invoke x :: r)
    (ok : Approved config (batch x) a) : a = approval := by
  have same : x = invoke allow := by
    simp [steps,List.cons_eq_append_iff] at seq
    rcases seq with ⟨_,rfl,rfl,rfl,rfl⟩
    rfl
  rw [same] at ok
  exact Option.some.inj ((lookup_iff.mpr ok).symm.trans (lookup_iff.mpr (approved allow)))

private theorem atRow (row : MultiSigner.Row 2) (rest : List (MultiSigner.Row 2)) :
    At config inventory (fun _ => none) s (steps allow) [] row rest observation := by
  intro l x r left right u v final a req proof y b slot eq
  obtain rfl := identified proof.history proof.approved
  have size : left.length = 0 := by
    have h := proof.prior
    rw [List.length_nil] at h
    omega
  rw [size] at slot
  change (model.word ticket)[0]? = some y at slot
  rw [word,List.getElem?_cons_zero] at slot
  cases slot
  obtain rfl := Option.some.inj (eq.symm.trans bound)
  obtain ⟨src,rd,values⟩ := readback
  refine ⟨writer.1,writer.2,src,rd,defaults,?_⟩
  rw [size]
  exact values

theorem capture (ok : Ledger.run allow s [payment.op] = some t) :
    Capture config inventory (fun _ => none) s (steps allow) [observation] := by
  constructor
  · have len := congrArg List.length (ordered inventory observation ok)
    change ((journal s (steps allow)).map MultiSigner.Row.op).length = _ at len
    rw [List.length_map] at len
    exact len.symm
  · intro before row rest e _ hit
    cases before with
    | nil =>
      cases hit
      exact atRow row rest
    | cons x xs =>
      simp at hit

theorem sourceProof (ok : Ledger.run allow s [payment.op] = some t) :
    NativeC10ChildReceipt.Source bundle names literals
      ((trace s allow inventory).record [host observation]) :=
  ⟨rfl,rfl,sourceAudit ok,capture ok,fun p _ => canonical _ _,by
    intro e hit
    obtain rfl := List.mem_singleton.mp (show e ∈ [observation] from hit)
    exact fixed⟩

end CoverPayment
