/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.RequestDigests
import SoraSwap.PayloadVectors

/-! Uniqueness at fixed source bytes and independent rejection controls.
These inputs exercise the digest checker in isolation, before signature checks. -/
namespace SoraSwap.RequestControls
open RequestDigests (Input check correct Matches)
open DetachedSigning.Projection (mark)

theorem unique (x y : Input) (ok : check x = true)
    (localBytes : y.localPayload = x.localPayload) (body : y.body = x.body) :
    check y = true ↔ y = x := by
  cases x
  cases y
  simp only [correct,Matches,PayloadHash.exact,BodyHash.exact] at *
  obtain ⟨rfl,⟨_,rfl⟩,_,rfl⟩ := ok
  subst_vars
  constructor
  · rintro ⟨rfl,⟨_,rfl⟩,_,rfl⟩
    rfl
  · intro eq
    cases eq
    exact ⟨rfl,⟨by assumption,rfl⟩,by assumption,rfl⟩

def sample : Input :=
  ⟨[],[],PayloadVectors.empty,[97,98,99],BodyHash.abcHash⟩

theorem valid : check sample = true := by
  rw [correct,Matches,PayloadHash.exact,BodyHash.exact]
  exact ⟨rfl,⟨by decide,PayloadVectors.empty_ok⟩,by decide,BodyHash.abc⟩

def toggled := PayloadVectors.empty.take 31 ++ [0xa9]

theorem low_bit :
    mark toggled = mark sample.transactionHash ∧
    check {sample with transactionHash := toggled} = false := by
  refine ⟨by decide +kernel,?_⟩
  rw [Bool.eq_false_iff,ne_eq,unique sample {sample with transactionHash := toggled} valid rfl rfl]
  intro eq
  exact (show toggled ≠ sample.transactionHash by decide +kernel) (congrArg Input.transactionHash eq)

theorem substituted :
    check {sample with submitted := [0]} = false ∧
    check {sample with localPayload := [0]} = false ∧
    check {sample with bodyHash := BodyHash.emptyHash} = false := by
  simp only [Bool.eq_false_iff,ne_eq,correct,Matches,PayloadHash.exact,BodyHash.exact,sample]
  rw [BodyHash.abc,PayloadVectors.empty_ok]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem same_size :
    check {sample with body := [97,98,100]} = false := by
  rw [Bool.eq_false_iff,ne_eq,correct,Matches,BodyHash.exact]
  intro h
  exact (show BodyHash.digest [97,98,100] ≠ BodyHash.abcHash by decide +kernel) h.2.2.2

end SoraSwap.RequestControls
