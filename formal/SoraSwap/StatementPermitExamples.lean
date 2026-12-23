/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StatementPermit
import SoraSwap.StatementAuthorityExamples

/-! Replay a synthetic signed challenge against a server-issued book.
    Denied attempts leave the nonce available until the first grant. -/
namespace SoraSwap.StatementPermitExamples
open StatementAuthority (Attempt accepts)
open StatementAuthorityExamples (word claim attempt accepted wrongChannel expired)
open StatementPermit (authorize matching run advance)

def otherChannel := {attempt with context := {attempt.context with channel := word 6}}
def early := {attempt with context := {attempt.context with now := 99}}
def late := {attempt with context := {attempt.context with now := 200}}
def unknown := {attempt with request := {attempt.request with nonce := word 7}}
def scopedClaim := {claim with scope := some 0}

private theorem denied {r : Attempt} (bad : accepts claim r = false) :
    authorize id [claim] [] r = none := by
  cases result : authorize id [claim] [] r with
  | none => rfl
  | some a =>
    have grant := StatementPermit.authorize_iff.mp result
    obtain rfl := List.mem_singleton.mp grant.member
    exfalso
    exact Bool.false_ne_true (bad.symm.trans (StatementAuthority.accepts_iff.mpr grant.authorized))

theorem issued : authorize id [claim] [] attempt = some claim :=
  StatementPermit.authorize_iff.mpr
    ⟨by simp,rfl,StatementAuthority.accepts_iff.mp accepted⟩

theorem revoked :
    run id [claim] [word 4] [attempt] = ⟨[word 4],[none]⟩ := by
  have blocked : authorize id [claim] [word 4] attempt = none :=
    StatementPermit.blocked List.mem_cons_self
  simp only [run,blocked]
  rfl

theorem sequence :
    run id [claim] [] [otherChannel,early,attempt,attempt] =
      ⟨[word 4],[none,none,some claim,none]⟩ := by
  have channel : authorize id [claim] [] otherChannel = none := denied wrongChannel
  have time : authorize id [claim] [] early = none := denied (by decide +kernel)
  have block : authorize id [claim] [attempt.request.nonce] attempt = none :=
    StatementPermit.blocked List.mem_cons_self
  simp only [run,channel,time,issued,block,advance,Option.isSome_none,Option.isSome_some,
    Bool.false_eq_true,ite_false,ite_true]
  rfl

theorem ambiguous :
    accepts claim attempt = true ∧ claim.scope ≠ scopedClaim.scope ∧
    matching id [claim,scopedClaim] attempt.request.nonce = [claim,scopedClaim] ∧
    run id [claim,scopedClaim] [] [attempt] = ⟨[],[none]⟩ :=
  ⟨accepted,by decide,rfl,rfl⟩

theorem expiredAndUnknown :
    run id [claim] [] [late,unknown] = ⟨[],[none,none]⟩ := by
  have cutoff : authorize id [claim] [] late = none := denied expired
  have absent : authorize id [claim] [] unknown = none := rfl
  simp only [run,cutoff,absent,advance,Option.isSome_none,Bool.false_eq_true,ite_false]

end SoraSwap.StatementPermitExamples
