/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SignerRoster
import SoraSwap.CredentialExamples

/-! The synthetic directory reuses one credential across profiles 0 and 1.
Profile 2 uses a different key. The lookup table only models this fixture. -/
namespace SoraSwap.RosterExamples

open SignerTimeline (Event)
open SignerRoster (active ids shared bound)
open CredentialExamples (users fixture send)
open CredentialBinding (Derive accept)

def lookup : Derive := fun s => if s = SignedExample.sk then SignedExample.pk else fixture 87

def detached (i : Nat) : Event users := .detached i BrowserExample.exchange

theorem ordered :
    ids [send,.exposeKey 3,detached 1,.exposePassword 7,send] [2,2] = [0,1,0,2,2] := by
  rfl

theorem exposures (derive : Derive) :
    active ([.exposeKey 0,.exposePassword 7] : List (Event users)) = [] ∧
    accept derive ([.exposeKey 0] : List (Event users)) = false ∧
    accept derive ([.exposePassword 7] : List (Event users)) = false := by
  exact ⟨rfl,rfl,rfl⟩

theorem idle_keys :
    ids [send] [1,2] = [0,1,2] ∧ shared users [send] 1 = true ∧
    shared users [send] 2 = false := by
  exact ⟨rfl,rfl,rfl⟩

theorem later_signature :
    shared users [send] 2 = false ∧ shared users ([send] ++ [detached 2]) 2 = true := by
  refine ⟨idle_keys.2.2,?_⟩
  rw [SignerRoster.shared_append,idle_keys.2.2,Bool.false_or]
  exact SignerRoster.shared_iff.mpr ⟨2,.inr ⟨_,List.mem_cons_self⟩,rfl⟩

theorem enrolled :
    accept lookup [send,detached 1,send] = true ∧
    bound lookup users (ids [send,detached 1,send] [2,2]) = true := by
  have ok : accept lookup [send,detached 1,send] = true := by
    rw [accept,Bool.and_eq_true,CredentialBinding.bindings]
    refine ⟨rfl,?_⟩
    intro i used
    have hit : i ∈ [0,1,0] := SignerRoster.active_iff.mpr used
    simp at hit
    rcases hit with rfl | rfl | rfl <;> rfl
  exact ⟨ok,SignerRoster.accepted ok rfl⟩

theorem misconfigured :
    bound lookup users (ids [send,detached 1,send] [2,3]) = false ∧
    accept lookup [send,detached 3] = false := by
  have bad : users.verification 3 ≠ lookup (users.secret 3) := by decide +kernel
  refine ⟨?_,CredentialBinding.failure.mpr (.inr (.inr ⟨3,.inr ⟨_,.tail _ (.head _)⟩,bad⟩))⟩
  rw [Bool.eq_false_iff]
  exact fun ok => bad (SignerRoster.bound_iff.mp ok 3 (SignerRoster.mem.mpr (.inr (by simp))))

theorem conflicting_aliases (derive : Derive) :
    bound derive users (ids [send] [3,4]) = false := by
  rw [Bool.eq_false_iff]
  intro ok
  exact CredentialExamples.local_only.2.2.2.2 (SignerRoster.aliases ok
    (SignerRoster.mem.mpr (.inr (by simp))) (SignerRoster.mem.mpr (.inr (by simp))) rfl)

end SoraSwap.RosterExamples
