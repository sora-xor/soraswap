/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CredentialGuard
import SoraSwap.SharedCheckExamples

/-!
Synthetic reserve transfer. Profiles 0 and 1 share a credential, profile 2
is idle, and unused profiles 3 and 4 disagree about the public key of one
secret. Exposure positions count observations, excluding invocations.
-/
namespace SoraSwap.CredentialExamples

open SharedCheckExamples (req opening pay)
open PermitFunding (people)
open SignedExample (sk pk)
open BrowserExample (delivery)
open SignerTimeline (Population Event)
open MultiSigner (Step events)
open PostedHistory (posted batch)
open CredentialGuard (Policy allUsers passed Secure)
open SharedObserver (Same Before)
open SharedSafety (Active Coherent Consistent)
open SharedCheck (accepted check)

def fixture (b : UInt8) : SigningBoundary.Seed := ⟨List.replicate 32 b,by simp⟩

def users : Population :=
  { people with
    secret := fun i => if i < 2 then sk else if i = 2 then fixture 86 else fixture 90
    verification := fun i => if i < 2 then pk else if i = 2 then fixture 87
      else if i = 3 then fixture 91 else fixture 92 }

def send : Event users := .send 0 (.browser delivery)
def payment : List (Step users 2) := [.observe send,.invoke (pay 0)]
def idle : List (Step users 2) := payment ++ [.observe (.exposeKey 2)]
def password : List (Step users 2) := payment ++ [.observe (.exposePassword 7)]
def combined : List (Step users 2) := idle ++ [.observe (.exposePassword 7)]
def sharing : List (Step users 2) := combined ++ [.observe (.exposeKey 1)]

theorem observations :
    events sharing = [send,.exposeKey 2,.exposePassword 7,.exposeKey 1] := by
  rfl

theorem used (i : Nat) : Active (events sharing) i ↔ i < 3 := by
  rw [observations]
  constructor
  · rintro (mem | ⟨e,mem⟩)
    · simp only [List.mem_cons,List.not_mem_nil,send,Event.exposeKey.injEq] at mem
      grind
    · simp [send] at mem
      grind
  · intro below
    have possibilities : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases possibilities with rfl | rfl | rfl
    · exact .inr ⟨.browser delivery,List.mem_cons_self⟩
    · exact .inl (by simp)
    · exact .inl (by simp)

theorem local_only :
    Coherent (events sharing) ∧ ¬ Consistent users ∧
    Same users 0 1 ∧ Same users 3 4 ∧ users.verification 3 ≠ users.verification 4 := by
  have different : users.verification 3 ≠ users.verification 4 := by decide +kernel
  refine ⟨?_,fun h => different (h 3 4 rfl),rfl,rfl,different⟩
  intro i here j there eq
  have finite : ∀ a b : Fin 3, users.secret a = users.secret b →
      users.verification a = users.verification b := by decide +kernel
  exact finite ⟨i,(used i).mp here⟩ ⟨j,(used j).mp there⟩ eq

theorem charged :
    posted opening payment = [batch (pay 0)] ∧ posted opening idle = [batch (pay 0)] ∧
    posted opening password = [batch (pay 0)] ∧ posted opening combined = [batch (pay 0)] ∧
    posted opening sharing = [batch (pay 0)] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem payment_check :
    accepted opening payment = true ∧ accepted opening idle = true ∧
    accepted opening password = true ∧ accepted opening combined = true ∧
    accepted opening sharing = false := by
  have clean : check users.verification users.sha
      [.release 0 req.val true,.invoke (pay 0)] [batch (pay 0)] = true := by
    simp [check,SharedCheck.guard,SharedCheck.safe,batch,pay]
  have other : check users.verification users.sha
      [.release 0 req.val true,.invoke (pay 0),.exposure 2] [batch (pay 0)] = true := by
    have diff : users.verification 2 ≠ users.verification 0 := by decide +kernel
    simp [check,SharedCheck.guard,SharedCheck.safe,batch,pay,diff]
  have aliasHit : check users.verification users.sha
      [.release 0 req.val true,.invoke (pay 0),.exposure 2,.exposure 1] [batch (pay 0)] = false := by
    have eq : users.verification 1 = users.verification 0 := rfl
    simp [check,SharedCheck.guard,SharedCheck.safe,batch,pay,eq]
  exact ⟨clean,other,clean,other,aliasHit⟩

theorem guarded :
    passed allUsers (events payment) = true ∧ Secure allUsers (events payment) ∧
    passed allUsers (events idle) = false ∧ passed allUsers (events password) = false ∧
    passed allUsers (events combined) = false ∧ passed allUsers (events sharing) = false := by
  exact ⟨rfl,CredentialGuard.all_iff.mp rfl,rfl,rfl,rfl,rfl⟩

def owners : Policy := ⟨fun k => decide (k = pk),fun _ => false⟩

theorem aliases :
    passed owners (events combined) = true ∧ Secure owners (events combined) ∧
    passed owners (events sharing) = false ∧ ¬ Before (events sharing) 3 (.key 0) ∧
    Before (events sharing) 4 (.key 0) ∧ ∀ m, Before (events sharing) 4 (.signature 0 m) := by
  have closed : CredentialGuard.Closed owners (events combined) := by
    intro k j same hit chosen
    have eq : j = 2 := by
      change Event.exposeKey j ∈ [send,.exposeKey 2,.exposePassword 7] at hit
      simpa [send] using hit
    subst j
    by_cases low : k < 2
    · have different : sk ≠ fixture 86 := by decide +kernel
      exact (different (by simpa [Same,users,low] using same)).elim
    · have d : fixture 87 ≠ pk ∧ fixture 91 ≠ pk ∧ fixture 92 ≠ pk := by decide +kernel
      simp only [owners,users,decide_eq_true_eq,ite_eq_right low] at chosen
      split at chosen
      · exact (d.1 chosen).elim
      · split at chosen
        · exact (d.2.1 chosen).elim
        · exact (d.2.2 chosen).elim
  have active : Secure owners (events combined) := (CredentialGuard.closed_iff closed).mp rfl
  have unseen : ¬ Before (events sharing) 3 (.key 0) := by
    change ¬ Before (events combined) 3 (.key 0)
    exact (active.1 3 0 rfl).1
  have seen : Before (events sharing) 4 (.key 0) :=
    SharedObserver.key.mpr ⟨1,rfl,by rw [observations]; simp⟩
  exact ⟨rfl,active,rfl,unseen,seen,SharedObserver.arbitrary.mpr (SharedObserver.key.mp seen)⟩

def nested : SignerIsolation.Item :=
  .pair (.data []) (.pair (.key 2) (.password 7))

theorem paired :
    CredentialGuard.Contains users allUsers nested ∧
    ¬ Before (events combined) 1 (.key 2) ∧ Before (events combined) 2 (.key 2) ∧
    ¬ Before (events combined) 2 nested ∧ Before (events combined) 3 nested := by
  have key : Before (events combined) 2 (.key 2) :=
    SharedObserver.key.mpr ⟨2,rfl,.tail _ (.head _)⟩
  refine ⟨.inr (.inl rfl),?_,key,?_,?_⟩
  · change ¬ Before (events payment) 1 (.key 2)
    exact (guarded.2.1.1 1 2 rfl).1
  · intro seen
    have known : Before (events combined) 2 (.password 7) := .right (.right seen)
    have hit : Event.exposePassword 7 ∈ [send,.exposeKey 2] :=
      SharedObserver.password.mp known
    simp [send] at hit
  · have secret : Before (events combined) 3 (.password 7) :=
      SharedObserver.password.mpr (.tail _ (.tail _ (.head _)))
    have more : Before (events combined) 3 (.key 2) := SharedObserver.monotone (by decide) _ key
    exact .pair (.base (.data [])) (.pair more secret)

end SoraSwap.CredentialExamples
