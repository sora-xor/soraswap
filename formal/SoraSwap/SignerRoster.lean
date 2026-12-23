/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CredentialBinding
import SoraSwap.PrivateCoverage

/-! Project the signing profile IDs in event order. Keep repeats and
add explicitly enrolled idle profiles. Exposure events provide no
authorization and remain subject to the separate history check. -/
namespace SoraSwap.SignerRoster
open SignerTimeline (Population Event)
open CredentialBinding (Derive Uses)

variable {p : Population} {es fs : List (Event p)} {i j : Nat}
    {idle js ks : List Nat} {derive : Derive}

def profile : Event p → Option Nat
  | .send i _ | .detached i _ => some i
  | .exposeKey _ | .exposePassword _ => none

def active (es : List (Event p)) := es.filterMap profile

def ids (es : List (Event p)) (idle : List Nat) := active es ++ idle

def shared (p : Population) (es : List (Event p)) (i : Nat) :=
  (active es).any fun j => decide (p.verification j = p.verification i)

def bound (derive : Derive) (p : Population) (js : List Nat) :=
  js.all fun i => decide (p.verification i = derive (p.secret i))

theorem active_iff : i ∈ active es ↔ Uses es i := by
  rw [active,List.mem_filterMap]
  constructor
  · rintro ⟨e,hit,same⟩
    cases e with
    | send j x =>
      cases Option.some.inj same
      exact .inl ⟨x,hit⟩
    | detached j x =>
      cases Option.some.inj same
      exact .inr ⟨x,hit⟩
    | exposeKey | exposePassword => contradiction
  · rintro (⟨x,h⟩ | ⟨x,h⟩)
    · exact ⟨_,h,rfl⟩
    · exact ⟨_,h,rfl⟩

theorem mem : i ∈ ids es idle ↔ Uses es i ∨ i ∈ idle := by
  rw [ids,List.mem_append,active_iff]

theorem append (es fs : List (Event p)) :
    active (es ++ fs) = active es ++ active fs := by
  rw [active,List.filterMap_append]
  rfl

theorem shared_iff : shared p es i = true ↔
    ∃ j, Uses es j ∧ p.verification j = p.verification i := by
  simp only [shared,List.any_eq_true,active_iff,decide_eq_true_eq]

theorem shared_append (es fs : List (Event p)) (i : Nat) :
    shared p (es ++ fs) i = (shared p es i || shared p fs i) := by
  simp only [shared,append,List.any_append]

theorem bound_iff : bound derive p js = true ↔
    ∀ i ∈ js, p.verification i = derive (p.secret i) := by
  simp only [bound,List.all_eq_true,decide_eq_true_eq]

theorem accepted (ok : CredentialBinding.accept derive es = true)
    (extra : bound derive p idle = true) : bound derive p (ids es idle) = true := by
  apply bound_iff.mpr
  intro i hit
  exact (mem.mp hit).elim ((CredentialBinding.accept_iff.mp ok).2 i) (bound_iff.mp extra i)

theorem same (members : ∀ i, i ∈ js ↔ i ∈ ks) :
    bound derive p js = bound derive p ks := by
  rw [Bool.eq_iff_iff,bound_iff,bound_iff]
  simp only [members]

theorem aliases (ok : bound derive p js = true) (first : i ∈ js) (second : j ∈ js)
    (sameSeed : p.secret i = p.secret j) : p.verification i = p.verification j := by
  rw [bound_iff.mp ok i first,bound_iff.mp ok j second,sameSeed]

theorem covered {c : ResponseTokens.Codecs} {k : ClientEcho.Credentials} {texts : List String}
    (pass : PrivateCoverage.Complete c k es idle texts) (hit : i ∈ ids es idle) :
    PrivateCoverage.includes c k (p.secret i) = true := by
  exact PrivateCoverage.includes_iff.mpr (pass.2.1 i (mem.mp hit))

end SoraSwap.SignerRoster
