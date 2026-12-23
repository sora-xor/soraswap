/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Audit

/-!
Only assets touched by the posted journal that were already defined at
the opening need global routing there. New definitions become global in
the execution. Untouched definitions can remain dataspace-restricted.
-/
namespace SoraSwap.NativeC10Scope
open CodeC10HostQueue (Effect Instruction project)
open NativeC10Routing (Policy update usable)
open NativeC10Handlers (ready)
open NativeScale (Layout)

variable {n : Nat} {m : Layout n} {s t : Ledger.State n}
  {o : Ledger.Op n} {auth : Ledger.Admit n} {p : Policy}
  {es : List (Effect n)} {os : List (Ledger.Op n)} {i : Instruction n}

def Opening (m : Layout n) (p : Policy) (s : Ledger.State n) (os : List (Ledger.Op n)) :=
  ∀ o ∈ os, s.policy o.asset ≠ .absent → p (m.id o.asset) = false

theorem next (entry : Opening m p s (o :: os))
    (operation : project i = some o) (h : Ledger.step auth s o = some t) :
    usable m p i ∧ Opening m (update m p i) t os := by
  have allowed : Ledger.allowed s o.asset o.action = true := by
    unfold Ledger.step at h
    split at h
    · rename_i grant
      exact (Bool.and_eq_true_iff.mp grant).2
    · contradiction
  have live : o.action ≠ .registerOnce → p (m.id o.asset) = false := by
    intro ordinary
    apply entry _ List.mem_cons_self
    cases op : o.action <;> simp [Ledger.allowed,op] at allowed ordinary
    all_goals intro eq; simp [eq] at allowed
  have restricted (x : Ledger.Asset) : update m p i (m.id x) = p (m.id x) ∨
      update m p i (m.id x) = false := by
    cases i <;> simp [update,Iroha.Isi.Asset.replace]
    by_cases bit : p (m.id x) = true <;> simp [bit]
    all_goals grind
  constructor
  · cases i with
    | register => trivial
    | move _ _ _ _ scope =>
      cases scope <;> cases operation
      exact live (by simp)
    | mint | burn => cases operation; exact live (by simp)
    | define | remove | other => contradiction
  · intro other mem defined
    by_cases same : other.asset = o.asset
    · rw [same]
      cases i with
      | register =>
        cases operation
        simp [update,Iroha.Isi.Asset.replace]
      | move _ _ _ _ scope =>
        cases scope <;> cases operation
        exact live (by simp)
      | mint | burn => cases operation; exact live (by simp)
      | define | remove | other => contradiction
    · rw [(Ledger.frame h _ same).1] at defined
      rcases restricted other.asset with prior | global
      · exact prior.trans (entry _ (List.mem_cons_of_mem _ mem) defined)
      · exact global

theorem automatic (entry : Opening m p s os)
    (log : (es.mapM fun e => project e.instruction) = some os)
    (run : Ledger.run auth s os = some t) : ready m p es := by
  induction es generalizing p s os with
  | nil => trivial
  | cons e es ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at log
    obtain ⟨_,op,_,tail,rfl⟩ := log
    obtain ⟨u,step,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨first,later⟩ := next entry op step
    exact ⟨first,ih later tail rest⟩

end SoraSwap.NativeC10Scope
