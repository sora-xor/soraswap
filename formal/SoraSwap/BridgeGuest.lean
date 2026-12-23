/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeControl
import SoraSwap.CodeC10Guest

/-! Read the predicates from the guest's own register bank as each
step executes. No external list of PCs, banks or effect claims is used. -/
namespace SoraSwap.BridgeGuest
open BridgeControl (observed monitor NoPayment)
open CodeC10ControlStep (Bank fetchAt)
open CodeC10Guest (Context State run step setup initial execute)
open CodeC10Image (Root)
open CodeC10ByteTrace (beginAt)

def audit (c : Context) : Nat → State → Option State
  | 0,s => some s
  | n+1,s =>
    if observed c.image.file s.trail s.regs then
      (step c s).bind (audit c n)
    else none

def enter (c : Context) (r : Root) (b : Bank) (m : CodeC10Region.Memory) (n : Nat) :=
  (setup c r b).bind fun d => audit c n (initial c r b m d)

variable {c : Context} {r : Root} {b : Bank} {m : CodeC10Region.Memory}
    {s t : State} {bits n i : Nat}

theorem projected (ok : audit c n s = some t) :
    run c n s = some t ∧
    ∃ bs, bs.length = n ∧ monitor c.image.file s.trail bs = some t.trail := by
  induction n generalizing s with
  | zero =>
    cases Option.some.inj ok
    exact ⟨rfl,[],rfl,rfl⟩
  | succ n ih =>
    rw [audit] at ok
    split at ok
    · rename_i obs
      obtain ⟨u,go,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨original,bs,len,pass⟩ := ih rest
      refine ⟨Option.bind_eq_some_iff.mpr ⟨u,go,original⟩,s.regs::bs,by simp [len],?_⟩
      rw [monitor,ite_eq_left obs]
      exact Option.bind_eq_some_iff.mpr ⟨u.trail,CodeC10Guest.control go,pass⟩
    contradiction

theorem earlier (ok : audit c n s = some t) (le : i ≤ n) :
    ∃ u, audit c i s = some u := by
  induction i generalizing n s with
  | zero => exact ⟨s,rfl⟩
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [audit] at ok ⊢
      split at ok
      · rename_i obs
        obtain ⟨u,go,rest⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨v,pre⟩ := ih rest (Nat.le_of_succ_le_succ le)
        exact ⟨v,by rw [ite_eq_left obs,go]; exact pre⟩
      contradiction

def Quiet (c : Context) (s : State) :=
  ∀ id, fetchAt c.image.file s.trail.frame.pc = some (.syscall id) →
    id ≠ 0x2c ∧ id ≠ 0x22 ∧ id ≠ 0x23 ∧ id ≠ 0x20 ∧ id ≠ 0xa9

theorem clean (checked : BridgeControl.check c.image.file bits = true)
    (root : r ∈ c.image.directory) (entry : r.address / 4 = 1616)
    (pass : enter c r b m n = some s) :
    execute c r b m n = some s ∧ Quiet c s := by
  obtain ⟨d,start,go⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨original,bs,_,ok⟩ := projected go
  have monitored : monitor c.image.file (beginAt c.image.file r) bs = some s.trail := ok
  obtain ⟨_,state,prior,path,safe⟩ := BridgeControl.noPayment checked c.image.proof root entry monitored
  refine ⟨Option.bind_eq_some_iff.mpr ⟨d,start,original⟩,?_⟩
  intro id fetched
  exact safe _ List.mem_cons_self id (CodeC10ByteTrace.host c.image.proof root path fetched).2.1

theorem allSteps (checked : BridgeControl.check c.image.file bits = true)
    (root : r ∈ c.image.directory) (entry : r.address / 4 = 1616)
    (pass : enter c r b m n = some s) :
    execute c r b m n = some s ∧ ∀ i ≤ n, ∃ u, execute c r b m i = some u ∧ Quiet c u := by
  refine ⟨(clean checked root entry pass).1,?_⟩
  intro i le
  obtain ⟨d,start,go⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨u,pre⟩ := earlier go le
  exact ⟨u,clean checked root entry (b := b) (m := m) (n := i)
    (Option.bind_eq_some_iff.mpr ⟨d,start,pre⟩)⟩

end SoraSwap.BridgeGuest
