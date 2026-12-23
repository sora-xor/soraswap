/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeRecipient

/-! A one-pass offline check over the original guest step. The verifier
checks the memory assumptions and observed replies when needed. It never
repairs a host response or supplies a branch result. -/
namespace SoraSwap.BridgeReview
open CodeC10Guest (State setup initial run step execute release)
open CodeC10GuestCalls (Invocation)
open CodeC10ByteTrace (state)
open CodeC10MemoryPort (fetch single)
open BridgeOperands (Mapped Integer HeapAccount Home agrees account)
open BridgeRecipient (word opening At Retained)
open NoritoChecksum (Bytes)
open IdSyntax (Profile)

local instance (f port) : Decidable (Mapped f port) := by unfold Mapped; infer_instance
local instance (port w x) : Decidable (Integer port w x) := by unfold Integer; infer_instance
local instance (p port w xs) : Decidable (HeapAccount p port w xs) := by unfold HeapAccount; infer_instance

def number (j : Invocation) (home : Nat) (s : State) : Bool :=
  let port := single s.space
  let slot := CodeC10WordMemory.effective (CodeC10Guest.current s) 31 160
  decide (Mapped j.image.file port) &&
    (fetch s.space slot).any fun w => decide (Integer port w home)

def accounts (a : Profile) (j : Invocation) (vault : Bytes) (s : State) : Bool :=
  decide (s.regs 9 = word j ∧ account a (single s.space) (word j) = opening j ∧
    HeapAccount a (single s.space) (s.regs 5) vault)

def inspect (a : Profile) (j : Invocation) (home : Nat) (vault : Bytes) (s : State) :=
  let i := (state j.image.file s.trail).pc
  agrees a j.ctx s i &&
    (i != 1768 || number j home s) && (i != 1814 || accounts a j vault s)

def scan (a : Profile) (j : Invocation) (home : Nat) (vault : Bytes) : Nat → State → Option State
  | 0,s => some s
  | n+1,s => if inspect a j home vault s then
      (step j.ctx s).bind (scan a j home vault n)
    else none

def review (a : Profile) (j : Invocation) (home : Nat) (vault : Bytes) := do
  let frame ← setup j.ctx j.root j.regs
  let u ← scan a j home vault j.steps (initial j.ctx j.root j.regs j.mem frame)
  release j.ctx frame u

variable {a : Profile} {j : Invocation} {home n : Nat} {vault : Bytes}
  {s u : State} {out : CodeC10Region.Store}

theorem inspected :
    inspect a j home vault s = true ↔ At a j home vault s := by
  simp only [inspect,At,number,accounts,Home,Bool.and_eq_true,Bool.or_eq_true,
    Option.any_eq_true,decide_eq_true_eq,bne_iff_ne]
  grind

theorem scanned : scan a j home vault n s = some u ↔
    run j.ctx n s = some u ∧
    ∀ k < n, ∀ v, run j.ctx k s = some v → At a j home vault v := by
  induction n generalizing s with
  | zero => simp [scan,run]
  | succ n ih =>
    constructor
    · intro pass
      rw [scan] at pass
      split at pass
      · rename_i ok
        obtain ⟨v,go,tail⟩ := Option.bind_eq_some_iff.mp pass
        obtain ⟨ran,all⟩ := ih.mp tail
        refine ⟨Option.bind_eq_some_iff.mpr ⟨v,go,ran⟩,?_⟩
        intro k lt w pre
        cases k with
        | zero => cases Option.some.inj pre; exact inspected.mp ok
        | succ k =>
          rw [run,go,Option.bind_some] at pre
          exact all k (Nat.le_of_succ_le_succ lt) w pre
      contradiction
    · rintro ⟨ran,all⟩
      obtain ⟨v,go,rest⟩ := Option.bind_eq_some_iff.mp ran
      have ok := inspected.mpr (all 0 (Nat.zero_lt_succ _) s rfl)
      rw [scan,ite_eq_left ok,go,Option.bind_some]
      refine ih.mpr ⟨rest,fun k lt w pre => ?_⟩
      exact all (k+1) (Nat.succ_lt_succ lt) w (Option.bind_eq_some_iff.mpr ⟨v,go,pre⟩)

theorem accepted : review a j home vault = some out ↔
    j.done = some out ∧ Retained a j home vault := by
  simp only [review,Invocation.done,CodeC10Guest.result,bind,Option.bind_eq_some_iff,scanned]
  constructor
  · rintro ⟨f,start,u,⟨ran,all⟩,done⟩
    refine ⟨⟨f,start,u,ran,done⟩,?_⟩
    intro k lt s pre
    rw [execute,start,Option.bind_some] at pre
    exact all k lt s pre
  · rintro ⟨⟨f,start,u,ran,done⟩,all⟩
    exact ⟨f,start,u,⟨ran,fun k lt s pre =>
      all k lt s (Option.bind_eq_some_iff.mpr ⟨f,start,pre⟩)⟩,done⟩

end SoraSwap.BridgeReview
