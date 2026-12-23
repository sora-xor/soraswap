/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10OwnerTree
import SoraSwap.CodeC10PriceDebit

/-! Bind the cursor in each typed principal reader to the heap limits
of that visit's own invocation. The installed allocation and the heap
capacity are byte lengths, while the reader records an absolute end. -/
namespace SoraSwap.CodeC10OwnerCursors
open CodeC10OwnerTree (Policy)
open CodeC10PriceDebit (Reading)
open CodeC10PrincipalTree (Visit Live collect Pair)
open CodeC10ChildTree (Env Output Choice Complete)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestQueue (Aligned)
open CodeC10GuestIsolation (Same Children)

def Within (policy : Policy) (v : Visit) (m : Reading) :=
  let cfg := policy v.guest.source.name
  0x100000 + cfg.allocated ≤ m.policy.heap ∧ m.policy.heap ≤ 0x100000 + cfg.heap

instance (p : Policy) (v : Visit) (m : Reading) : Decidable (Within p v m) := by
  unfold Within
  infer_instance

def compare (policy : Policy) : List Reading → List Visit → Bool
  | [],[] => true
  | m::ms,v::vs => decide (Within policy v m) && compare policy ms vs
  | _,_ => false

def check (policy : Policy) (fuel : Nat) (j : Invocation) (out : Output) (ms : List Reading) :=
  (collect fuel j out.children).map (compare policy ms) == some true

def Matched (policy : Policy) (fuel : Nat) (j : Invocation) (out : Output) (ms : List Reading) :=
  ∃ vs, collect fuel j out.children = some vs ∧
    vs.map Visit.window = CodeC10GuestJournal.windows out.principals ∧
    (∀ v ∈ vs, Live v) ∧ Aligned (Within policy) vs ms

variable {policy : Policy} {fuel : Nat} {j k : Invocation} {env : Env}
  {out other : Output} {choices : List Choice} {ms : List Reading} {vs ws : List Visit}

theorem compared : compare policy ms vs ↔ Aligned (Within policy) vs ms := by
  induction vs generalizing ms with
  | nil =>
    cases ms <;> constructor <;> intro h
    · exact .nil
    · rfl
    · contradiction
    · cases h
  | cons v vs ih =>
    cases ms with
    | nil => constructor <;> intro h <;> cases h
    | cons m ms =>
      simp only [compare,Bool.and_eq_true,decide_eq_true_eq,ih]
      constructor
      · exact fun h => .cons h.1 h.2
      · intro h
        cases h with
        | cons head tail => exact ⟨head,tail⟩

theorem matched (complete : Complete env j choices out) (pass : check policy fuel j out ms) :
    Matched policy fuel j out ms := by
  simp only [check,beq_iff_eq,Option.map_eq_some_iff] at pass
  obtain ⟨us,go,ok⟩ := pass
  obtain ⟨order,live⟩ := CodeC10PrincipalTree.ordered (CodeC10ChildTree.closed complete) go
  exact ⟨us,go,order,live,compared.mp ok⟩

theorem parallel (same : Aligned Pair vs ws) (ms : List Reading) :
    compare policy ms vs = compare policy ms ws := by
  induction same generalizing ms with
  | nil => rfl
  | @cons a as' b bs h _ ih =>
    cases ms with
    | nil => rfl
    | cons m ms =>
      have name : a.guest.source.name = b.guest.source.name := by
        have key : ∀ {u v}, Same u v → u.source.name = v.source.name := by
          intro u v eq
          cases eq
          rfl
        exact key h.1
      simp only [compare,Within,name,ih]

theorem isolated (same : Same j k) (children : Children out.children other.children) :
    check policy fuel j out ms = check policy fuel k other ms := by
  have agree := CodeC10GuestPrivacy.project (obs := compare policy ms)
    (CodeC10PrincipalTree.paired (fuel := fuel) same children)
    (CodeC10PrincipalTree.paired same.symm children.symm) (fun _ _ h => parallel h ms)
  rw [check,check,agree]

end SoraSwap.CodeC10OwnerCursors
