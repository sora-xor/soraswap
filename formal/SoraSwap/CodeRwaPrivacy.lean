/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaReceipt
import SoraSwap.Privacy

/-!
The observer sees the symbolic trace, concrete publications, proposed
payments and return value, including error paths. For a new request only
occupancy of the supplied ID matters, never the existing owner's data.
Disclosure of final admission is treated separately.
-/
namespace SoraSwap.CodeRwaPrivacy
open CodeRwaReceipt (Receipt resolve values report observe effects)
open CodeRwaSelect (select Accurate Encoding)
open CodeRwaDecode (frame)
open CodeRwaBatch (expected)
open CodeRwaSpec (spec)
open CodePolicy (Loaded)
open Redemption (Config State Action)

variable {n m : Nat}

def reset (n m : Nat) : State n m :=
  ⟨⟨fun _ => .absent,fun _ => 0,fun _ _ => 0⟩,0,0,0,0,0,fun _ => none⟩

def mask (s : State n m) (a : Fin n) : Action m → State n m
  | .report .. => {reset n m with reserved := s.reserved}
  | .window _ => reset n m
  | .request i _ _ =>
    {reset n m with
      price := s.price
      status := s.status
      total := s.total
      reserved := s.reserved
      ticket := fun _ => (s.ticket i).map (fun _ => ⟨a,0,0,0,0,0⟩)}
  | .settle i =>
    {reset n m with total := s.total, reserved := s.reserved, ticket := fun _ => s.ticket i}
  | .cancel i => {reset n m with reserved := s.reserved, ticket := fun _ => s.ticket i}

def projected (z : Encoding) (c : Config n) (s : State n m) (a : Fin n) (slot : Nat)
    (op : Action m) : Option (Receipt n) := do
  let r := spec (select z c s a slot op)
  let items ← (values r).mapM (resolve (frame c s a op))
  return ⟨r,items,effects (expected c s a slot op)⟩

theorem reads (z : Encoding) (c : Config n) (s : State n m) (a : Fin n) (slot : Nat)
    (op : Action m) :
    select z c (mask s a op) a slot op = select z c s a slot op ∧
    frame c (mask s a op) a op = frame c s a op ∧
    effects (expected c (mask s a op) a slot op) = effects (expected c s a slot op) := by
  cases op with
  | report | window =>
    refine ⟨rfl,rfl,?_⟩
    simp only [mask,expected]
    split <;> first | rfl | (simp only [*,↓reduceIte] <;> rfl)
  | settle i | cancel i =>
    refine ⟨rfl,rfl,?_⟩
    cases hit : s.ticket i <;> simp only [mask,expected,hit,Option.bind_none,Option.bind_some]
    split <;> first | rfl | (simp only [*,↓reduceIte] <;> rfl)
  | request i q =>
    refine ⟨?_,rfl,?_⟩
    · simp [mask,select,CodeRwaSelect.request]
      rfl
    · simp [mask,expected]
      split <;> first | rfl | (simp only [*,↓reduceIte] <;> rfl)

variable {x : Loaded} {c : Config n} {z : Encoding} {s : State n m} {a : Fin n} {slot : Nat}
  {op : Action m}

theorem disclosure (ok : CodeRwaImage.Checked x) (layout : Accurate z c s) :
    report x.file z c s a slot op = projected z c (mask s a op) a slot op := by
  obtain ⟨chosen,pub,proposed⟩ := reads z c s a slot op
  rw [projected,chosen,pub,proposed]
  obtain ⟨_,read,result⟩ := CodeRwaReceipt.captured (a := a) (slot := slot) (op := op) ok layout
  simp [read,result]

theorem independent (ok : CodeRwaImage.Checked x) (a : Fin n) (slot : Nat)
    (op : Action m) (z : Encoding) (c : Config n) (states : Privacy.Secrets → State n m)
    (layout : ∀ i, Accurate z c (states i))
    (same : ∀ i j, mask (states i) a op = mask (states j) a op) :
    ∀ i j, report x.file z c (states i) a slot op = report x.file z c (states j) a slot op := by
  intro i j
  rw [disclosure ok (layout i),disclosure ok (layout j),same i j]

theorem admission {t : State n m} {grant other : Ledger.Admit n}
    (ok : CodeRwaImage.Checked x) (one : Accurate z c s) (two : Accurate z c t)
    (same : mask s a op = mask t a op) :
    observe x.file z c grant s a slot op = observe x.file z c other t a slot op ↔
      (CodeRwaCommit.execute x.file z c grant s a slot op).isSome =
        (CodeRwaCommit.execute x.file z c other t a slot op).isSome := by
  simp only [observe,disclosure ok one,disclosure ok two,same,Prod.mk.injEq,true_and]

end SoraSwap.CodeRwaPrivacy
