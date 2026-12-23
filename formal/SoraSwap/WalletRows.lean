/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FundingPlan

/-!
A wallet row debits `need` before crediting `left`. A query asks for
the balance and cumulative outgoing amount after a prefix. Withholding
the statement suppresses even the opening reading.
-/
namespace SoraSwap.WalletRows
open FundingPlan (Flow total close paid received)

variable {xs ys : Option (List Flow)} {zs : List Flow} {q i b g c h : Nat}

/-- A single opening balance can support every query in the statement. -/
def Covers (xs : Option (List Flow)) (q : Nat) : Prop :=
  ∀ zs, xs = some zs → (total id zs).need ≤ q

def answer (xs : Option (List Flow)) (q i : Nat) : Option (Nat × Nat) :=
  xs.bind fun zs =>
    let rows := zs.take i
    if i ≤ zs.length ∧ (total id rows).need ≤ q then
      some (close (total id rows) q, paid id rows)
    else none

theorem answer_iff : answer xs q i = some (b,g) ↔
    ∃ zs, xs = some zs ∧ i ≤ zs.length ∧ (total id (zs.take i)).need ≤ q ∧
      close (total id (zs.take i)) q = b ∧ paid id (zs.take i) = g := by
  simp only [answer,Option.bind_eq_some_iff]
  apply exists_congr
  intro rows
  split <;> simp_all <;> omega

theorem domain : (answer xs q i).isSome = true ↔
    ∃ zs, xs = some zs ∧ i ≤ zs.length ∧ (total id (zs.take i)).need ≤ q := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨b,g⟩,ok⟩
    obtain ⟨rows,seen,bound,paid,_⟩ := answer_iff.mp ok
    exact ⟨rows,seen,bound,paid⟩
  · rintro ⟨rows,seen,bound,paid⟩
    exact ⟨(_,_),answer_iff.mpr ⟨rows,seen,bound,paid,rfl,rfl⟩⟩

theorem opening (xs : Option (List Flow)) (q : Nat) :
    answer xs q 0 = xs.map (fun _ => (q,0)) := by
  cases xs <;> simp [answer,total,FundingPlan.empty,close,paid]

theorem need_le_paid (zs : List Flow) : (total id zs).need ≤ paid id zs := by
  induction zs with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    simp only [total,FundingPlan.join,paid,List.map_cons,List.sum_cons] at *
    omega

theorem of_paid (bound : paid id zs ≤ q) : Covers (some zs) q := by
  rintro _ ⟨⟩
  exact Nat.le_trans (need_le_paid zs) bound

theorem supported (cover : Covers xs q) : (answer xs q i).isSome = true ↔
    ∃ zs, xs = some zs ∧ i ≤ zs.length := by
  rw [domain]
  constructor
  · rintro ⟨rows,seen,bound,_⟩
    exact ⟨rows,seen,bound⟩
  · rintro ⟨rows,seen,bound⟩
    have ok := cover rows seen
    rw [← List.take_append_drop i rows,FundingPlan.split] at ok
    exact ⟨rows,seen,bound,ok.1⟩

/-- The spend increment gives the debit. Adding it back to the closing
    balance allows the credit to be recovered even for a self-payment. -/
def restore (before after : Nat × Nat) : Flow :=
  let debit := after.2 - before.2
  ⟨debit,after.1 + debit - before.1⟩

theorem row (before : answer xs q i = some (b,g))
    (after : answer xs q (i+1) = some (c,h)) :
    (xs.bind fun zs => zs[i]?) = some (restore (b,g) (c,h)) := by
  obtain ⟨rows,rfl,_,left,rfl,rfl⟩ := answer_iff.mp before
  obtain ⟨_,⟨⟩,bound,right,rfl,rfl⟩ := answer_iff.mp after
  have hit := List.getElem?_eq_getElem (Nat.lt_of_succ_le bound)
  have one := FundingPlan.equation left
  have two := FundingPlan.equation right
  rw [Option.bind_some,hit,Option.some.injEq]
  have gross : paid id (rows.take (i+1)) = paid id (rows.take i) + rows[i].need := by
    rw [List.take_add_one,hit,paid,List.map_append,List.sum_append]; rfl
  have incoming : received id (rows.take (i+1)) = received id (rows.take i) + rows[i].left := by
    rw [List.take_add_one,hit,received,List.map_append,List.sum_append]; rfl
  rw [gross,incoming] at two
  rw [gross]
  change Flow.mk rows[i].need rows[i].left = _
  simp only [restore,Flow.mk.injEq]
  omega

/-- Extract a row using just the answers at its two boundaries. -/
def recover (a : Nat → Option (Nat × Nat)) (i : Nat) : Option Flow :=
  (a i).bind fun before => (a (i+1)).map (restore before)

theorem recover_eq (cover : Covers xs q) (i : Nat) :
    recover (answer xs q) i = xs.bind (fun zs => zs[i]?) := by
  cases xs with
  | none => rfl
  | some rows =>
    by_cases bound : i < rows.length
    · obtain ⟨⟨b,g⟩,before⟩ := Option.isSome_iff_exists.mp
        ((supported cover).mpr ⟨rows,rfl,Nat.le_of_lt bound⟩)
      obtain ⟨⟨c,h⟩,after⟩ := Option.isSome_iff_exists.mp
        ((supported cover).mpr ⟨rows,rfl,bound⟩)
      rw [row before after,recover,before,after]
      rfl
    · have after : answer (some rows) q (i+1) = none := by
        cases hit : answer (some rows) q (i+1) with
        | none => rfl
        | some pair =>
          obtain ⟨_,⟨⟩,bad⟩ := (supported cover).mp (by rw [hit]; rfl)
          exact False.elim (bound bad)
      rw [recover,after,Option.bind_some,List.getElem?_eq_none (Nat.le_of_not_lt bound)]
      cases answer (some rows) q i <;> rfl

/-- One sufficiently funded opening suffices to distinguish statements.
    The zero boundary distinguishes an idle wallet from withholding. -/
theorem exact (left : Covers xs q) (right : Covers ys q) :
    (∀ i, answer xs q i = answer ys q i) ↔ xs = ys := by
  constructor
  · intro same
    have start := same 0
    rw [opening,opening] at start
    have each (i : Nat) := (recover_eq left i).symm.trans
      ((congrArg (fun a => recover a i) (funext same)).trans (recover_eq right i))
    cases xs <;> cases ys
    · rfl
    · contradiction
    · contradiction
    · exact congrArg some (List.ext_getElem? each)
  · rintro rfl _
    rfl

/-- Any output supporting the same answers at this opening must
    distinguish inputs with different covered statements. -/
theorem minimal {α β : Type} {x y : α} {rows : α → Option (List Flow)}
    {release : α → β} {query : β → Nat → Option (Nat × Nat)}
    (correct : ∀ z i, query (release z) i = answer (rows z) q i)
    (left : Covers (rows x) q) (right : Covers (rows y) q)
    (same : release x = release y) : rows x = rows y := by
  apply (exact left right).mp
  intro i
  rw [← correct,← correct,same]

/-- A numeric upper bound on the opening needed for all available rows. -/
def gross (xs : Option (List Flow)) : Nat := (xs.map (paid id)).getD 0

theorem of_gross (bound : gross xs ≤ q) : Covers xs q := by
  intro rows eq
  subst xs
  exact of_paid bound rows rfl

theorem universal : (∀ q i, answer xs q i = answer ys q i) ↔ xs = ys := by
  constructor
  · intro same
    have left : Covers xs (max (gross xs) (gross ys)) := of_gross (Nat.le_max_left ..)
    have right : Covers ys (max (gross xs) (gross ys)) := of_gross (Nat.le_max_right ..)
    exact (exact left right).mp (same _)
  · rintro rfl _ _
    rfl

theorem minimal_all {α β : Type} {x y : α} {rows : α → Option (List Flow)}
    {release : α → β} {query : β → Nat → Nat → Option (Nat × Nat)}
    (correct : ∀ z q i, query (release z) q i = answer (rows z) q i)
    (same : release x = release y) : rows x = rows y := by
  apply universal.mp
  intro q i
  rw [← correct,← correct,same]

end SoraSwap.WalletRows
