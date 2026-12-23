/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePoolFrame
import SoraSwap.CodePoolFeeFrame
import SoraSwap.FillFrame

/-!
Use the stack stores recorded by the fill interpreter to check the
boundary at PC 6881. The payment continuation drops register contents,
the cursor, fee return value and every temporary spill. It retains the
direction, amount, payout and saved slots.
-/
namespace SoraSwap.CodePoolIsolation
open CodeQuoteIR (Cells State Word top get)
open CodePoolABI (direction)
open CodePoolMachine (resume trace)
open FillPosting (cursorInit block cursorSave)
open FillFrame (written)

def base := top - direction.bytes

/-- The direction binding at +40 is part of the entry frame. Remove only
    this oldest binding, preserving every later write including repeats. -/
def stores (pc : Nat) (words : List Nat) : Option (List Nat) := do
  let cells ← written pc words
  guard (cells.getLast? = some (40,.field .direction))
  return cells.dropLast.map Prod.fst

def offsets : Option (List Nat) := do
  let first ← stores 6806 cursorInit
  let body ← stores 6824 block
  let last ← stores 6869 cursorSave
  let .addr dst := FillCredit.initial.regs 12 | none
  return first ++ body ++ [dst - 176] ++ last

theorem decoded : offsets = some [64,176,168,160,152,152,152,152,192,64] := by
  simp only [offsets,stores,FillFrame.stores.1,FillFrame.stores.2.1,
    FillFrame.stores.2.2,FillFrame.fee_tables.2.1]
  rfl

def Allowed (m : Cells) :=
  ∀ item ∈ m, ∃ k ∈ offsets.getD [], item.1 = base + k

def after (s : State) (m regs : Cells) : State :=
  ⟨(31,.frame base)::regs,m ++ s.stack,[]⟩

theorem invisible {m : Cells} (ok : Allowed m) (prior : Cells)
    (n : Nat) (small : n < 152) (other : n ≠ 64) :
    get (m ++ prior) (base + n) = get prior (base + n) := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    obtain ⟨k,hit,eq⟩ := ok a (by simp)
    have ne : base + n ≠ a.1 := by
      simp only [decoded,Option.getD_some,List.mem_cons,List.not_mem_nil,or_false] at hit
      omega
    have rest : Allowed m := fun b mem => ok b (by simp [mem])
    rw [← ih rest]
    simp [CodeQuoteIR.get,List.lookup,show (base + n == a.1) = false by simpa using ne]

theorem masked {s : State} {m : Cells} (sp : s.reg 31 = .frame base)
    (ok : Allowed m) (regs : Cells) :
    resume (after s m regs) = resume s := by
  unfold resume
  change s.reg 31 = .frame (top - direction.bytes) at sp
  have pointer : (after s m regs).reg 31 = .frame (top - direction.bytes) := rfl
  simp only [sp,pointer,decide_true,guard,ite_true,Option.bind_eq_bind,Option.pure_def,
    Option.bind_some]
  congr 2
  apply List.map_congr_left
  intro n mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  exact congrArg (Prod.mk _) (invisible ok s.stack n (by omega) (by omega))

theorem continuation (f : CodeImage.File) (fuel : Nat) {s : State} {m : Cells}
    (sp : s.reg 31 = .frame base) (ok : Allowed m) (regs : Cells) :
    (resume (after s m regs)).bind (trace f direction fuel 6881) =
      (resume s).bind (trace f direction fuel 6881) := by
  rw [masked sp ok]

theorem debit {s t : State} (a : CodePoolFrame.ready s = true) (b : CodePoolFrame.ready t = true) :
    CodePoolFrame.resume s = CodePoolFrame.resume t := by
  unfold CodePoolFrame.resume
  have left := List.all_eq_true.mp (Bool.and_eq_true_iff.mp a).2
  have right := List.all_eq_true.mp (Bool.and_eq_true_iff.mp b).2
  congr 2
  apply List.map_congr_left
  rintro ⟨n,w⟩ mem
  exact congrArg (Prod.mk _) ((of_decide_eq_true (left _ mem)).trans
    (of_decide_eq_true (right _ mem)).symm)

/-- Translate the caller portion of the fee frame back to symbolic
    words. Include only cells that changed during the helper. -/
def changed (a b : FillCredit.State) (encode : FillCredit.Cell → Word) : Cells :=
  ((List.range direction.bytes).filter fun n =>
    decide (a.memory (176+n) ≠ b.memory (176+n))).map fun n =>
      (base+n,encode (b.memory (176+n)))

theorem fee {a b : FillCredit.State} (same : CodePoolFeeFrame.Same a b)
    (encode : FillCredit.Cell → Word) : Allowed (changed a b encode) := by
  intro item hit
  obtain ⟨n,mem,rfl⟩ := List.mem_map.mp hit
  obtain ⟨small,different⟩ := List.mem_filter.mp mem
  have bound : n < 224 := List.mem_range.mp small
  have only : n = 192 := by
    apply Classical.byContradiction
    intro other
    exact (of_decide_eq_true different) (same n bound other).symm
  subst n
  exact ⟨192,by rw [decoded]; decide,rfl⟩

theorem called {a : FillCredit.State} {c : FillCredit.Conditions} {out : FillCredit.Outcome}
    {code : Nat → Option Nat} {fuel : Nat} (ok : FillCredit.run c code a fuel = some out)
    (encode : FillCredit.Cell → Word) {s : State} (sp : s.reg 31 = .frame base)
    (regs : Cells) (m : Cells) (storesOK : Allowed m) :
    ∃ b, CodePoolFeeFrame.replay c code a fuel = some (out,b) ∧
      resume (after s (changed a b encode ++ m) regs) = resume s := by
  obtain ⟨b,done,same⟩ := CodePoolFeeFrame.terminal code ok
  refine ⟨b,done,masked sp ?_ regs⟩
  intro x mem
  exact (List.mem_append.mp mem).elim (fee same encode x) (storesOK x)

end SoraSwap.CodePoolIsolation
