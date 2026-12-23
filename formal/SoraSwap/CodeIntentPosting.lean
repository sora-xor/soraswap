/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentPlan
import SoraSwap.CodeIntentHistory

/-! Relate ordered packet admission and row writes to router execution.
A transfer is skipped only at zero. Failure at any depth returns none. -/
namespace SoraSwap.CodeIntentPosting
open CodeIntentSelect (Registry Consistent Frame input base stored exactAt cost)
open CodeIntentExecution (Proposal opening closing)
open CodeIntentPlan (plan create cancel fill payments)
open EscrowExecution (Context Call Result)
open EscrowExecution.Projection (perform fund move finish status venue resolve accept precise)
open Escrow (State Config Row write)
open EscrowJournal (leg)
open Ledger (Op Admit)
open CodeIntentHistory (Local)

variable {n : Nat} {m : Registry} {c : Config n} {ctx : Context n} {s : State n}
  {i : Nat} {op : Call n}

def post (auth : Admit n) (s : State n) (i : Nat) (p : Proposal n) :=
  (Ledger.run auth s.ledger p.ops).map fun l => Result.mk (write s i p.row l) p.row.result

def authorized (m : Registry) (c : Config n) (ctx : Context n) (s : State n)
    (i : Nat) (op : Call n) := (input m c ctx s i op).bind plan

theorem append (auth : Admit n) (l : Ledger.State n) (xs ys : List (Op n)) :
    Ledger.run auth l (xs ++ ys) =
      (Ledger.run auth l xs).bind fun t => Ledger.run auth t ys := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih => simp [Ledger.run,ih,Option.bind_assoc]

theorem one (auth : Admit n) (l : Ledger.State n) (a : Nat) (x y : Fin n) (q : Nat)
    (pass : q = 0 ∨ x ≠ y) :
    Ledger.run auth l (leg a x y q) = move auth l a x y q := by
  by_cases zero : q = 0
  · simp [move,leg,zero,Ledger.run]
  have diff := pass.resolve_left zero
  simp [leg,Ledger.run,zero,Nat.pos_of_ne_zero zero,move,diff]

private theorem active (r : Row n) : status r.result = 1 ↔ r.result.isNone = true := by
  cases h : r.result with
  | none => simp [status]
  | some z => obtain ⟨a,t,j⟩ := z; cases j <;> simp [status]

def Match (m : Registry) (c : Config n) (a : Nat) :=
  (m a).isSome ∧ CodeIntentSelect.tick m a = c.tick a

def Ready (m : Registry) (c : Config n) (s : State n) (i : Nat) : Call n → Prop
  | .openIntent a .. => Match m c a
  | .fill _ => ∀ r, s.book i = some r → Match m c r.terms.asset ∧ Match m c (stored r).output
  | _ => True

theorem created (c : Config n) (ctx : Context n) (s : State n) (i : Nat)
    (a b q minimum : Nat) (bps deadline nonce : Int) (reg : Match m c a) :
    let call := Call.openIntent a b q minimum bps deadline nonce
    (authorized m c ctx s i call).bind (post ctx.auth s i) =
      perform .router c ctx s i call := by
  intro call
  simp only [call,authorized,input,base,Option.bind_some,plan,create,perform,fund,move,
    reg.1,exactAt,reg.2,precise,opening]
  repeat' first | rfl | split | contradiction
  all_goals try grind
  all_goals simp [post,Ledger.run]

theorem cancelled (m : Registry) (c : Config n) (ctx : Context n) (i : Nat)
    (localBook : Local s) :
    (authorized m c ctx s i .cancel).bind (post ctx.auth s i) =
      perform .router c ctx s i .cancel := by
  cases row : s.book i with
  | none => simp [authorized,input,base,plan,cancel,perform,row]
  | some r =>
    obtain ⟨a,q,b,d,k⟩ := localBook i r row
    simp only [authorized,input,base,Option.bind_some,plan,cancel,perform,row,k,venue,
      true_and,active,resolve]
    split
    · rename_i h
      have valid := h.2.2.imp_right Ne.symm
      rw [Option.bind_some,post]
      simp only [closing,one _ _ _ _ _ _ valid,h.1,h.2.1,ite_true]
      rfl
    · simp only [Option.bind_none,move]
      repeat' first | rfl | split | contradiction
      all_goals grind

theorem triple (auth : Admit n) (l : Ledger.State n) (a b q y price : Nat)
    (x maker v fees : Fin n) (sv : x ≠ v) (vf : v ≠ fees) :
    Ledger.run auth l
      (leg b x maker (if x = maker then 0 else y) ++ leg a v x (q - price) ++ leg a v fees price) =
    (move auth l b x maker (if x ≠ maker then y else 0)).bind fun first =>
      (move auth first a v x (q - price)).bind fun second =>
        move auth second a v fees price := by
  have pass : (if x = maker then 0 else y) = 0 ∨ x ≠ maker := by split <;> simp_all
  simp only [append,one _ _ _ _ _ _ pass,one _ _ a v x _ (.inr (Ne.symm sv)),
    one _ _ a v fees _ (.inr vf),Option.bind_assoc,ne_eq,ite_not]

theorem filled (ctx : Context n) (i q : Nat) (reg : Ready m c s i (.fill q))
    (separate : c.custody ≠ c.fees) (localBook : Local s) :
    (authorized m c ctx s i (.fill q)).bind (post ctx.auth s i) =
      perform .router c ctx s i (.fill q) := by
  cases row : s.book i with
  | none => simp [authorized,input,base,plan,fill,perform,row]
  | some r =>
    obtain ⟨a,y,b,d,k⟩ := localBook i r row
    obtain ⟨first,second⟩ := reg r row
    simp only [stored,k] at second
    have guardFee : (cost m r = 0 ∨ c.fees ≠ c.custody) ↔ True :=
      iff_true_intro (.inr (Ne.symm separate))
    simp only [authorized,input,base,Option.bind_some,plan,fill,perform,row,stored,k,venue,
      true_and,active,resolve,second.1,first.1,exactAt,second.2,
      first.2,precise,guardFee,and_true,ge_iff_le]
    split
    · rename_i h
      rw [ite_eq_left h.1,ite_eq_left h.2,Option.bind_some,post]
      simp only [closing,payments,stored,k,cost,Pricing.down,first.2,
        triple _ _ _ _ _ _ _ _ _ _ _ h.2.2.2.1 separate,Option.map_bind,Function.comp_def]
      rfl
    · simp only [Option.bind_none]
      repeat' first | rfl | split | contradiction
      all_goals grind

theorem atCall (reg : Ready m c s i op) (separate : c.custody ≠ c.fees) (localBook : Local s) :
    (authorized m c ctx s i op).bind (post ctx.auth s i) =
      perform .router c ctx s i op := by
  cases op with
  | openIntent => exact created _ _ _ _ _ _ _ _ _ _ _ reg
  | cancel => exact cancelled _ _ _ _ localBook
  | fill q => exact filled _ _ q reg separate localBook
  | openEscrow => simp [authorized,input,perform]
  | _ =>
    cases row : s.book i with
    | none => simp [authorized,input,perform,row]
    | some r =>
      obtain ⟨a,q,b,d,k⟩ := localBook i r row
      cases z : ctx.eventCode <;> simp [authorized,input,perform,row,resolve,accept,k,z]
      all_goals split <;> rfl

theorem ready (reg : Consistent m c) (s : State n) (i : Nat) (op : Call n) :
    Ready m c s i op := by
  cases op with
  | openIntent => exact reg _
  | fill => exact fun _ _ => ⟨reg _,reg _⟩
  | _ => trivial

theorem posted (reg : Consistent m c) (separate : c.custody ≠ c.fees) (localBook : Local s) :
    (authorized m c ctx s i op).bind (post ctx.auth s i) =
      perform .router c ctx s i op :=
  atCall (ready reg _ _ _) separate localBook

end SoraSwap.CodeIntentPosting
