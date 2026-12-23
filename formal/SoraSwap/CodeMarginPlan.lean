/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginExecution

/-! The command prepared by the image agrees with the economic
projection, including zero-valued liquidations and controller aliases. -/
namespace SoraSwap.CodeMarginPlan
open CodeMarginExecution (Change Proposal actual rated dry resolve write transfer calculated)
open CodeMarginSelect (Frame select mode shifted charge)
open CodeMarginDecode (expected funding plain)
open CodeMarginSpec (taken owed key value m linked)
open CodeMarginHistory (payment)
open MarginExecution (Call Update Config Account)
open MarginExecution.Projection (prepare unchanged refresh empty)
open Markets.Margin (S seize)

variable {n : Nat}

def result (call : Call) (amount : Nat) := match call with
  | .liquidate => some amount
  | _ => none

def effect (c : Config n) (call : Call) (u : Update n) : Proposal n :=
  ⟨.account u.next,payment c u,result call u.amount⟩

def enabled (f : Frame n) : Call → Bool
  | .deposit _ => f.listed && (f.row.isNone || f.matchesMarket)
  | .lock _ | .release _ => f.listed && f.matchesMarket
  | .approve _ => f.matchesMarket
  | .liquidate => f.found
  | .withdraw _ => true

def plan (f : Frame n) (call : Call) :=
  if enabled f call then
    (prepare f.market f.rate f.actor f.row call).map (effect f.market call)
  else none

def install (f : Frame n) : Option (Proposal n) :=
  if !f.listed ∧ 0 < f.risk ∧ f.risk ≤ (10000*S : Nat) ∧
      0 < f.threshold ∧ f.threshold ≤ (10000*S : Nat) then
    some ⟨.register ⟨f.actor,f.market.vault,f.market.asset,f.risk.toNat,
      f.threshold.toNat,f.market.tick⟩,[],none⟩
  else none

def setting (f : Frame n) : Option (Proposal n) :=
  if f.listed ∧ f.market.controller = f.actor ∧ 0 ≤ f.penalty ∧ f.penalty.toNat ≤ 2000*S then
    some ⟨.configure f.penalty.toNat,[],none⟩
  else none

variable (f : Frame n)

theorem registration (act : f.method = .register) : dry f = install f := by
  simp only [dry,select,act,CodeMarginSelect.register,install]
  repeat' split
  all_goals first | rfl | omega | grind only

theorem configure (act : f.method = .configure) : dry f = setting f := by
  simp only [dry,select,act,CodeMarginSelect.configure,setting]
  repeat' split
  all_goals first | rfl | omega | grind only

theorem deposit (act : f.method = .deposit) : dry f = plan f (.deposit f.qty) := by
  cases row : f.row with
  | none =>
    cases listed : f.listed <;> by_cases zero : f.qty = 0 <;> by_cases self : f.actor = f.market.vault <;>
      simp [dry,select,act,CodeMarginSelect.deposit,row,listed,zero,self,expected,plan,enabled,prepare,
        empty,gt_iff_lt,Nat.pos_iff_ne_zero,funding,resolve,write,CodeMarginExecution.read,transfer,value,m,key,effect,payment,result,rated,refresh,CodeMarginExecution.rating,MarginExecution.Projection.recalc]
  | some x =>
    by_cases owner : x.owner = f.actor <;> cases matched : f.matchesMarket <;>
      cases listed : f.listed <;> by_cases zero : f.qty = 0 <;> by_cases self : f.actor = f.market.vault <;>
      simp [dry,select,act,CodeMarginSelect.deposit,row,listed,zero,owner,self,matched,expected,plan,enabled,
        prepare,gt_iff_lt,Nat.pos_iff_ne_zero,funding,resolve,write,CodeMarginExecution.read,transfer,
        value,m,key,effect,payment,result,rated,refresh,calculated] <;> simp_all

theorem approval (act : f.method = .approve) : dry f = plan f (.approve f.qty) := by
  cases row : f.row with
  | none => simp [dry,select,act,plan,enabled,prepare,CodeMarginSelect.approve,row,expected]
  | some x =>
    by_cases owner : x.owner = f.actor <;> cases matched : f.matchesMarket <;>
      by_cases short : f.qty < x.exposure <;>
      simp [dry,select,act,plan,enabled,prepare,CodeMarginSelect.approve,row,expected,owner,matched,
        short,ge_iff_le,← Nat.not_lt,plain,resolve,write,CodeMarginExecution.read,transfer] <;> rfl

theorem withdraw (act : f.method = .withdraw) : dry f = plan f (.withdraw f.qty) := by
  cases row : f.row with
  | none => simp [dry,select,act,plan,enabled,prepare,CodeMarginSelect.withdraw,row,expected]
  | some x =>
    by_cases owner : x.owner = f.actor <;> by_cases zero : f.qty = 0 <;>
      by_cases short : x.collateral < f.qty <;>
      simp [dry,select,act,CodeMarginSelect.withdraw,row,zero,owner,expected,plan,enabled,prepare,
        gt_iff_lt,Nat.pos_iff_ne_zero,ge_iff_le,← Nat.not_lt,short,refresh]
    by_cases unsafeRow : MarginExecution.Projection.recalc (x.collateral - f.qty) x.exposure f.market.weight < f.market.threshold <;>
      simp [unsafeRow,owner,row,zero,resolve,write,CodeMarginExecution.read,transfer,
      linked,value,key,effect,payment,result,rated,calculated,gt_iff_lt,Nat.pos_iff_ne_zero]

theorem lock (act : f.method = .lock) : dry f = plan f (.lock f.qty) := by
  cases row : f.row with
  | none =>
    cases listed : f.listed <;> by_cases owner : f.market.controller = f.actor <;>
      simp [dry,select,act,plan,enabled,prepare,CodeMarginSelect.lock,row,expected,listed,owner]
  | some x =>
    cases listed : f.listed <;> by_cases owner : f.market.controller = f.actor <;>
      cases matched : f.matchesMarket <;> by_cases zero : f.qty = 0 <;>
      by_cases short : x.approval < x.exposure + f.qty <;>
      simp [dry,select,act,plan,enabled,prepare,CodeMarginSelect.lock,row,expected,owner,matched,
        listed,zero,gt_iff_lt,Nat.pos_iff_ne_zero,← Nat.not_lt,short]
    have same : mode (x.exposure + f.qty) f.market.weight =
        (if shifted (x.exposure + f.qty) f.market.weight then .shifted else .normal) := by
      rw [mode,ite_eq_right (by omega)]
    simp [plain,resolve,write,CodeMarginExecution.read,transfer,row,effect,payment,result,rated,
      unchanged,refresh,← same,calculated]

theorem release (act : f.method = .release) : dry f = plan f (.release f.qty) := by
  cases row : f.row with
  | none =>
    cases listed : f.listed <;> by_cases owner : f.market.controller = f.actor <;>
      simp [dry,select,act,plan,enabled,prepare,CodeMarginSelect.release,row,expected,listed,owner]
  | some x =>
    cases listed : f.listed <;> by_cases owner : f.market.controller = f.actor <;>
      cases matched : f.matchesMarket <;> by_cases zero : f.qty = 0 <;>
      by_cases short : x.exposure < f.qty <;>
      simp [dry,select,act,plan,enabled,prepare,CodeMarginSelect.release,row,expected,owner,matched,
        listed,zero,gt_iff_lt,Nat.pos_iff_ne_zero,ge_iff_le,← Nat.not_lt,short,
        plain,resolve,write,CodeMarginExecution.read,transfer,effect,payment,result,rated,
        unchanged,refresh,calculated]

def settled (x : Account n) (amount : Nat) : Update n :=
  ⟨{x with
    collateral := x.collateral - amount, exposure := 0,healthBps := 10000*S, liquidations := x.liquidations + 1},
    f.market.vault,f.market.controller,amount⟩

theorem resolveTaken (x : Account n) (row : f.row = some x) (e c b : Bool)
    (q : Nat) (eq : actual f x (taken e c b) = some q) :
    (expected (.liquidate (.settled e c b (decide (0 < q))))).bind (resolve f) =
      some (effect f.market .liquidate (settled f x q)) := by
  have ret : CodeMarginExecution.read f (taken e c b) = some (some q) := by
    cases b <;> simp only [taken,Bool.false_eq_true,ite_false,ite_true,owed,value,key,
      CodeMarginExecution.read,row,Option.bind_eq_bind,Option.bind_some,Option.pure_def] at eq ⊢ <;> rw [eq] <;> rfl
  have pay : transfer f (some (linked 23,linked 20,linked 33,taken e c b)) =
      some [⟨f.market.asset,.transfer f.market.vault f.market.controller q⟩] := by
    simp only [transfer,linked,value,key,row,Option.bind_eq_bind,Option.bind_some,eq,Option.pure_def]
  simp only [expected,resolve,write,Option.bind_eq_bind,Option.bind_some,row,eq,ret,effect,payment,settled,
    result,gt_iff_lt,decide_eq_true_eq]
  split
  · rw [pay]; rfl
  · rfl

theorem liquidation (act : f.method = .liquidate) : dry f = plan f .liquidate := by
  cases row : f.row with
  | none => cases found : f.found <;>
      simp [dry,select,act,plan,enabled,prepare,CodeMarginSelect.liquidate,row,expected,found]
  | some x =>
    cases found : f.found <;> by_cases ok : f.market.threshold ≤ x.healthBps <;>
      simp only [dry,select,act,plan,enabled,prepare,CodeMarginSelect.liquidate,row,found,ok,
        ← Nat.not_le (a := f.market.threshold) (b := x.healthBps),
        Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,not_true_eq_false,
        not_false_eq_true,Option.bind_some,Option.map_none,Option.map_some] <;> try rfl
    apply resolveTaken f x row
    change _ = some (min x.collateral (charge x.exposure f.rate f.market.tick))
    simp only [taken,decide_eq_true_eq,gt_iff_lt]
    split
    · rename_i h
      rw [Nat.min_eq_left (Nat.le_of_lt h)]
      rfl
    · rename_i h
      rw [Nat.min_eq_right (Nat.le_of_not_gt h)]
      rfl

end SoraSwap.CodeMarginPlan
