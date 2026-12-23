/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorExecution

/-! Identify the successful operation independently from the decoded
edits. A missing bond definition blocks a request. Payment methods
reject self-transfers before any proposal reaches ledger admission. -/
namespace SoraSwap.CodeOperatorPlan
open OperatorExecution (Service Terms Context Flow Plan Task)
open OperatorExecution.Projection (prepare delaySlots)
open CodeOperatorSelect (Frame tick active base recorded select)
open CodeOperatorSpec (value key)
open CodeOperatorDecode (expected deposit release plain)
open CodeOperatorExecution (Proposal payment dry resolve write transfer reading read)

variable {n : Nat}

def distinct : Flow n → Bool
  | .none => true
  | .deposit _ a b _ | .release _ a b _ => decide (a ≠ b)

def amount : Flow n → Option Nat
  | .release _ _ _ q => some q
  | _ => none

def measurement : Task → Option Int
  | .heartbeat _ h => some h
  | _ => none

def effect (task : Task) (p : Plan n) : Proposal n :=
  ⟨.act p.next p.event,p.flow,amount p.flow,measurement task⟩

def ready (found : Bool) : Task → Bool
  | .request _ => found
  | _ => true

def plan (sc : Ledger.Asset → Nat) (ctx : Context n) (d : Option Nat) (r : Service n)
    (found : Bool) (task : Task) : Option (Proposal n) := do
  let p ← prepare sc d ctx r task
  if ready found task && distinct p.flow then some (effect task p) else none

variable (sc : Ledger.Asset → Nat) (ctx : Context n) (d : Option Nat) (r : Service n)
  (found : Bool) (digits : Option Nat)

theorem absent (task : Task) :
    dry (active ctx d none found digits task) = none := by
  cases task <;> rfl

theorem accrue (q : Nat) :
    dry (active ctx d (some r) found digits (.accrue q)) =
      plan sc ctx d r found (.accrue q) := by
  by_cases zero : q = 0 <;> by_cases self : ctx.actor = r.terms.feeVault <;>
    simp [dry,active,base,select,CodeOperatorSelect.accrual,plan,prepare,expected,distinct,
      ready,zero,self,Nat.pos_iff_ne_zero] <;> rfl

theorem claim :
    dry (active ctx d (some r) found digits .claim) = plan sc ctx d r found .claim := by
  by_cases owner : r.terms.owner = ctx.actor <;> by_cases blocked : r.funds.jailed = true <;>
    by_cases empty : r.funds.fees = 0 <;> by_cases self : r.terms.feeVault = ctx.actor <;>
    simp [dry,active,base,select,CodeOperatorSelect.claim,plan,prepare,expected,distinct,ready,
      owner,blocked,empty,self,Nat.pos_iff_ne_zero] <;> try rfl
  simp [release,resolve,CodeOperatorExecution.read,transfer,write,reading,payment,effect,amount,measurement,value,key,blocked]

theorem withdraw :
    dry (active ctx d (some r) found digits .withdraw) = plan sc ctx d r found .withdraw := by
  by_cases owner : r.terms.owner = ctx.actor <;> by_cases empty : r.funds.pending = 0 <;>
    by_cases early : ctx.now < r.funds.due <;> by_cases self : r.terms.bondVault = ctx.actor <;>
    simp [dry,active,base,select,CodeOperatorSelect.withdraw,plan,prepare,expected,distinct,ready,
      owner,empty,early,self,Nat.pos_iff_ne_zero,← Nat.not_lt] <;> rfl

theorem bond (q : Nat) :
    dry (active ctx d (some r) found digits (.bond q)) =
      plan sc ctx d r found (.bond q) := by
  by_cases owner : r.terms.owner = ctx.actor
  case neg => simp [dry,active,base,select,CodeOperatorSelect.bond,plan,prepare,owner,expected]
  by_cases zero : q = 0 <;>
    by_cases self : ctx.actor = r.terms.bondVault <;>
    simp [dry,active,base,select,CodeOperatorSelect.bond,plan,prepare,expected,distinct,ready,
      owner,zero,self,Nat.pos_iff_ne_zero] <;> try rfl
  by_cases short : r.funds.bonded + q < r.terms.minimum <;>
    cases health : r.funds.healthy <;>
    simp [short,health,← Nat.not_lt,deposit,resolve,CodeOperatorExecution.read,transfer,write,reading,payment,effect,
      amount,measurement,value,key]

theorem heartbeat (slot : Nat) (health : Int) :
    dry (active ctx d (some r) found digits (.heartbeat slot health)) =
      plan sc ctx d r found (.heartbeat slot health) := by
  let f := active ctx d (some r) found digits (.heartbeat slot health)
  change (expected (.heartbeat (CodeOperatorSelect.heartbeat f))).bind (resolve f) = _
  cases h : CodeOperatorSelect.heartbeat f
  all_goals
    simp [CodeOperatorSelect.heartbeat,f,active,base] at h
    repeat' split at h
  all_goals first | contradiction | skip
  all_goals
    simp [plan,prepare,ready,distinct,expected,plain,resolve,write,transfer,reading,
      CodeOperatorExecution.read,effect,amount,measurement,CodeOperatorExecution.level,f,active,base]
  all_goals grind

theorem request (q : Nat) (seen : sc r.terms.bond = tick digits) :
    dry (active ctx d (some r) found digits (.request q)) =
      plan sc ctx d r found (.request q) := by
  let f := active ctx d (some r) found digits (.request q)
  change (expected (.request (CodeOperatorSelect.request f))).bind (resolve f) = _
  cases h : CodeOperatorSelect.request f
  all_goals
    simp [CodeOperatorSelect.request,f,active,base] at h
    repeat' split at h
  all_goals first | contradiction | skip
  all_goals
    simp [plan,prepare,ready,distinct,seen,expected,plain,resolve,write,transfer,reading,
      CodeOperatorExecution.read,effect,amount,measurement,f,active,base]
  all_goals try grind
  all_goals cases d <;> simp_all [delaySlots,recorded] <;> grind

end SoraSwap.CodeOperatorPlan
