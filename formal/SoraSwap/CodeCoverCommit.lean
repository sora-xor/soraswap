/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeCoverRuntime
import SoraSwap.CodeCoverLive

/-! Relate the instruction-derived receipts to the accounting model.
The statement compares whole options. In particular, rejected calls
produce no committed payment, return, table update or book change. -/
namespace SoraSwap.CodeCoverCommit
open CodeCoverRuntime
open CodeCoverInputs (Definition Accurate)
open CodePolicy (Loaded)
open CoverScan (Table Dense Indexed)
open CoverExecution (State Ticket Call Config Controls Terms)
open CoverExecution.Projection (nextId lookup move execute authorized cash)
open CodeCoverLive (update remove)

variable {n : Nat} {image : Loaded} {g : Definition} {c : Config n} {k : Controls n}
  {auth : Ledger.Admit n} {s : State n} {b : Table} {actor : Fin n} {now id : Nat}
  {x : Ticket n}

def returned (s : State n) (op : Ledger.Op n) : Call n → Value
  | .buy _ => .integer (nextId s)
  | .claim .. => match op.action with
    | .transfer _ _ q => .quantity q
    | _ => .unit
  | _ => .unit

def record (s : State n) (b : Table) (call : Call n) (op : Ledger.Op n) (v : State n) : Receipt n :=
  ⟨v,update b s call,op,returned s op call⟩

def expected (c : Config n) (k : Controls n) (auth : Ledger.Admit n) (s : State n)
    (b : Table) (actor : Fin n) (now : Nat) (call : Call n) :=
  (CoverPosted.transfer c s actor call).bind fun op =>
    (execute c k auth s actor now call).map (record s b call op)

theorem cleared (d : Dense b) (present : b.index id ≠ 0) :
    clear b id (decide (b.index id ≠ b.count)) = remove b id := by
  by_cases e : b.index id = b.count
  · have hit := (d.reverse _ present).2
    rw [e] at hit
    simp only [clear,remove,e,hit,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false]
    congr 1 <;> funext j <;> split <;> simp_all
  · simp [clear,remove,e]

variable (h : CodeCoverImage.Checked image)
include h

theorem payment (c : Config n) (auth : Ledger.Admit n) (s : State n) (src dst : Fin n) (q : Nat) :
    send image.file c auth s src dst q =
      (move c auth s src dst q).map fun out => (out,⟨c.asset,.transfer src dst q⟩) := by
  rw [send,CodeCoverRules.move h,move]
  split
  · simp only [Option.bind_eq_bind,Option.bind_some]
    cases Ledger.step auth s.ledger ⟨c.asset,.transfer src dst q⟩ <;> rfl
  · rfl

theorem funded (c : Config n) (k : Controls n) (auth : Ledger.Admit n) (s : State n)
    (b : Table) (actor : Fin n) (now q : Nat) :
    fund image.file c auth s b actor q = expected c k auth s b actor now (.fund q) := by
  simp only [expected,CoverPosted.transfer,Option.bind_some,execute,fund,
    CodeCoverRules.fund h,payment h]
  split
  · cases move c auth s actor c.vault q <;> rfl
  · rfl

theorem withdrawn (c : Config n) (k : Controls n) (auth : Ledger.Admit n) (s : State n)
    (b : Table) (actor dst : Fin n) (now q : Nat) :
    surplus image.file c auth s b actor dst q =
      expected c k auth s b actor now (.withdraw dst q) := by
  simp only [expected,CoverPosted.transfer,Option.bind_some,execute,surplus,
    CodeCoverRules.ownerCheck h,CodeCoverRules.withdraw h,CodeCoverRules.balance h,payment h]
  by_cases who : c.owner = actor
  · simp only [who,ite_true,true_and]
    split
    · cases move c auth s c.vault dst q <;> rfl
    · rfl
  · simp [who]

theorem purchased (acc : Accurate g c) (k : Controls n) (auth : Ledger.Admit n) (s : State n)
    (b : Table) (actor : Fin n) (now : Nat) (a : Terms) :
    buy image.file g c k auth s b actor now a = expected c k auth s b actor now (.buy a) := by
  simp only [expected,CoverPosted.transfer,Option.bind_some,execute,buy,
    CodeCoverRules.registration h acc,CodeCoverRules.saleGuard,CodeCoverRules.balance h,payment h]
  split
  · simp only [Option.bind_eq_bind,Option.bind_some,guard,ite_true]
    cases move c auth s actor c.vault a.premium <;> rfl
  · rfl

theorem settled (dense : Dense b) (indexed : Indexed b s)
    (seen : lookup s id = some x) (ready : x.status = 2)
    (c : Config n) (auth : Ledger.Admit n) :
    settle image.file c auth s b id x =
    if x.paid = 0 ∧ 0 < x.terms.payout ∧ x.terms.payout ≤ s.reserved then
      (move c auth s c.vault x.owner x.terms.payout).map fun out =>
        ⟨CoverExecution.Projection.close s id x true out, remove b id,
          ⟨c.asset,.transfer c.vault x.owner x.terms.payout⟩,.quantity x.terms.payout⟩
    else none := by
  have live := (indexed.2 id).mpr ⟨x,seen,by simp [CoverExecution.active,ready]⟩
  simp only [settle,CodeCoverRules.pay h,payment h,CodeCoverRules.close h dense indexed seen ready,
    ready,true_and,← and_assoc]
  by_cases ok : x.paid = 0 ∧ 0 < x.terms.payout
  · simp only [ok,ite_true,true_and,Option.bind_eq_bind,Option.bind_some]
    split
    · simp only [Option.bind_some,cleared dense live]
      cases move c auth s c.vault x.owner x.terms.payout <;> rfl
    · cases move c auth s c.vault x.owner x.terms.payout <;> rfl
  · simp [ok]

theorem collected (dense : Dense b) (indexed : Indexed b s) (c : Config n)
    (k : Controls n) (auth : Ledger.Admit n) (actor : Fin n) (now id : Nat) (push : Bool) :
    collect image.file c auth s b actor now id push =
      expected c k auth s b actor now (.claim id push) := by
  simp only [collect,CodeCoverRules.existsCheck h,CodeCoverRules.balance h,
    expected,CoverPosted.transfer,execute]
  cases seen : lookup s id with
  | none => rfl
  | some x =>
    simp only [Option.isSome_some,ite_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      CodeCoverRules.route h]
    by_cases allow : authorized c s actor now x push ∧ x.status = 2
    · simp only [allow,ite_true,true_and,Option.bind_some,
        settled h dense indexed seen allow.2]
      cases push <;> simp only [Bool.false_eq_true,ite_true,ite_false]
      all_goals split <;> cases move c auth s c.vault x.owner x.terms.payout <;> rfl
    · have denied : ¬(authorized c s actor now x push ∧ x.status = 2 ∧ x.paid = 0 ∧
          0 < x.terms.payout ∧ x.terms.payout ≤ s.reserved) :=
        fun h => allow ⟨h.1,h.2.1⟩
      simp [allow,denied]

theorem exactCall (acc : Accurate g c) (dense : Dense b) (indexed : Indexed b s)
    (k : Controls n) (auth : Ledger.Admit n) (actor : Fin n) (now : Nat) (call : Call n) :
    run image.file g c k auth s b actor now call = expected c k auth s b actor now call := by
  cases call with
  | fund q => exact funded h _ _ _ _ _ _ _ _
  | withdraw dst q => exact withdrawn h _ _ _ _ _ _ _ _ _
  | buy a => exact purchased h acc _ _ _ _ _ _ _
  | claim id push => exact collected h dense indexed _ _ _ _ _ _ _
  | observe | expire => rfl

theorem accepts (acc : Accurate g c) (dense : Dense b) (indexed : Indexed b s)
    {call : Call n} {r : Receipt n} :
    run image.file g c k auth s b actor now call = some r ↔
    ∃ op v, CoverPosted.transfer c s actor call = some op ∧
      execute c k auth s actor now call = some v ∧ r = record s b call op v := by
  rw [exactCall h acc dense indexed,expected]
  simp only [Option.bind_eq_some_iff,Option.map_eq_some_iff]
  constructor
  · rintro ⟨op,paid,v,exec,rfl⟩
    exact ⟨op,v,paid,exec,rfl⟩
  · rintro ⟨op,v,paid,exec,rfl⟩
    exact ⟨op,paid,v,exec,rfl⟩

end SoraSwap.CodeCoverCommit
