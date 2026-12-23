/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmReturn
import SoraSwap.FundingReport

/-! Join the signed cash terms, position or fill evidence and ledger
execution of a single pool or router call. -/
namespace SoraSwap.DlmmPayment
open LiquidityPosted (Manager State Ready Pick Applied pool step)
open PostedHistory (Policy Batch Approved lookup lookup_iff batch)
open DlmmReturn (Notice read amount gain Receipt)
open AssetPermit (Approval)
open MultiSigner (Call)

variable {n : Nat} {c : Manager n} {s z : State n} {d : Policy n} {x : Call n}
  {b : Batch n} {a : Approval n} {row : Notice n}

inductive Computed (d : Policy n) (c : Manager n) (s : State n) (x : Call n) :
    State n → Notice n → Prop
  | edit {z a r who raw kind result} {p : Pick c s who raw kind}
      (order : LiquidityPosted.Edited d c s x z a r who raw kind p)
      (calculated : Receipt p z x.inv.ops result) :
      Computed d c s x z ⟨a.ticket,who,DlmmTerms.edit kind,result⟩
  | swap {u a r q}
      (approval : Approved d (batch x) a)
      (fixed : SwapPosted.Fixed (pool c s) r a.ticket)
      (paid : SwapContinuity.Applied ((pool c s).policy d) s.now (SwapPosted.item (batch x) a) u a r q) :
      Computed d c s x ⟨s.market,u⟩
        ⟨a.ticket,q.trader,.swap (c.pool.snapshot a.ticket).base q.amount q.minimum r.full,q.paid⟩

structure Paid (d : Policy n) (c : Manager n) (s z : State n) (x : Call n) (row : Notice n) : Prop where
  prior : Ready c s
  after : Ready c z
  quoted : read d c s z row.ticket = some row
  authority : d.resolve.account (d.users row.ticket.key).account = some row.actor
  terms : DlmmTerms.terms d.resolve c (WriterBody.input row.ticket) = some row.terms
  cash : DlmmCash.Cash c.pool.market.asset c.pool.market.vault s.ledger z.ledger row.actor row.terms
  basis : Computed d c s x z row
  executed : Ledger.run s.market.auth s.ledger x.inv.ops = some z.ledger
  funding : FundingReport.Report s.ledger z.ledger x.inv.ops
  assigned : ∃ a, lookup d (batch x) = some a ∧ a.ticket = row.ticket

theorem value (ready : Ready c s) (ok : Applied d c s x z) :
    ∃ row, Computed d c s x z row ∧
      amount c s z row.ticket row.actor row.terms = some row.result := by
  cases ok with
  | @edit w a r actor raw change p e =>
    obtain ⟨_,_,_,name,_⟩ := e.approved
    obtain ⟨v,eq,calculated⟩ := DlmmReturn.computed ready (name.trans e.entry) e.parsed e.effect
    exact ⟨_,.edit e calculated,eq⟩
  | @swap u a r q approved fixed price =>
    refine ⟨_,.swap approved fixed price,?_⟩
    let venue := c.pool.snapshot a.ticket
    have asset : venue.asset = s.market.asset := price.fresh.market.assets
    have received : u.ledger.balance venue.output q.trader =
        s.ledger.balance venue.output q.trader + q.paid := price.settled.traderReceived
    unfold SwapIntent.Venue.output at received
    rw [asset] at received
    change some (u.ledger.balance (s.market.asset (!venue.base)) q.trader -
      s.ledger.balance (s.market.asset (!venue.base)) q.trader) = some q.paid
    rw [received,Nat.add_sub_cancel_left]

theorem identified (ready : Ready c s) (basis : Computed d c s x z row) :
    (∃ a, lookup d (batch x) = some a ∧ a.ticket = row.ticket) ∧
    d.resolve.account (d.users row.ticket.key).account = some row.actor ∧
    DlmmTerms.terms d.resolve c (WriterBody.input row.ticket) = some row.terms := by
  have stable := LiquidityHistory.preserved ready.2
  cases basis with
  | edit e _ =>
    have who := e.authority
    have addr := e.address
    obtain ⟨_,_,_,name,issued⟩ := e.approved
    rw [issued.valid.authority] at who
    rw [issued.valid.address] at addr
    exact ⟨⟨_,lookup_iff.mpr e.approved,rfl⟩,who,
      DlmmTerms.liquidity (d := d) (name.trans e.entry) (Option.some.inj addr) e.parsed⟩
  | @swap u a r q approval fixed paid =>
    have assets : (c.pool.snapshot a.ticket).asset = c.pool.market.asset :=
      paid.fresh.market.assets.trans stable.asset
    exact ⟨⟨_,lookup_iff.mpr approval,rfl⟩,paid.priced.trader,DlmmTerms.trade (d := d)
      (paid.entry.trans paid.name) fixed.1 assets paid.quote⟩

theorem priced (ready : Ready c s) (ok : step d c s (batch x) = some z) :
    ∃ row, Paid d c s z x row := by
  have app := LiquidityPosted.applied ready ok
  obtain ⟨after,exec⟩ := app.advance ready
  obtain ⟨row,basis,actual⟩ := value ready app
  obtain ⟨assigned,authority,terms⟩ := identified ready basis
  refine ⟨row,ready,after,?_,authority,terms,?_,basis,exec,FundingReport.report
    (FundingJournal.executed exec),assigned⟩
  · simp only [DlmmReturn.read,authority,terms,actual,Option.bind_eq_bind,Option.bind_some]
    rfl
  · obtain ⟨a,actor,i,approved,who,parsed,cash⟩ := DlmmCash.checked ready app
    obtain ⟨b,assigned,tag⟩ := assigned
    cases Option.some.inj ((lookup_iff.mpr approved).symm.trans assigned)
    rw [tag] at who parsed
    cases Option.some.inj (authority.symm.trans who)
    cases Option.some.inj (terms.symm.trans parsed)
    exact cash

def bill (d : Policy n) (c : Manager n) (s : State n) (b : Batch n) := do
  let z ← step d c s b
  let a ← lookup d b
  let row ← read d c s z a.ticket
  return (z,row)

theorem billed (ready : Ready c s) (ok : step d c s (batch x) = some z) :
    ∃ row, bill d c s (batch x) = some (z,row) ∧ Paid d c s z x row := by
  obtain ⟨r,paid⟩ := priced ready ok
  obtain ⟨a,approved,tag⟩ := paid.assigned
  refine ⟨r,?_,paid⟩
  simp only [bill,ok,approved,tag,paid.quoted,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem accepted (ready : Ready c s) (ok : bill d c s (batch x) = some (z,row)) :
    step d c s (batch x) = some z ∧ Paid d c s z x row := by
  have original := ok
  simp only [bill,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,run,_,_,_,_,rfl,rfl⟩ := ok
  obtain ⟨_,eq,paid⟩ := billed ready run
  cases Option.some.inj (original.symm.trans eq)
  exact ⟨run,paid⟩

theorem single (one : Paid d c s z x row) {other : Notice n}
    (two : Paid d c s z x other) : row = other := by
  obtain ⟨_,first,h⟩ := one.assigned
  obtain ⟨_,last,k⟩ := two.assigned
  cases Option.some.inj (first.symm.trans last)
  have same := one.quoted
  rw [← h,k,two.quoted] at same
  exact (Option.some.inj same).symm

end SoraSwap.DlmmPayment
