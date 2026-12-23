/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmPayment
import SoraSwap.DlmmExecutionBounds

/-! Expose price, fee and position guarantees at the same signed
operation as the funding and cash proofs. -/
namespace SoraSwap.DlmmRules
open LiquidityPosted (Manager State Pick Effect)
open DlmmReturn (Notice)
open DlmmPayment (Paid)
open MultiSigner (Call)
open PostedHistory (Policy)
open AssetIntent (Ticket)

variable {n : Nat} {d e : Policy n} {c : Manager n} {s z v : State n}
  {x y : Call n} {row next : Notice n} {raw : String}

def names :=
  (AssetSignatures.all.filter (fun sig => sig.root.startsWith "dlmm.")).map AssetABI.Signature.root

theorem writers :
    names = LiquidityPosted.routes.map LiquidityPosted.Route.name ++
      SwapIntent.routes.map SwapIntent.Route.name ∧ names.length = 11 ∧
    names.Nodup ∧ names.all LiquidityPosted.allowed = true := by decide +kernel

def Trade (d : Policy n) (c : Manager n) (s z : State n) (x : Call n) (row : Notice n) :=
  ∀ side amount minimum full, row.terms = .swap side amount minimum full →
    let venue := c.pool.snapshot row.ticket
    ∃ (r : SwapIntent.Route) (q : SwapIntent.Quote n),
      row.ticket.signature.root = r.name ∧ side = venue.base ∧ full = r.full ∧
      row.actor = q.trader ∧ amount = q.amount ∧ minimum = q.minimum ∧ row.result = q.paid ∧
      SwapIntent.price venue r d.users d.resolve row.ticket = some q ∧
      SwapIntent.instructions venue r q = x.inv.ops ∧
      SwapIntent.Settlement venue r q s.ledger z.ledger ∧
      0 < q.used ∧ q.used ≤ amount ∧ (full = true → q.used = amount) ∧
      0 < row.result ∧ minimum ≤ row.result ∧
      SwapExecution.Report venue.pool amount minimum q.used row.result full ∧
      DlmmExecutionBounds.Bounds venue.pool amount q.used row.result

theorem trade (ok : Paid d c s z x row) : Trade d c s z x row := by
  intro side amount minimum full shape
  cases ok.basis with
  | @edit _ _ _ _ _ kind _ _ _ _ =>
    cases kind <;> contradiction
  | @swap _ _ r q _ _ price =>
    cases shape
    exact ⟨r,q,price.entry.trans price.name,rfl,rfl,rfl,rfl,rfl,rfl,price.quote,
      price.ordered,price.settled,price.priced.debit.1,price.priced.debit.2.1,
      price.priced.debit.2.2,price.priced.credit.1,price.priced.credit.2,
      price.effects,DlmmExecutionBounds.bounds price.effects⟩

def claim (t : Ticket) :=
  if t.signature.root = LiquidityPosted.Route.collect.name then
    t.args.lookup "position_id" else none

theorem claimed (ok : Paid d c s z x row) (hit : claim row.ticket = some raw) :
    ∃ p : Pick c s row.actor raw .collect, Effect p x.inv.ops z := by
  unfold claim at hit
  split at hit
  · rename_i name
    cases ok.basis with
    | @edit _ _ r _ _ kind _ p order _ =>
      obtain ⟨_,_,_,root,_⟩ := order.approved
      have eq : r.name = LiquidityPosted.Route.collect.name :=
        ((root.trans order.entry).symm).trans name
      have route := (LiquidityPosted.named r).symm.trans
        ((congrArg LiquidityPosted.route eq).trans (LiquidityPosted.named _))
      cases Option.some.inj route
      have args := order.fields
      cases kind with
      | collect =>
        cases Option.some.inj (args.symm.trans hit)
        exact ⟨p,order.effect⟩
      | _ => contradiction
    | @swap _ _ r _ _ _ price =>
      have impossible : r.name ≠ LiquidityPosted.Route.collect.name := by
        cases r <;> decide +kernel
      exact (impossible ((price.entry.trans price.name).symm.trans name)).elim
  · contradiction

theorem noRepeat (first : Paid d c s z x row) (second : Paid e c z v y next)
    (one : claim row.ticket = some raw) (two : claim next.ticket = some raw) :
    y.inv.ops = [] := by
  obtain ⟨_,paid⟩ := claimed first one
  obtain ⟨_,again⟩ := claimed second two
  exact paid.no_repeat first.prior again

theorem positive (ok : Paid d c s z x row) (active : x.inv.ops ≠ []) :
    0 < row.result := by
  cases ok.basis with
  | @edit _ _ _ _ _ kind value _ _ calcValue =>
    cases kind with
    | add => exact calcValue.2.2.2.2.1
    | remove =>
      obtain ⟨_,_,_,_,_,_,pos,_⟩ := calcValue
      exact pos
    | collect =>
      obtain ⟨b,q,_,order,_,total,_⟩ := calcValue
      change 0 < value
      by_cases zero : b.2 = 0 ∧ q.2 = 0
      · exact (active (by rw [order,zero.1,zero.2]; rfl)).elim
      omega
  | swap _ _ price => exact price.priced.credit.1

end SoraSwap.DlmmRules
