/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EscrowTerms
import SoraSwap.RequestBook

/-!
Rebuild a whole escrow or intent batch from its request, the manager and
the immutable offer terms in any later checked book. The reconstruction
does not read a stored outcome, payment, fee amount or approval. The
native trigger still requires the manager's authenticated event.
-/
namespace SoraSwap.EscrowCash

open Ledger (Asset Op)
open Escrow (Offer Row Config Resolve)
open EscrowExecution (Call Result History Binding)
open EscrowExecution.Projection (execute perform fund finish)
open EscrowPosted (Manager State Route Applied)
open EscrowTerms (charge decode offer cap outgoing)
open EscrowJournal (leg record booked)
open PostedHistory (Policy)
open Accounting (sumFor)
open RequestBook (Ticket body)

variable {n : Nat} {cfg : Config n} {o : Offer n} {actor : Fin n} {id : Nat} {i : Call n}
  {ctx : EscrowExecution.Context n} {v : EscrowExecution.Venue} {out : Result n}
  {d : Policy n} {c : Manager n} {x : MultiSigner.Call n} {a : AssetPermit.Approval n}
  {s t z : State n} {r : Route}

/-- A completion can change a receipt but cannot change its offer. -/
theorem retained {first last : Escrow.State n}
    (later : Escrow.Run cfg first last) (stored : (first.book id).map Row.terms = some o) :
    (last.book id).map Row.terms = some o := by
  induction later with
  | refl => exact stored
  | @next _ _ _ j _ _ step ih =>
    cases step with
    | fund _ _ _ fresh _ _ =>
      by_cases same : id = j
      · subst id
        simp [fresh] at ih
      simpa [Escrow.write,same] using ih
    | finish _ _ _ _ old _ =>
      by_cases same : id = j
      · subst id
        simpa [Escrow.write,old] using ih
      simpa [Escrow.write,same] using ih

def plan (cfg : Config n) (o : Offer n) (actor : Fin n) : Call n → List (Op n)
  | .openEscrow _ a q .. | .openIntent a _ q .. => leg a actor cfg.custody q
  | .accept _ | .trigger =>
    match o.kind with
    | .escrow taker _ => leg o.asset cfg.custody taker o.amount
    | _ => []
  | .refund | .cancel => leg o.asset cfg.custody o.owner o.amount
  | .fill q =>
    match o.kind with
    | .intent output _ bps _ =>
      let fee := Escrow.fee cfg o bps
      leg output actor o.owner (if actor = o.owner then 0 else q) ++
        leg o.asset cfg.custody actor (o.amount - fee) ++ leg o.asset cfg.custody cfg.fees fee
    | _ => []

private theorem settled {l u : Ledger.State n} {rc : Escrow.Receipt n}
    (paid : Resolve cfg ctx.auth o l rc u) (args : Binding ctx id i rc.outcome) :
    booked cfg o (some rc) = plan cfg o rc.caller i := by
  cases paid with
  | accept _ _ _ _ trigger _ _ _ _ _ =>
    cases trigger <;> cases i <;> first | contradiction | rfl
  | cancel | refund => cases i <;> first | contradiction | rfl
  | fill _ _ _ _ _ _ _ _ _ _ terms _ _ _ _ _ _ _ =>
    cases i <;> try contradiction
    cases args
    simp only [booked,plan,terms]

theorem recorded {opening : Escrow.State n}
    (done : execute v cfg ctx opening id i = some out) :
    ∃ o, (out.state.book id).map Row.terms = some o ∧
      record cfg out.state id = plan cfg o ctx.actor i := by
  by_cases close : EscrowExecution.closing i
  · obtain ⟨row,_,_,_,resolved⟩ := EscrowExecution.selected close done
    obtain ⟨_,_,binding,paid,rfl⟩ := EscrowExecution.completion resolved
    refine ⟨row.terms,by simp [finish,Escrow.write],?_⟩
    simp only [record,finish,Escrow.write,ite_true]
    exact settled paid binding
  have admitted := (EscrowExecution.admitted done).2.2
  cases i with
  | openEscrow | openIntent =>
    rw [perform] at admitted
    split at admitted
    · rw [fund] at admitted
      split at admitted
      · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp admitted
        simp [record,Escrow.write,booked,plan]
      contradiction
    contradiction
  | _ => exact False.elim (close trivial)

/-- The ticket must be restored in full because trigger events may be
    indexed by the complete request. -/
def rebuild (d : Policy n) (c : Manager n) (z : State n) (ticket : Ticket) :
    Option (List (Op n)) := do
  let t ← WriterBody.restore d.users ticket.1 ticket.2
  let r ← EscrowPosted.route t.signature.root
  if t.address = c.address ∧ r.venue = c.venue then
    let actor ← d.resolve.account (d.users ticket.1).account
    let (id,i) ← EscrowPosted.read c d.resolve t r
    return plan c.config (← offer z id) actor i
  else none

def payout (d : Policy n) (c : Manager n) (z : State n) (w : Fin n)
    (coin : Asset) (ticket : Ticket) :=
  sumFor coin (Ledger.credit w) ((rebuild d c z ticket).getD [])

private theorem leg_debit (a coin : Asset) (src dst w : Fin n) (q : Nat) :
    sumFor coin (Ledger.debit w) (leg a src dst q) =
      if w = src then if a = coin then q else 0 else 0 := by
  by_cases zero : q = 0
  · simp [leg,zero,sumFor]
  by_cases same : w = src <;> simp [leg,zero,sumFor,Ledger.debit,same]

private theorem append (coin : Asset) (w : Fin n) (xs ys : List (Op n)) :
    sumFor coin (Ledger.debit w) (xs ++ ys) =
      sumFor coin (Ledger.debit w) xs + sumFor coin (Ledger.debit w) ys := by
  simp [sumFor]

theorem cost (stored : offer z id = some o) (i : Call n) (actor w : Fin n) (coin : Asset)
    (away : w ≠ cfg.custody) :
    sumFor coin (Ledger.debit w) (plan cfg o actor i) =
      if w = actor then outgoing z w coin (charge id i) else 0 := by
  cases i with
  | openEscrow | openIntent | cancel | refund => simp [plan,charge,leg_debit,outgoing,away]
  | accept | trigger =>
    cases kind : o.kind <;> simp [plan,kind,charge,leg_debit,outgoing,away]
    rfl
  | fill q =>
    obtain ⟨owner,asset,amount,expiry,kind⟩ := o
    cases kind with
    | escrow => simp [plan,charge,outgoing,stored]; rfl
    | intent =>
      simp only [plan,append,leg_debit,ite_eq_right away,charge,outgoing,stored,Nat.add_zero]
      split <;> simp_all

structure Cash (d : Policy n) (c : Manager n) (z : State n) (x : MultiSigner.Call n)
    (ticket : Ticket) (actor : Fin n) (id : Nat) (i : Call n) (o : Offer n) : Prop where
  stored : offer z id = some o
  decoded : decode d c (body ticket) = some (actor,charge id i)
  ordered : x.inv.ops = plan c.config o actor i
  restored : rebuild d c z ticket = some x.inv.ops

theorem checked (app : Applied d c s x t a r actor id i out)
    (later : History c.venue c.config t.book z.book) :
    ∃ req o, x.tag = some (a.ticket.key,req) ∧
      Cash d c z x (a.ticket.key,req.val) actor id i o := by
  obtain ⟨o,stored,plans⟩ := recorded app.executed
  have observed : offer z id = some o := by
    rw [app.result] at later
    exact retained (EscrowExecution.run later) stored
  have order : x.inv.ops = plan c.config o actor i := app.payments.trans plans
  obtain ⟨req,tag,_,root,read⟩ := WriterBody.recovered app.approved
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  have authority := app.authority
  rw [issued.valid.authority] at authority
  have who : d.resolve.account (d.users a.ticket.key).account = some actor := authority
  have addr := Option.some.inj (issued.valid.address.symm.trans app.address)
  have name := root.trans app.entry
  refine ⟨req,o,tag,observed,EscrowTerms.decoded read name who addr app.venue app.parsed,order,?_⟩
  simp only [rebuild,WriterBody.restored app.approved tag,name,EscrowPosted.named,
    ite_eq_left (And.intro addr app.venue),who,app.parsed,observed,Option.bind_eq_bind,
    Option.bind_some,order]
  rfl

variable {ticket : Ticket}

theorem Cash.gross (cash : Cash d c z x ticket actor id i o)
    (w : Fin n) (coin : Asset) (away : w ≠ c.config.custody) :
    sumFor coin (Ledger.debit w) x.inv.ops = cap d c z w coin (body ticket) ∧
    sumFor coin (Ledger.credit w) x.inv.ops = payout d c z w coin ticket := by
  constructor
  · rw [cash.ordered,cap,EscrowTerms.price,cash.decoded]
    exact cost cash.stored i actor w coin away
  rw [payout,cash.restored,Option.getD_some]

/-- The actor is solely liable for positive external debits. The maker
    can solve their own intent but cannot thereby record an output debit. -/
theorem Cash.spender (cash : Cash d c z x ticket actor id i o)
    (w : Fin n) (coin : Asset) (away : w ≠ c.config.custody)
    (spent : 0 < sumFor coin (Ledger.debit w) x.inv.ops) :
    w = actor ∧
    ((∃ q, charge id i = .fund coin q ∧ sumFor coin (Ledger.debit w) x.inv.ops = q) ∨
     ∃ q minimum bps nonce, i = .fill q ∧ o.kind = .intent coin minimum bps nonce ∧
       w ≠ o.owner ∧ sumFor coin (Ledger.debit w) x.inv.ops = q) := by
  have eq := (cash.gross w coin away).1
  rw [cap,EscrowTerms.price,cash.decoded] at eq
  change sumFor coin (Ledger.debit w) x.inv.ops =
    (if w = actor then outgoing z w coin (charge id i) else 0) at eq
  split at eq
  · rename_i who
    refine ⟨who,?_⟩
    cases i with
    | openEscrow _ a q _ _ | openIntent a _ q _ _ _ _ =>
      simp only [charge,outgoing] at eq
      split at eq
      · rename_i same
        subst a
        exact .inl ⟨q,rfl,eq⟩
      omega
    | fill q =>
      obtain ⟨owner,asset,amount,expiry,kind⟩ := o
      simp only [charge,outgoing,cash.stored] at eq
      cases kind with
      | escrow => exact False.elim (Nat.ne_of_gt spent eq)
      | intent output minimum bps nonce =>
        change sumFor coin (Ledger.debit w) x.inv.ops =
          (if output = coin then if w = owner then 0 else q else 0) at eq
        split at eq
        · rename_i same
          subst output
          split at eq
          · omega
          exact .inr ⟨q,minimum,bps,nonce,rfl,rfl,by assumption,eq⟩
        omega
    | _ => exact False.elim (Nat.ne_of_gt spent eq)
  omega

end SoraSwap.EscrowCash
