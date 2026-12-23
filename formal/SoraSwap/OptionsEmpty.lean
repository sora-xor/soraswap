/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsLifetime

/-!
An options request can change the book without a ledger transfer. The
host supplies the same interval, approvals, feeds and live series as in
OptionsPosted, and must retain the invocation even for an empty notice.
Only a zero exercise, or a close or sync with no refund, can take this path.
-/
namespace SoraSwap.OptionsEmpty

open AssetPermit (Approval)
open PostedHistory (Policy Batch Approved lookup lookup_iff batch)
open OptionsCustody.Projection (Leg prepare pay execute put)
open OptionsPosted (Manager State Route Action Reset Ready Fields Selected Valid Current
  route read plan write grant context quoted rounds reset idle)
open OptionsPurchase.Projection (collateral)
open OptionsExercise.Projection (price)

variable {n m p : Nat} {d : Policy n} {c : Manager n m p} {s v : State n m p}
  {x : MultiSigner.Call n} {a : Approval n} {r : Route} {actor : Fin n} {i : Action n m p}
  {j : Fin m} {k : Fin p} {u : Reset} {path : OptionsExercise.Projection.Route}

def step (d : Policy n) (c : Manager n m p) (s : State n m p) (b : Batch n) :
    Option (State n m p) := do
  let a ← lookup d b
  let r ← route b.name
  let actor ← d.resolve.account (d.users a.ticket.key).account
  let i ← read c d.resolve a.ticket r
  let choice ← plan c s a.ticket actor i
  let leg ← prepare c.config s.cash actor choice.val
  if a.ticket.address = c.address ∧ grant c a.ticket r = true ∧ s.slot ≤ c.now a.ticket ∧
      leg.amount = 0 ∧ b.ops = [] then
    return write s (c.now a.ticket) ⟨s.ledger,leg.next⟩ i
  else none

theorem nonempty {b : Batch n} (writes : b.ops ≠ []) : step d c s b = none := by
  simp [step,writes]

theorem scope {book : List (Approval n)} {users other : MultiSigner.Directory}
    (same : AssetScope.Agree book users other) (network : CanonicalRequest.Bytes)
    (ρ : AssetInstruction.Resolution n) (c : Manager n m p) :
    step ⟨network,users,ρ,book⟩ c = step ⟨network,other,ρ,book⟩ c := by
  funext u b
  simp only [step,AssetScope.approval same network ρ]
  cases eq : lookup ⟨network,other,ρ,book⟩ b with
  | none => rfl
  | some y =>
    obtain ⟨_,_,_,_,issued⟩ := lookup_iff.mp eq
    simp only [Option.bind_eq_bind,Option.bind_some,(same y issued.record.1).1]

structure Applied (d : Policy n) (c : Manager n m p) (s : State n m p) (x : MultiSigner.Call n)
    (v : State n m p) (a : Approval n) (r : Route) (actor : Fin n) (i : Action n m p) : Prop where
  approved : Approved d (batch x) a
  entry : x.inv.entry.name = r.name
  signature : a.ticket.signature = r.signature
  address : a.ticket.fields "contract_address" = some c.address
  authority : (a.ticket.fields "authority").bind d.resolve.account = some actor
  granted : grant c a.ticket r = true
  decoded : read c d.resolve a.ticket r = some i
  fields : Fields c d.resolve a.ticket r i
  clock : s.slot ≤ c.now a.ticket
  selected : ∃ y, Selected c s a.ticket actor i y ∧
    execute c.config x.inv.auth s.cash actor y = some v.cash ∧
    ∃ leg, prepare c.config s.cash actor y = some leg ∧
      leg.amount = 0 ∧ x.inv.ops = [] ∧ v.ledger = s.ledger
  result : v = write s (c.now a.ticket) v.cash i

theorem applied (ok : step d c s (batch x) = some v) :
    ∃ a r actor i, Applied d c s x v a r actor i := by
  obtain ⟨a,look,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,path,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨actor,who,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨i,input,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨choice,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨leg,prep,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · rename_i guards
    obtain ⟨addr,role,clock,zero,ops⟩ := guards
    cases rest
    obtain ⟨_,_,_,root,issued⟩ := lookup_iff.mp look
    unfold route at path
    have hit := List.find?_some path
    have name : (batch x).name = r.name := (of_decide_eq_true hit).symm
    refine ⟨a,r,actor,i,lookup_iff.mp look,name,OptionsPosted.signature issued.valid.declared
      (root.trans name),by rw [issued.valid.address,addr],
      by rw [issued.valid.authority]; exact who,role,input,OptionsPosted.fields input,clock,
      ⟨choice.val,choice.property,?_,leg,prep,zero,ops,rfl⟩,rfl⟩
    simp only [execute,prep,Option.bind_some,pay,zero,ite_true,Option.map_some]
    rfl
  · contradiction

theorem Applied.actions (app : Applied d c s x v a r actor i) :
    (∃ k path, i = .exercise k path) ∨ (∃ j, i = .close j) ∨ ∃ j u, i = .sync j u := by
  obtain ⟨_,sel,_,leg,prep,zero,_⟩ := app.selected
  cases sel with
  | exercise => exact .inl ⟨_,_,rfl⟩
  | close => exact .inr (.inl ⟨_,rfl⟩)
  | sync => exact .inr (.inr ⟨_,_,rfl⟩)
  | fund | withdraw | surplus | buy =>
    all_goals
      rw [prepare] at prep
      split at prep
      · cases prep
        dsimp only at zero
        omega
      · contradiction

theorem Applied.unchanged (app : Applied d c s x v a r actor i) :
    x.inv.ops = [] ∧ v.ledger = s.ledger ∧ v.next = s.next := by
  obtain ⟨_,_,_,_,_,_,ops,ledger⟩ := app.selected
  refine ⟨ops,ledger,?_⟩
  rw [app.result]
  rcases app.actions with ⟨_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,_,rfl⟩ <;> rfl

theorem Applied.boundary (app : Applied d c s x v a r actor i) :
    OptionsPosted.boundary x.inv.entry.name = true := by
  rw [app.entry]
  have fields := app.fields
  rcases app.actions with ⟨_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,_,rfl⟩ <;>
    cases r <;> first | decide +kernel | contradiction

theorem Applied.settlement (app : Applied d c s x v a r actor (.exercise k path))
    (safe : Ready c s) :
    ∃ pos f msg, s.cash.book.positions k = some pos ∧ c.feed k = some f ∧
      let w := s.rounds pos.series
      let ctx := context c a.ticket actor
      let payout := min (price w.terms pos.notional (OptionsExercise.highest f.log) msg.data) pos.locked
      Valid c w ∧ Current c w f ∧ pos.locked = collateral w.series pos.notional ∧
      OptionsExercise.History w.terms w.previous ctx.now f.log f.row ∧
      OptionsExercise.Rights w.terms ctx f.row pos path msg ∧
      OptionsExercise.Published w.terms w.previous ctx.now f.log msg ∧
      OptionsSettlement.Projection.settle c.config x.inv.auth s.cash k w.terms ctx f.row path =
        some v.cash ∧
      payout = 0 ∧ x.inv.ops = [] ∧
      v.cash.book.positions k = some {pos with closed := true, paid := 0, locked := 0} ∧
      (v.cash.book.seats pos.series).free = (s.cash.book.seats pos.series).free + pos.locked ∧
      v.cash.book.reserved + pos.locked = s.cash.book.reserved ∧
      v.cash.book.settled = s.cash.book.settled ∧ v.ledger = s.ledger := by
  obtain ⟨_,selected,ok,leg,prep,zero,ops,ledger⟩ := app.selected
  cases selected with
  | exercise seen oracle valid agrees funded quote checked same =>
    rename_i pos f msg amount
    let w := s.rounds pos.series
    let ctx := context c a.ticket actor
    have hist : OptionsExercise.History w.terms w.previous ctx.now f.log f.row := by
      rw [← agrees.2.1,← agrees.2.2.1]
      exact .later f.evidence (Nat.le_trans agrees.1 (Nat.le_trans safe.2 app.clock))
    obtain ⟨rights,published⟩ := OptionsExercise.authorized hist quote
    have exactPrice : OptionsSettlement.Projection.settle c.config x.inv.auth s.cash k w.terms
        ctx f.row path = some v.cash := by
      unfold OptionsSettlement.Projection.settle
      simp only [seen,Option.bind_some,quote,checked,ctx,w]
      rw [← OptionsSettlement.capped_close seen amount,same,OptionsSettlement.capped_close seen]
      exact ok
    obtain ⟨_,found,_,closed,free,lock,total,_⟩ := OptionsCustody.payout ok
    rw [seen] at found
    cases found
    have noPayment : min (quoted w pos f msg) pos.locked = 0 := by
      simp only [prepare,seen,Option.bind_some] at prep
      split at prep
      · cases prep
        exact zero
      · contradiction
    rw [noPayment] at closed
    rw [noPayment,Nat.add_zero] at free total
    refine ⟨pos,f,msg,seen,oracle,valid,agrees,funded,hist,rights,published,exactPrice,?_,ops,
      closed,free,lock,total,ledger⟩
    rw [← (OptionsExercise.evidence hist).peak]
    exact noPayment

/-- With the scale invariant, an open ticket covers its positive notional,
    so a zero capped payout also determines the uncapped reference price. -/
theorem Applied.zero_price {sc : Ledger.Asset → Nat}
    (app : Applied d c s x v a r actor (.exercise k path))
    (safe : OptionsScale.Ready sc c.config s.cash) (opening : c.opening ≤ s.slot) :
    ∃ pos f msg, s.cash.book.positions k = some pos ∧ c.feed k = some f ∧
      let w := s.rounds pos.series
      let ctx := context c a.ticket actor
      OptionsExercise.Rights w.terms ctx f.row pos path msg ∧
      OptionsExercise.Published w.terms w.previous ctx.now f.log msg ∧
      0 < pos.locked ∧ price w.terms pos.notional (OptionsExercise.highest f.log) msg.data = 0 := by
  obtain ⟨pos,f,msg,seen,oracle,_,_,_,_,rights,published,_,zero,_⟩ :=
    app.settlement ⟨safe.sound,opening⟩
  have covers := (safe.grid.positions k pos seen).covers rights.2.1
  have live := Nat.lt_of_lt_of_le (safe.sound.exact.positive k pos seen) covers
  exact ⟨pos,f,msg,seen,oracle,rights,published,live,by omega⟩

/-- An empty refund only clears the writer of an already idle seat. -/
def Cleared (s v : State n m p) (j : Fin m) :=
  (s.cash.book.seats j).free = 0 ∧ (s.cash.book.seats j).notional = 0 ∧
  v.cash.book = {s.cash.book with seats := put s.cash.book.seats j ⟨none,0,0⟩}

theorem cleared {sync : Bool} {leg : Leg n m p} {auth : Ledger.Admit n}
    (ok : execute c.config auth s.cash actor (.refund j sync) = some v.cash)
    (prep : prepare c.config s.cash actor (.refund j sync) = some leg)
    (zero : leg.amount = 0) : Cleared s v j ∧ (sync → actor = c.config.owner) := by
  obtain ⟨_,prepared,_,book⟩ := OptionsCustody.unpack ok
  have same := Option.some.inj (prepared.symm.trans prep)
  subst leg
  rw [prepare] at prepared
  split at prepared
  · rename_i guards
    cases prepared
    dsimp only at zero
    refine ⟨⟨zero,guards.2.1,?_⟩,guards.1⟩
    simp [book,zero,guards.2.1]
  · contradiction

theorem Applied.closed (app : Applied d c s x v a r actor (.close j)) :
    (s.rounds j).series.status ≠ 0 ∧ (s.rounds j).series.expiry ≤ c.now a.ticket ∧
    Cleared s v j ∧ (v.rounds j).series.status = 0 := by
  obtain ⟨_,sel,ok,_,prep,zero,_⟩ := app.selected
  cases sel with
  | close live expired =>
    have vacant := (cleared (c := c) (s := s) (v := v) ok prep zero).1
    refine ⟨live,expired,vacant,?_⟩
    rw [app.result]
    simp [write,rounds,put,idle,vacant.2.2,expired]

theorem Applied.synced (app : Applied d c s x v a r actor (.sync j u)) :
    actor = c.config.owner ∧ c.admin a.ticket = true ∧ OptionsPosted.Sync (c.now a.ticket) u ∧
    (s.rounds j).series.status ≠ 0 ∧ Cleared s v j ∧ v.rounds j = reset (s.rounds j) u ∧
    (v.rounds j).previous = (s.rounds j).oracleSlot ∧ (v.rounds j).result = none := by
  obtain ⟨_,sel,ok,_,prep,zero,_⟩ := app.selected
  cases sel with
  | sync live valid =>
    obtain ⟨vacant,owner⟩ := cleared (c := c) (s := s) (v := v) ok prep zero
    have shape : r = .sync := by
      have h := app.fields
      cases r <;> first | rfl | contradiction
    have replaced : v.rounds j = reset (s.rounds j) u := by rw [app.result]; simp [write,rounds,put]
    exact ⟨owner rfl,by subst r; exact app.granted,valid,live,vacant,replaced,
      by rw [replaced]; rfl,by rw [replaced]; rfl⟩

end SoraSwap.OptionsEmpty
