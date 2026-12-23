/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AuctionBook
import SoraSwap.AuctionJournal

/-!
Settlement by order ID against the book at close. Reconstruct the current
prefix by updating just the status of paid orders. The archived lookup
retains cancelled IDs even after their offsets are reused. Requests belong
to this epoch only. Missing IDs decline without reaching the ledger.
-/
namespace SoraSwap.AuctionEpoch

open AuctionBook.Projection (Book Config Row slots)
open AuctionClose (Pool History liveCount held pending)
open AuctionClose.Projection (close)
open AuctionSettlement (Slot Epoch)
open AuctionJournal (Market Attempt call settleAt)
open AssetAccess (Entry Reach approved origins)
open AssetTrace (Mapped execute)
open SignedHistory (Call log)
open Ledger (State)

variable {n : Nat}

structure Request (n : Nat) where
  id : Nat
  attempt : Attempt n

structure Result (n : Nat) where
  ledger : State n
  paid : List Nat
  calls : List (Call n)

def current (paid : List Nat) (o : Row n) : Slot :=
  if o.id ∈ paid then {o.slot with status := 3} else o.slot

def target (b : Book n) (paid : List Nat) (id : Nat) : Option (Row n × Nat) := do
  let (o, i) ← b.lookup id
  if o.slot.status = 1 ∧ id ∉ paid then some (o, i) else none

def market (p : Pool n) (epoch : Epoch) (b : Book n) (paid : List Nat)
    (o : Row n) (i : Nat) : Market n :=
  ⟨epoch, (b.rows.take i).map (current paid), o.owner, p.vault, p.base, p.quote⟩

def prepend (x : Call n) (y : Result n) : Result n := {y with calls := x :: y.calls}

/-- Each request contributes one invocation. Paid IDs accumulate in
    reverse order. Only a fully committed settlement changes this list. -/
def run (e : Entry) (p : Pool n) (epoch : Epoch) (b : Book n) (s : State n)
    (paid : List Nat) : List (Request n) → Result n
  | [] => ⟨s, paid, []⟩
  | q :: rest =>
    match target b paid q.id with
    | none =>
      prepend ⟨⟨e, q.attempt.auth, []⟩, q.attempt.tag⟩ (run e p epoch b s paid rest)
    | some (o, i) =>
      let m := market p epoch b paid o i
      let x := call e m o.slot q.attempt
      match settleAt m s o.slot q.attempt with
      | none => prepend x (run e p epoch b s paid rest)
      | some (_, t) => prepend x (run e p epoch b t (q.id :: paid) rest)

variable {e : Entry} {p : Pool n} {epoch : Epoch} {b : Book n}
  {c : Config} {origin initial s t : State n} {paid final : List Nat}
  {xs : List (Request n)} {o : Row n} {i id : Nat}

theorem selected (hit : target b paid id = some (o,i)) :
    b.lookup id = some (o,i) ∧ o.slot.status = 1 ∧ id ∉ paid := by
  unfold target at hit
  cases h : b.lookup id with
  | none => simp [h] at hit
  | some pair =>
    obtain ⟨row, j⟩ := pair
    simp [h] at hit
    obtain ⟨guard,rfl,rfl⟩ := hit
    exact ⟨rfl,guard⟩

private theorem unchanged {ys : List (Row n)} (other : ∀ x ∈ ys, x.id ≠ id) :
    ys.map (current (id :: paid)) = ys.map (current paid) := by
  apply List.map_congr_left
  intro x hx
  simp [current, other x hx]

/-- A successful lookup in the closing book selects the same offset
    after any earlier payments. Marking it paid changes only that slot. -/
theorem position (book : AuctionBook.Reachable p c origin b initial)
    (hit : target b paid id = some (o,i)) :
    o.id = id ∧ i < 64 ∧ 0 < o.slot.amount ∧
    ∃ right, b.rows.map (current paid) =
      (b.rows.take i).map (current paid) ++ o.slot :: right ∧
      b.rows.map (current (id :: paid)) =
      (b.rows.take i).map (current paid) ++ {o.slot with status := 3} :: right := by
  obtain ⟨lookup,active,fresh⟩ := selected hit
  obtain ⟨cap,key,l,r,split,size,before,_⟩ := AuctionBook.locate book lookup active
  have layout := (AuctionBook.safe book).layout
  have found : b.rows[i]? = some o := by simp [split, ← size]
  have after : ∀ x ∈ r, x.id ≠ id := by
    intro x mem same
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
    have later : b.rows[i+1+j]? = some x := by
      rw [split, ← size, List.getElem?_append_right (by omega)]
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using hj
    have eq := AuctionBook.unique layout found later (key.trans same.symm)
    omega
  refine ⟨key,cap,(layout.forward i o found).2.1,r.map (current paid),?_⟩
  rw [split, ← size, List.take_left, List.map_append, List.map_cons,
    List.map_append, List.map_cons, unchanged before, unchanged after]
  simp [current, key, fresh]

def declined (p : Pool n) (epoch : Epoch) (b : Book n) (s : State n)
    (paid : List Nat) (q : Request n) : Prop :=
  ∀ o i, target b paid q.id = some (o,i) →
    settleAt (market p epoch b paid o i) s o.slot q.attempt = none

/-- The committed journal, segmented by the order IDs of the successful
    requests. Preserve every failed attempt in the input sequence. -/
inductive Posted (e : Entry) (p : Pool n) (epoch : Epoch) (b : Book n) :
    State n → List Nat → List (Request n) → State n → List Nat → List (SignedHistory.Row n) → Prop
  | done {s : State n} {paid : List Nat} : Posted e p epoch b s paid [] s paid []
  | skip {s t : State n} {paid final : List Nat} {xs : List (Request n)} {q : Request n} {rows} :
      declined p epoch b s paid q →
      Posted e p epoch b s paid xs t final rows →
      Posted e p epoch b s paid (q :: xs) t final rows
  | pay {s t : State n} {paid final : List Nat} {xs : List (Request n)} {q : Request n}
      {o : Row n} {i : Nat} {next : State n} {rows} :
      target b paid q.id = some (o,i) →
      settleAt (market p epoch b paid o i) s o.slot q.attempt =
        some (AuctionJournal.payout (market p epoch b paid o i) o.slot, next) →
      Posted e p epoch b next (q.id :: paid) xs t final rows →
      Posted e p epoch b s paid (q :: xs) t final
        (AuctionJournal.rows e (market p epoch b paid o i) o.slot q.attempt ++ rows)

def Linked (e : Entry) (xs : List (Request n)) (calls : List (Call n)) : Prop :=
  ∀ x ∈ calls, x.inv.entry = e ∧
    (∀ op ∈ x.inv.ops, AssetTrace.kind op.action = .transfer) ∧
    ∃ q ∈ xs, x.tag = q.attempt.tag

private theorem cons {ys : List (Call n)} {x : Call n} {q : Request n}
    (entry : x.inv.entry = e) (tag : x.tag = q.attempt.tag)
    (only : ∀ op ∈ x.inv.ops, AssetTrace.kind op.action = .transfer) (tail : Linked e xs ys) :
    Linked e (q :: xs) (x :: ys) := by
  intro y mem
  rcases List.mem_cons.mp mem with rfl | h
  · exact ⟨entry,only,q,List.mem_cons_self,tag⟩
  obtain ⟨root,ops,r,hit,req⟩ := tail _ h
  exact ⟨root,ops,r,List.mem_cons_of_mem _ hit,req⟩

theorem journal (e : Entry) (p : Pool n) (epoch : Epoch) (b : Book n)
    (s : State n) (paid : List Nat) (xs : List (Request n)) :
    let y := run e p epoch b s paid xs
    execute s (y.calls.map Call.inv) = y.ledger ∧ Linked e xs y.calls ∧
      Posted e p epoch b s paid xs y.ledger y.paid (log s y.calls) := by
  induction xs generalizing s paid with
  | nil => exact ⟨rfl,by simp [run, Linked],.done⟩
  | cons q xs ih =>
    cases hit : target b paid q.id with
    | none =>
      obtain ⟨ledger,links,posted⟩ := ih s paid
      simp only [run, hit, prepend]
      exact ⟨ledger, cons rfl rfl (by simp) links, .skip (by simp [declined,hit]) posted⟩
    | some pair =>
      obtain ⟨o,i⟩ := pair
      let m := market p epoch b paid o i
      have fact := AuctionJournal.step e m s o.slot q.attempt
      cases ok : settleAt m s o.slot q.attempt with
      | none =>
        rw [ok] at fact
        obtain ⟨ledger,links,posted⟩ := ih s paid
        have no : declined p epoch b s paid q := by
          intro x j other
          rw [hit] at other
          cases other
          exact ok
        unfold m at ok
        simp only [run,hit,ok,prepend,List.map_cons,execute]
        refine ⟨?_,cons rfl rfl (fun _ h => AuctionJournal.onlyTransfer h) links,?_⟩
        · change execute (Ledger.commit q.attempt.auth s (call e m o.slot q.attempt).inv.ops) _ = _
          rw [fact.1]
          exact ledger
        · rw [fact.2]
          exact .skip no posted
      | some pair =>
        obtain ⟨r,t⟩ := pair
        rw [ok] at fact
        obtain ⟨rfl,move,written⟩ := fact
        obtain ⟨ledger,links,posted⟩ := ih t (q.id :: paid)
        unfold m at ok
        simp only [run,hit,ok,prepend,List.map_cons,execute]
        refine ⟨?_,cons rfl rfl (fun _ h => AuctionJournal.onlyTransfer h) links,?_⟩
        · change execute (Ledger.commit q.attempt.auth s (call e m o.slot q.attempt).inv.ops) _ = _
          rw [move]
          exact ledger
        · rw [written]
          exact .pay hit ok posted

/-- Relate each committed row to an actual request, its active owner and
    the precise clearing prefix used at payment. The receipt accounts for
    both asset movements, including a refund if one was due. -/
def Entitled (e : Entry) (p : Pool n) (epoch : Epoch) (b : Book n)
    (final : List Nat) (q : Request n) (row : SignedHistory.Row n) : Prop :=
  ∃ o i prior before after,
    q.id ∈ final ∧ b.lookup q.id = some (o,i) ∧ o.id = q.id ∧ i < 64 ∧
    o.slot.status = 1 ∧ q.attempt.caller = o.owner ∧ o.owner ≠ p.vault ∧
    let m := market p epoch b prior o i
    settleAt m before o.slot q.attempt = some (AuctionJournal.payout m o.slot, after) ∧
    AuctionSettlement.Effects before after p.vault o.owner p.base p.quote epoch o.slot
      m.prefixSlots (AuctionJournal.payout m o.slot) ∧
    row ∈ AuctionJournal.rows e m o.slot q.attempt

structure Reconciled (e : Entry) (p : Pool n) (epoch : Epoch) (b : Book n)
    (initial : State n) (paid : List Nat) (xs : List (Request n))
    (t : State n) (final : List Nat) (rows : List (SignedHistory.Row n)) : Prop where
  trace : History p epoch initial (slots b) t (b.rows.map (current final)) final.length
  unique : final.Nodup
  retained : ∀ id ∈ paid, id ∈ final
  lower : final.length ≤ paid.length + rows.length
  upper : rows.length + 2 * paid.length ≤ 2 * final.length
  recipient : ∀ row ∈ rows, ∃ q ∈ xs, Entitled e p epoch b final q row
  requested : ∀ id ∈ final, id ∉ paid → ∃ q ∈ xs, q.id = id ∧
    ∃ row ∈ rows, Entitled e p epoch b final q row

theorem startHistory :
    History p epoch initial (slots b) initial (b.rows.map (current [])) 0 := by
  have eq : current (n := n) [] = Row.slot := by funext o; simp [current]
  rw [eq]
  exact .init

theorem advance {q : Request n} {next : State n}
    (book : AuctionBook.Reachable p c origin b initial)
    (prior : History p epoch initial (slots b) s (b.rows.map (current paid)) paid.length)
    (hit : target b paid q.id = some (o,i))
    (ok : settleAt (market p epoch b paid o i) s o.slot q.attempt =
      some (AuctionJournal.payout (market p epoch b paid o i) o.slot, next)) :
    History p epoch initial (slots b) next (b.rows.map (current (q.id :: paid)))
      (q.id :: paid).length := by
  obtain ⟨_,_,pos,_,before,after⟩ := position book hit
  have status := (AuctionSettlement.settlement pos p.distinct ok).2.2.2.2.1
  rw [before] at prior
  rw [after]
  have moved := History.pay prior ok
  rw [status] at moved
  exact moved

/-- ID selection uses the lookup from a reachable pre-close book
    here. The close and price assumptions enter the reserve theorem. -/
theorem reconcile {rows : List (SignedHistory.Row n)}
    (book : AuctionBook.Reachable p c origin b initial)
    (journal : Posted e p epoch b s paid xs t final rows)
    (prior : History p epoch initial (slots b) s (b.rows.map (current paid)) paid.length)
    (distinct : paid.Nodup) :
    Reconciled e p epoch b initial paid xs t final rows := by
  induction journal with
  | done =>
    exact ⟨prior,distinct,fun _ h => h,by simp,by simp,by simp,fun _ h bad => (bad h).elim⟩
  | skip _ _ ih =>
    have ok := ih prior distinct
    refine ⟨ok.trace,ok.unique,ok.retained,ok.lower,ok.upper,?_,?_⟩
    · intro row mem
      obtain ⟨q,hit,proof⟩ := ok.recipient row mem
      exact ⟨q,List.mem_cons_of_mem _ hit,proof⟩
    · intro id seen new
      obtain ⟨q,hit,proof⟩ := ok.requested id seen new
      exact ⟨q,List.mem_cons_of_mem _ hit,proof⟩
  | @pay s t paid final xs q o i next rows hit ok _ ih =>
    obtain ⟨key,cap,pos,_,_⟩ := position book hit
    obtain ⟨lookup,active,fresh⟩ := selected hit
    obtain ⟨_,owner,vault,_,_,effects,_⟩ :=
      AuctionSettlement.settlement pos p.distinct ok
    have advanced := advance book prior hit ok
    have tail := ih advanced (List.nodup_cons.mpr ⟨fresh,distinct⟩)
    let m := market p epoch b paid o i
    let block := AuctionJournal.rows e m o.slot q.attempt
    have count := AuctionJournal.count e m q.attempt pos
    change block.length ∈ [1, 2] at count
    simp only [List.mem_cons, List.not_mem_nil, or_false] at count
    have new := tail.retained q.id List.mem_cons_self
    have entitled (row) (seen : row ∈ block) : Entitled e p epoch b final q row :=
      ⟨o,i,paid,s,next,new,lookup,key,cap,active,owner.symm,vault.symm,ok,effects,seen⟩
    refine ⟨tail.trace,tail.unique,fun id h => tail.retained id (List.mem_cons_of_mem _ h),
      ?_,?_,?_,?_⟩
    · have lower := tail.lower
      change final.length ≤ paid.length + (block ++ rows).length
      rw [List.length_append]
      simp only [List.length_cons] at lower
      omega
    · have upper := tail.upper
      change (block ++ rows).length + 2 * paid.length ≤ 2 * final.length
      rw [List.length_append]
      simp only [List.length_cons] at upper
      omega
    · intro row mem
      rcases List.mem_append.mp mem with now | later
      · exact ⟨q,List.mem_cons_self,entitled row now⟩
      obtain ⟨a,ha,proof⟩ := tail.recipient row later
      exact ⟨a,List.mem_cons_of_mem _ ha,proof⟩
    · intro id seen first
      by_cases same : id = q.id
      · have existsRow : ∃ row, row ∈ block := List.exists_mem_of_ne_nil block
          (by intro empty; simp [empty] at count)
        obtain ⟨row,here⟩ := existsRow
        exact ⟨q,List.mem_cons_self,same.symm,row,List.mem_append.mpr (.inl here),entitled row here⟩
      · obtain ⟨a,mem,eq,row,later,proof⟩ := tail.requested id seen (by simp [same,first])
        exact ⟨a,List.mem_cons_of_mem _ mem,eq,row,List.mem_append.mpr (.inr later),proof⟩

def Protected (p : Pool n) (initial t : State n) : Prop :=
  AuctionSettlement.Frame initial t p.base p.quote ∧
    ∀ asset user, user ≠ p.vault → initial.balance asset user ≤ t.balance asset user

private theorem receives {owner : Fin n} {asset : Ledger.Asset} {amount : Nat}
    (payment : AuctionSettlement.Paid s t p.vault owner asset amount) (user : Fin n)
    (nonvault : user ≠ p.vault) : s.balance asset user ≤ t.balance asset user := by
  by_cases same : user = owner
  · rw [same,payment.2.1]
    exact Nat.le_add_right _ _
  rw [payment.2.2 user nonvault same]
  exact Nat.le_refl _

/-- Even with arbitrary attempts, admission policies and interleavings,
    settlement alone cannot reduce any non-vault balance. -/
theorem protectedWallets {rows : List (SignedHistory.Row n)}
    (book : AuctionBook.Reachable p c origin b initial)
    (journal : Posted e p epoch b s paid xs t final rows) : Protected p s t := by
  induction journal with
  | done => exact ⟨⟨fun _ => rfl,fun _ _ _ => rfl⟩,fun _ _ _ => Nat.le_refl _⟩
  | skip _ _ ih => exact ih
  | @pay s t paid final xs q o i next rows hit ok _ ih =>
    have pos := (position book hit).2.2.1
    obtain ⟨_,_,_,_,_,impact,_⟩ := AuctionSettlement.settlement pos p.distinct ok
    obtain ⟨frame,_,payment⟩ := impact
    refine ⟨⟨fun a => (ih.1.1 a).trans (frame.1 a),
      fun a x y => (ih.1.2 a x y).trans (frame.2 a x y)⟩,?_⟩
    intro asset user safe
    apply Nat.le_trans _ (ih.2 asset user safe)
    by_cases base : asset = p.base
    · subst asset
      split at payment
      · exact receives payment.2.2.2.2.1 user safe
      · exact receives payment.2.2.2.2.2 user safe
    by_cases quote : asset = p.quote
    · subst asset
      split at payment
      · exact receives payment.2.2.2.2.2 user safe
      · exact receives payment.2.2.2.2.1 user safe
    rw [frame.2 asset base quote]
    exact Nat.le_refl _

theorem tagged {q : Request n} {row : SignedHistory.Row n}
    (owed : Entitled e p epoch b final q row) :
    row.entry = e ∧ row.tag = q.attempt.tag := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,mem⟩ := owed
  obtain ⟨op,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨rfl,rfl⟩

/-- Bind the host's decoding of a signed order ID to the payload of
    the matching estimated browser call. Other signing events remain
    possible, including a release of the same request outside the UI. -/
def Explains {ctx : SignedCalls.Context} (ch : SignedHistory.Channel ctx)
    (events : List (BrowserSubmission.Event ctx)) (decode : Option String → Option Nat)
    (id : Nat) (e : Entry) (r : CanonicalRequest.Accepted) : Prop :=
  ch.world.exposedKey ch.key ∨ SignedHistory.Collision ch r ∨ BrowserHistory.Elsewhere events r ∨
    ∃ d : BrowserSubmission.Delivery ctx, .browser d ∈ events ∧
      r.val = d.sent.req ∧ d.exchange.selected = ch.account ∧
      decode d.prep.payload = some id ∧
      ∃ sig moduleName, BrowserSubmission.Bound d sig ∧
        ch.resolve d.prep.stable.target.address = some moduleName ∧
        e.name = moduleName ++ "." ++ d.prep.stable.target.entrypoint

private theorem explain {ctx : SignedCalls.Context} {ch : SignedHistory.Channel ctx}
    {events : List (BrowserSubmission.Event ctx)} {decode : Option String → Option Nat}
    {r : CanonicalRequest.Accepted}
    (history : BrowserHistory.Explained ch events e r)
    (arg : decode (ctx.fields r.val.body "payload") = some id) :
    Explains ch events decode id e r := by
  rcases history with exposed | hit | other | ⟨d,mem,req,account,payload,bound⟩
  · exact .inl exposed
  · exact .inr (.inl hit)
  · exact .inr (.inr (.inl other))
  · rw [payload] at arg
    exact .inr (.inr (.inr ⟨d,mem,req,account,arg,bound⟩))

/-- From accepted configuration, deposits, cancellations and close to
    any number of interleaved settlement attempts for the same epoch.
    Only the final signature conclusion assumes routing and a decoder. -/
def Checked (entries : List Entry) : Prop :=
  ∃ e ∈ entries, e.name = AuctionJournal.root ∧
    ∀ {n} {p : Pool n} {c : Config} {origin initial : State n} {b : Book n} {epoch : Epoch}
      {native now time disable}, AuctionBook.Reachable p c origin b initial →
      close c.grid (slots b) native 1 c.deadline now = some ⟨some (epoch,time),disable⟩ →
      ∀ xs : List (Request n),
        let y := run e p epoch b initial [] xs
        let ys := b.rows.map (current y.paid)
        let rows := log initial y.calls
        execute initial (y.calls.map Call.inv) = y.ledger ∧
        Posted e p epoch b initial [] xs y.ledger y.paid rows ∧
        Reconciled e p epoch b initial [] xs y.ledger y.paid rows ∧
        Protected p initial y.ledger ∧
        held p epoch (origin.balance p.base p.vault) (origin.balance p.quote p.vault)
          y.ledger (pending epoch [] ys) ∧
        liveCount ys + y.paid.length = b.active ∧ ys.length ≤ 64 ∧
        (y.paid.length = b.active →
          y.ledger.balance p.base p.vault = origin.balance p.base p.vault ∧
          y.ledger.balance p.quote p.vault = origin.balance p.quote p.vault ∧
          ∀ a ∈ ys, a.status ≠ 1) ∧
        Mapped entries (y.calls.map Call.inv) ∧
        (Ledger.Backed initial → Ledger.Backed y.ledger) ∧
        SignedHistory.Balanced initial y.ledger rows ∧
        ∀ {ctx} (ch : SignedHistory.Channel ctx) (events : List (BrowserSubmission.Event ctx))
            (decode : Option String → Option Nat),
          ch.events = events.map BrowserSubmission.Event.project →
          (∀ q ∈ xs, ∀ r, q.attempt.tag = some r → SignedHistory.Routed ch e r ∧
            decode (ctx.fields r.val.body "payload") = some q.id) →
          BrowserHistory.Loss entries ch events initial y.calls ∧
          ∀ row ∈ rows, AssetTrace.Attributed entries row.entry row.op ∧
            ∃ q ∈ xs, Entitled e p epoch b y.paid q row ∧
              ∀ r, row.tag = some r → Explains ch events decode q.id e r

theorem checked {entries : List Entry} (pass : approved entries)
    (included : AuctionJournal.root ∈ origins entries .transfer) : Checked entries := by
  obtain ⟨e,mem,name,reaches⟩ := (AssetAccess.origins_iff _).mp included
  refine ⟨e,mem,name,?_⟩
  intro n p c origin initial b epoch native now time disable book closed xs
  let y := run e p epoch b initial [] xs
  obtain ⟨runs,linked,posted⟩ := journal e p epoch b initial [] xs
  have evidence := reconcile book posted startHistory (by simp)
  obtain ⟨reserves,count,size⟩ := AuctionBook.settled book closed evidence.trace
  have mapped : Mapped entries (y.calls.map Call.inv) := by
    intro inv hit
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hit
    obtain ⟨root,ops,_⟩ := linked x hx
    rw [root]
    exact ⟨mem,fun op h => by rw [ops op h]; exact reaches⟩
  refine ⟨runs,posted,evidence,protectedWallets book posted,reserves,count,size,?_,mapped,?_,?_,?_⟩
  · intro full
    have trace := evidence.trace
    rw [full] at trace
    exact AuctionBook.finished book closed trace
  · intro backed
    rw [← runs]
    exact AssetTrace.backed backed _
  · rw [← runs]
    exact SignedHistory.balances initial _
  · intro ctx ch events decode complete routes
    have tags : SignedHistory.Tagged ch y.calls := by
      intro x hit r tag
      obtain ⟨root,_,q,mem,eq⟩ := linked x hit
      rw [root]
      exact (routes q mem r (eq.symm.trans tag)).1
    obtain ⟨loss,records⟩ := BrowserHistory.checked pass ch events initial y.calls complete mapped tags
    refine ⟨loss,?_⟩
    intro row seen
    obtain ⟨allowed,proof⟩ := records row seen
    obtain ⟨q,hit,owed⟩ := evidence.recipient row seen
    obtain ⟨root,same⟩ := tagged owed
    refine ⟨allowed,q,hit,owed,?_⟩
    intro r tag
    rw [root] at proof
    exact explain (proof r tag) (routes q hit r (same.symm.trans tag)).2

end SoraSwap.AuctionEpoch
