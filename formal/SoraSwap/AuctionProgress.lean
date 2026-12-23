/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AuctionEpoch

/-!
Progress within a closed epoch. Assume a request occurs and the host grants
the owner's positive payouts in both assets. Derive affordability, ledger
admission and payment from the reachable book and the closed reserves.
-/
namespace SoraSwap.AuctionProgress

open AuctionBook.Projection (Book Config Row slots)
open AuctionClose (Pool History due)
open AuctionClose.Projection (close)
open AuctionSettlement (Slot Epoch)
open AuctionSettlement.Projection (leg transfers receipt fill unit)
open AuctionJournal (call settleAt)
open AuctionEpoch (Request Posted current target market run position)
open Ledger (State Asset Admit)
open AssetAccess (Entry)

variable {n : Nat} {e : Entry} {p : Pool n} {epoch : Epoch} {b : Book n}
  {c : Config} {origin initial s t : State n} {paidIds final : List Nat}
  {xs : List (Request n)} {o : Row n} {i : Nat} {q : Request n}
  {native disable : Bool} {now time : Nat}

def Grants (p : Pool n) (q : Request n) : Prop :=
  ∀ s asset amount, asset = p.base ∨ asset = p.quote → 0 < amount →
    q.attempt.auth s ⟨asset, .transfer p.vault q.attempt.caller amount⟩ = true

/-- An asset whose definition is absent cannot account for any part
    of the vault balance added during this epoch. -/
def Unlisted (p : Pool n) (origin s : State n) : Prop :=
  ∀ a, s.policy a = .absent → s.balance a p.vault = origin.balance a p.vault

private theorem transfer {a : Asset} {x y : Fin n} {z : Nat} {auth : Admit n}
    (prev : Unlisted p origin s)
    (ok : Ledger.step auth s ⟨a,.transfer x y z⟩ = some t) : Unlisted p origin t := by
  intro asset missing
  by_cases same : asset = a
  · subst asset
    rw [Ledger.transfer_policy ok] at missing
    simp [Ledger.step,Ledger.allowed,missing] at ok
  · obtain ⟨policy,_,balance⟩ := Ledger.frame ok asset same
    rw [balance]
    exact prev asset (policy.symm.trans missing)

open AuctionBook.Projection (move write release cancelled)

private theorem moved {g : AuctionClose.Projection.Grid} {x y : Fin n} {o : Slot}
    {auth : Admit n} (prev : Unlisted p origin s) (ok : move p g auth s x y o = some t) :
    Unlisted p origin t := by
  by_cases pos : 0 < o.amount
  · simp only [move,ite_eq_left pos] at ok
    by_cases diff : x ≠ y
    · rw [ite_eq_left diff] at ok
      exact transfer prev ok
    · simp [diff] at ok
  · simp only [move,ite_eq_right pos,Option.some.injEq] at ok
    rw [← ok]
    exact prev

/-- Successful funding also establishes owner separation. The lookup
    retains the original owner on cancellation and slot reuse. -/
theorem deposits (book : AuctionBook.Reachable p c origin b s) :
    Unlisted p origin s ∧ ∀ id x j, b.lookup id = some (x,j) → p.vault ≠ x.owner := by
  induction book with
  | openEpoch ok =>
    unfold AuctionBook.Projection.configure at ok
    split at ok
    · cases ok
      exact ⟨fun _ _ => rfl, by simp⟩
    · contradiction
  | @place old new s t auth caller pause now id side amount limit prior ok ih =>
    unfold AuctionBook.Projection.submit at ok
    split at ok
    · rename_i gate
      obtain ⟨u,accepted,eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      have away := (AuctionBook.moved gate.2.2.1 rfl accepted).1
      refine ⟨moved ih.1 accepted,?_⟩
      intro key x j found
      by_cases same : key = id
      · subst key
        unfold AuctionBook.Projection.insert at found
        split at found <;> simp [write] at found <;> rw [← found.1] <;> exact away.symm
      · exact ih.2 key x j (by unfold AuctionBook.Projection.insert at found; split at found <;> simpa [write,same] using found)
    · contradiction
  | @revoke old new s t auth caller now id prior ok ih =>
    unfold AuctionBook.Projection.cancel at ok
    cases lookup : old.lookup id with
    | none => simp [lookup] at ok
    | some pair =>
      obtain ⟨o,i⟩ := pair
      simp only [lookup, bind, Option.bind] at ok
      split at ok
      · obtain ⟨u,accepted,eq⟩ := Option.map_eq_some_iff.mp ok
        cases eq
        refine ⟨moved ih.1 accepted,?_⟩
        intro key x j found
        by_cases same : key = o.id
        · simp [release,write,cancelled,same] at found
          rw [← found.1]
          exact ih.2 id o i lookup
        · exact ih.2 key x j (by simpa [release,write,cancelled,same] using found)
      · contradiction

private theorem preserved {auth : Admit n} {ops : List (Ledger.Op n)} (prev : Unlisted p origin s)
    (moves : ∀ op ∈ ops, AssetTrace.kind op.action = .transfer)
    (ok : Ledger.run auth s ops = some t) : Unlisted p origin t := by
  induction ops generalizing s with
  | nil => cases ok; exact prev
  | cons op ops ih =>
    obtain ⟨u,hit,rest⟩ := Option.bind_eq_some_iff.mp ok
    refine ih ?_ (fun x h => moves x (List.mem_cons_of_mem _ h)) rest
    have kind := moves op List.mem_cons_self
    obtain ⟨asset,action⟩ := op
    cases action <;> first | exact transfer prev hit | contradiction

private theorem committed {auth : Admit n} {ops : List (Ledger.Op n)} (prev : Unlisted p origin s)
    (moves : ∀ op ∈ ops, AssetTrace.kind op.action = .transfer) :
    Unlisted p origin (Ledger.commit auth s ops) := by
  unfold Ledger.commit
  cases ok : Ledger.run auth s ops with
  | none => exact prev
  | some _ => exact preserved prev moves ok

private theorem funded {a b : Asset} {x y : Nat}
    (different : a ≠ b) (assets : (a = p.base ∨ a = p.quote) ∧ (b = p.base ∨ b = p.quote))
    (aLive : 0 < x → s.policy a ≠ .absent) (bLive : 0 < y → s.policy b ≠ .absent)
    (left : x ≤ s.balance a p.vault) (right : y ≤ s.balance b p.vault)
    (grant : Grants p q) :
    ∃ t, Ledger.run q.attempt.auth s (leg p.vault q.attempt.caller a x ++
      leg p.vault q.attempt.caller b y) = some t := by
  have one (u : State n) (asset amount) (pair : asset = p.base ∨ asset = p.quote)
      (live : u.policy asset ≠ .absent) (enough : amount ≤ u.balance asset p.vault)
      (pos : amount > 0) :
      ∃ t, Ledger.step q.attempt.auth u
        ⟨asset,.transfer p.vault q.attempt.caller amount⟩ = some t := by
    simp [Ledger.step,Ledger.allowed,live,pos,enough,grant u asset amount pair pos]
  have second (u : State n) (live : 0 < y → u.policy b ≠ .absent) (enough : y ≤ u.balance b p.vault) :
      ∃ t, Ledger.run q.attempt.auth u (leg p.vault q.attempt.caller b y) = some t := by
    by_cases pos : y > 0
    · obtain ⟨t,step⟩ := one u b y assets.2 (live pos) enough pos
      exact ⟨t,by simp [leg,pos,Ledger.run,step]⟩
    · exact ⟨u,by simp [leg,pos,Ledger.run]⟩
  by_cases pos : x > 0
  · obtain ⟨u,step⟩ := one s a x assets.1 (aLive pos) left pos
    obtain ⟨eq,_,bal⟩ := Ledger.frame step b different.symm
    obtain ⟨t,later⟩ := second u (by rwa [eq]) (by rwa [bal])
    refine ⟨t,?_⟩
    rw [leg,ite_eq_left pos,List.singleton_append,Ledger.run,step]
    exact later
  · rw [leg,ite_eq_right pos,List.nil_append]
    exact second s bLive right

private theorem succeeds
    (book : AuctionBook.Reachable p c origin b initial)
    (closed : close c.grid (slots b) native 1 c.deadline now = some ⟨some (epoch,time),disable⟩)
    (prior : History p epoch initial (slots b) s (b.rows.map (current paidIds)) paidIds.length)
    (priorAssets : Unlisted p origin s)
    (hit : target b paidIds q.id = some (o,i))
    (owner : q.attempt.caller = o.owner) (away : p.vault ≠ q.attempt.caller)
    (grant : Grants p q) :
    settleAt (market p epoch b paidIds o i) s o.slot q.attempt ≠ none := by
  obtain ⟨_,active,_⟩ := AuctionEpoch.selected hit
  obtain ⟨_,_,_,right,before,_⟩ := position book hit
  rw [before] at prior
  have legal := (AuctionBook.safe book).grid
  have ready := AuctionBook.ready book
  have start := AuctionBook.funded book closed
  obtain ⟨baseFunds,quoteFunds⟩ := AuctionClose.covered legal ready closed start prior
  let pre := (b.rows.take i).map (current paidIds)
  have bx : (due epoch pre o.slot).1 * unit epoch.baseScale ≤ s.balance p.base p.vault :=
    Nat.le_trans (Nat.le_add_left _ _) baseFunds
  have qx : (due epoch pre o.slot).2 * unit epoch.quoteScale ≤ s.balance p.quote p.vault :=
    Nat.le_trans (Nat.le_add_left _ _) quoteFunds
  have live {a : Asset} {amount : Nat}
      (balance : origin.balance a p.vault + amount ≤ s.balance a p.vault) :
      0 < amount → s.policy a ≠ .absent := by
    intro positive missing
    rw [priorAssets a missing] at balance
    omega
  have base := live baseFunds
  have quote := live quoteFunds
  have terms : epoch.status = 2 ∧ AuctionSettlement.Bounded epoch := by
    rw [(AuctionClose.writes.mp closed).2.2.1]
    have opt := AuctionClose.optimal (xs := slots b) legal
    exact ⟨opt.1,opt.2.1⟩
  have affordable := AuctionSettlement.affordable epoch o.slot pre terms.2
  have ok : ∃ t, Ledger.run q.attempt.auth s
      (transfers epoch o.slot (receipt o.slot (fill epoch o.slot pre))
        p.vault q.attempt.caller p.base p.quote) = some t := by
    cases bid : o.slot.bid
    · simp [due,active,bid,transfers,receipt,pre] at bx qx base quote ⊢
      exact funded p.distinct.symm ⟨.inr rfl,.inl rfl⟩ quote base qx bx grant
    · simp [due,active,bid,transfers,receipt,pre] at bx qx base quote ⊢
      exact funded p.distinct ⟨.inl rfl,.inr rfl⟩ base quote bx qx grant
  obtain ⟨t,ran⟩ := ok
  unfold pre at affordable ran
  have guard := And.intro terms.1 (And.intro owner.symm (And.intro active affordable))
  simp only [settleAt,market,AuctionSettlement.Projection.settle,ite_eq_left guard,
    ite_eq_left (Or.inl away),ran,Option.map_some,ne_eq,reduceCtorEq,not_false_eq_true]

private theorem progress {rows : List (SignedHistory.Row n)}
    (book : AuctionBook.Reachable p c origin b initial)
    (closed : close c.grid (slots b) native 1 c.deadline now = some ⟨some (epoch,time),disable⟩)
    (journal : Posted e p epoch b s paidIds xs t final rows)
    (prior : History p epoch initial (slots b) s (b.rows.map (current paidIds)) paidIds.length)
    (nodup : paidIds.Nodup)
    (priorAssets : Unlisted p origin s)
    (hit : q ∈ xs) (lookup : b.lookup q.id = some (o,i)) (active : o.slot.status = 1)
    (owner : q.attempt.caller = o.owner) (away : p.vault ≠ q.attempt.caller)
    (grant : Grants p q) : q.id ∈ final := by
  induction journal with
  | done => contradiction
  | @skip s t paid final xs a rows no later ih =>
    rcases List.mem_cons.mp hit with rfl | rest
    · by_cases old : q.id ∈ paid
      · exact (AuctionEpoch.reconcile book later prior nodup).retained q.id old
      have yes : target b paid q.id = some (o,i) := by simp [target,lookup,active,old]
      exact False.elim (succeeds book closed prior priorAssets yes owner away grant (no o i yes))
    · exact ih prior nodup priorAssets rest
  | @pay s t paid final xs a row idx next rows found ok later ih =>
    obtain ⟨_,_,fresh⟩ := AuctionEpoch.selected found
    have unique := List.nodup_cons.mpr ⟨fresh,nodup⟩
    have advanced := AuctionEpoch.advance book prior found ok
    rcases List.mem_cons.mp hit with head | rest
    · subst q
      exact (AuctionEpoch.reconcile book later advanced unique).retained a.id List.mem_cons_self
    · let m := market p epoch b paid row idx
      have fact := AuctionJournal.step e m s row.slot a.attempt
      rw [ok] at fact
      have nextAssets : Unlisted p origin next := by
        rw [← fact.2.1]
        exact committed priorAssets (fun _ h => AuctionJournal.onlyTransfer h)
      exact ih advanced unique nextAssets rest

/-- The owner may be preceded or followed by any requests for any IDs.
    If this request reaches the model, either this attempt or an earlier
    successful request for the same ID pays the owner. -/
theorem paid (e : Entry) (book : AuctionBook.Reachable p c origin b initial)
    (closed : close c.grid (slots b) native 1 c.deadline now = some ⟨some (epoch,time),disable⟩)
    (hit : q ∈ xs) (lookup : b.lookup q.id = some (o,i)) (active : o.slot.status = 1)
    (owner : q.attempt.caller = o.owner)
    (grant : Grants p q) : q.id ∈ (run e p epoch b initial [] xs).paid := by
  obtain ⟨registered,separate⟩ := deposits book
  have away : p.vault ≠ q.attempt.caller := by rw [owner]; exact separate _ _ _ lookup
  exact progress book closed (AuctionEpoch.journal e p epoch b initial [] xs).2.2 AuctionEpoch.startHistory
    (by simp) registered hit lookup active owner away grant

def Serviced (p : Pool n) (b : Book n) (xs : List (Request n)) : Prop :=
  ∀ o ∈ b.rows, o.slot.status = 1 → ∃ q ∈ xs, q.id = o.id ∧
    q.attempt.caller = o.owner ∧ Grants p q

/-- There is no premise about how many requests succeed. A permitted
    owner request for each active ID suffices, in any order and with
    arbitrary additional requests, to recover the opening reserves. -/
theorem complete (e : Entry) (book : AuctionBook.Reachable p c origin b initial)
    (closed : close c.grid (slots b) native 1 c.deadline now = some ⟨some (epoch,time),disable⟩)
    (serviced : Serviced p b xs) :
    let y := run e p epoch b initial [] xs
    y.paid.Nodup ∧ y.paid.length = b.active ∧
    y.ledger.balance p.base p.vault = origin.balance p.base p.vault ∧
    y.ledger.balance p.quote p.vault = origin.balance p.quote p.vault ∧
    ∀ a ∈ b.rows.map (current y.paid), a.status ≠ 1 := by
  let y := run e p epoch b initial [] xs
  have posted := (AuctionEpoch.journal e p epoch b initial [] xs).2.2
  have ok := AuctionEpoch.reconcile book posted AuctionEpoch.startHistory (by simp)
  have done : AuctionClose.liveCount (b.rows.map (current y.paid)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro slot seen active
    obtain ⟨o,mem,rfl⟩ := List.mem_map.mp seen
    by_cases settled : o.id ∈ y.paid
    · simp [current,settled] at active
    have live : o.slot.status = 1 := by simpa [current,settled] using active
    obtain ⟨q,hit,key,owner,grant⟩ := serviced o mem live
    obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp mem
    have lookup : b.lookup q.id = some (o,i) := by
      rw [key]
      exact ((AuctionBook.safe book).layout.forward i o atI).1
    exact settled (key ▸ paid e book closed hit lookup live owner grant)
  have count := (AuctionBook.settled book closed ok.trace).2.1
  rw [done,Nat.zero_add] at count
  have trace := ok.trace
  rw [count] at trace
  exact ⟨ok.unique,count,AuctionBook.finished book closed trace⟩

end SoraSwap.AuctionProgress
