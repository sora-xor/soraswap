/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ShoutPosted

/-!
Sufficient full-scale bounds for the options cash book. An opening ledger
has room at its settlement scale. Notionals here are aligned to that scale.
Lifetime premiums and the sum of settled and reserved collateral have
separate budgets because funds can be withdrawn and reused. Each new buy
consumes budget. Closing, including a zero payout, needs no new budget.
-/
namespace SoraSwap.OptionsScale

open OptionsCustody OptionsCustody.Projection
open LedgerScale (AtScale Safe atScale atScale_iff tick limit checked)
open Outperformance.Projection (Fits)
set_option exponentiation.threshold 512

variable {n m p : Nat} {sc : Ledger.Asset → Nat} {c : Config n} {s v : Factory n m p}
  {auth : Ledger.Admit n} {who : Fin n} {i : Call (n := n) m p} {leg : Leg n m p}
  {k : Fin p} {pos : Ticket n m} {desired : Nat}

/-- A position can outlive its lock. Keep bounds on its original notional
    and premium, and on the payment recorded at close. -/
structure Entry (d : Nat) (x : Ticket n m) : Prop where
  notional : AtScale d x.notional
  premium : AtScale d x.premium
  locked : AtScale d x.locked
  paid : AtScale d x.paid
  covers : x.closed = false → x.notional ≤ x.locked

structure Grid (sc : Ledger.Asset → Nat) (c : Config n) (b : Book n m p) : Prop where
  seats : ∀ j, tick sc c.asset ∣ (b.seats j).free ∧ tick sc c.asset ∣ (b.seats j).notional
  positions : ∀ k x, b.positions k = some x → Entry (sc c.asset) x
  free : tick sc c.asset ∣ b.free
  reserved : tick sc c.asset ∣ b.reserved
  settled : tick sc c.asset ∣ b.settled
  premiums : tick sc c.asset ∣ b.premiums
  collateral : b.settled + b.reserved < limit sc c.asset
  income : b.premiums < limit sc c.asset

structure Ready (sc : Ledger.Asset → Nat) (c : Config n) (s : Factory n m p) : Prop where
  sound : Sound c s
  ledger : Safe sc s.ledger
  grid : Grid sc c s.book

def Inputs (sc : Ledger.Asset → Nat) (c : Config n) (b : Book n m p) :
    Call (n := n) m p → Prop
  | .fund _ q | .withdraw _ q | .surplus _ q | .close _ q => tick sc c.asset ∣ q
  | .refund .. => True
  | .buy _ _ q premium lock =>
    tick sc c.asset ∣ q ∧ tick sc c.asset ∣ premium ∧ tick sc c.asset ∣ lock ∧
    b.premiums + premium < limit sc c.asset ∧ b.settled + b.reserved + lock < limit sc c.asset

theorem start {l : Ledger.State n} (safe : Safe sc l) (c : Config n) (m p : Nat) :
    Ready sc c (empty l m p) := by
  have pos : 0 < limit sc c.asset := Nat.lt_of_le_of_lt (Nat.zero_le _) (safe.capacity _)
  refine ⟨started c m p safe.backed,safe,?_⟩
  constructor <;> simp [empty,pos]

private theorem bounded {r : Nat} (f g : Fin r → Nat) (le : ∀ i, f i ≤ g i) :
    total f ≤ total g := by
  unfold total
  generalize List.finRange r = xs
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih => exact Nat.add_le_add (le i) ih

private theorem member {r : Nat} (f : Fin r → Nat) (i : Fin r) : f i ≤ total f := by
  have inside : f i ∈ (List.finRange r).map f := List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
  obtain ⟨l,r,split⟩ := List.append_of_mem inside
  rw [total,split,List.sum_append,List.sum_cons]
  omega

/-- Both debits and credits can move between series. A series' entire open
    interest is bounded by the sum of all remaining locks. -/
theorem stored (h : Ready sc c s) :
    AtScale (sc c.asset) s.book.free ∧ AtScale (sc c.asset) s.book.reserved ∧
    AtScale (sc c.asset) s.book.settled ∧ AtScale (sc c.asset) s.book.premiums ∧
    (∀ j, AtScale (sc c.asset) (s.book.seats j).free ∧
      AtScale (sc c.asset) (s.book.seats j).notional) ∧
    ∀ a, AtScale (sc a) (s.ledger.supply a) ∧ ∀ u, AtScale (sc a) (s.ledger.balance a u) := by
  have digits := h.ledger.digits c.asset
  have bound := Nat.lt_of_le_of_lt (LedgerScale.balance_bound h.sound.ledger c.asset c.factory)
    (h.ledger.capacity c.asset)
  have backing := h.sound.backing
  have capacity := h.grid.collateral
  refine ⟨atScale digits h.grid.free (by omega),atScale digits h.grid.reserved (by omega),
    atScale digits h.grid.settled (by omega),atScale digits h.grid.premiums h.grid.income,
    fun j => ⟨atScale digits (h.grid.seats j).1 ?_,atScale digits (h.grid.seats j).2 ?_⟩,
    h.ledger.stored⟩
  · have le := member (fun i => (s.book.seats i).free) j
    rw [h.sound.exact.free] at le
    omega
  · rw [← h.sound.exact.openSum j]
    apply Nat.lt_of_le_of_lt _ (show s.book.reserved < limit sc c.asset by omega)
    rw [← h.sound.exact.reserved]
    apply bounded
    intro key
    cases e : s.book.positions key with
    | none => exact Nat.le_refl _
    | some x =>
      simp only [value,Option.map_some,Option.getD_some,openAt]
      split
      · rename_i openTicket
        exact (h.grid.positions key x e).covers openTicket.2
      · exact Nat.zero_le _

private theorem alignedMin {a b d : Nat} (l : d ∣ a) (r : d ∣ b) : d ∣ min a b := by
  rcases Nat.le_total a b with le | le
  · rwa [Nat.min_eq_left le]
  · rwa [Nat.min_eq_right le]

private theorem seatUpdate {d : Nat} {f : Fin m → Seat n} {i : Fin m} {y : Seat n}
    (old : ∀ j, d ∣ (f j).free ∧ d ∣ (f j).notional)
    (cash : d ∣ y.free) (interest : d ∣ y.notional) :
    ∀ j, d ∣ (put f i y j).free ∧ d ∣ (put f i y j).notional := by
  intro j
  unfold put
  split
  · exact ⟨cash,interest⟩
  · exact old j

private theorem ticketUpdate {d : Nat} {f : Fin p → Option (Ticket n m)} {k : Fin p} {y : Ticket n m}
    (old : ∀ j x, f j = some x → Entry d x) (entry : Entry d y) :
    ∀ j x, put f k (some y) j = some x → Entry d x := by
  intro j x found
  unfold put at found
  split at found
  · cases found
    exact entry
  · exact old j x found

theorem prepared (h : Ready sc c s) (args : Inputs sc c s.book i)
    (ok : prepare c s who i = some leg) :
    tick sc c.asset ∣ leg.amount ∧ Grid sc c leg.next := by
  have g := h.grid
  have digits := h.ledger.digits c.asset
  have zero : AtScale (sc c.asset) 0 :=
    atScale digits (Nat.dvd_zero _) (Nat.lt_of_le_of_lt (Nat.zero_le _) (h.ledger.capacity _))
  cases i <;> simp only [prepare,Inputs] at ok args
  case fund j q =>
    split at ok
    · cases ok
      exact ⟨args,seatUpdate g.seats (Nat.dvd_add (g.seats j).1 args) (g.seats j).2,
        g.positions,Nat.dvd_add g.free args,g.reserved,g.settled,g.premiums,g.collateral,g.income⟩
    · contradiction
  case withdraw j q =>
    split at ok
    · cases ok
      refine ⟨args,seatUpdate g.seats ?_ ?_,g.positions,Nat.dvd_sub g.free args,
        g.reserved,g.settled,g.premiums,g.collateral,g.income⟩
      · rw [(idle_fields _).1]; exact Nat.dvd_sub (g.seats j).1 args
      · rw [(idle_fields _).2.1]; exact (g.seats j).2
    · contradiction
  case refund j sync =>
    split at ok
    · cases ok
      exact ⟨(g.seats j).1,seatUpdate g.seats (Nat.dvd_zero _) (g.seats j).2,g.positions,
        Nat.dvd_sub g.free (g.seats j).1,g.reserved,g.settled,g.premiums,g.collateral,g.income⟩
    · contradiction
  case buy j key q premium lock =>
    split at ok
    · rename_i guards
      cases ok
      obtain ⟨amount,fee,deposit,income,cap⟩ := args
      have covers := guards.2.2.2.1
      refine ⟨fee,seatUpdate g.seats (Nat.dvd_add (Nat.dvd_sub (g.seats j).1 deposit) fee)
        (Nat.dvd_add (g.seats j).2 amount),ticketUpdate g.positions ?_,
        Nat.dvd_add (Nat.dvd_sub g.free deposit) fee,Nat.dvd_add g.reserved deposit,
        g.settled,Nat.dvd_add g.premiums fee,?_,income⟩
      · exact ⟨atScale digits amount (by dsimp only; omega),atScale digits fee (by dsimp only; omega),
          atScale digits deposit (by dsimp only; omega),zero,fun _ => covers⟩
      · exact (Nat.add_assoc _ _ _) ▸ cap
    · contradiction
  case close key q =>
    obtain ⟨x,seen,rest⟩ := Option.bind_eq_some_iff.mp ok
    split at rest
    · rename_i guards
      cases rest
      have e := g.positions key x seen
      have lock := (atScale_iff digits).mp e.locked
      have paid := alignedMin args lock.1
      have release := Nat.dvd_sub lock.1 paid
      have small := Nat.min_le_right q x.locked
      refine ⟨paid,seatUpdate g.seats ?_ ?_,ticketUpdate g.positions ?_,
        Nat.dvd_add g.free release,Nat.dvd_sub g.reserved lock.1,Nat.dvd_add g.settled paid,
        g.premiums,?_,g.income⟩
      · rw [(idle_fields _).1]; exact Nat.dvd_add (g.seats x.series).1 release
      · rw [(idle_fields _).2.1]
        exact Nat.dvd_sub (g.seats x.series).2 ((atScale_iff digits).mp e.notional).1
      · exact ⟨e.notional,e.premium,zero,atScale digits paid (Nat.lt_of_le_of_lt small lock.2),
          by simp⟩
      · have cap := g.collateral
        have le := guards.2.1
        dsimp only
        omega
    · contradiction
  case surplus dst q =>
    split at ok
    · cases ok
      exact ⟨args,g⟩
    · contradiction

private theorem move {l out : Ledger.State n} {asset : Ledger.Asset} {fromAccount toAccount : Fin n}
    {q : Nat} (safe : Safe sc l) (aligned : tick sc asset ∣ q)
    (ok : Ledger.step auth l ⟨asset,.transfer fromAccount toAccount q⟩ = some out) :
    Safe sc out ∧ AtScale (sc asset) q ∧
    Ledger.step (checked sc auth) l ⟨asset,.transfer fromAccount toAccount q⟩ = some out := by
  let op : Ledger.Op n := ⟨asset,.transfer fromAccount toAccount q⟩
  have room : LedgerScale.Budget sc l [op] := by
    constructor
    · intro o mem
      cases List.mem_singleton.mp mem
      exact aligned
    · intro a
      simpa [LedgerScale.gross,op,Ledger.issued] using safe.capacity a
  have next := (LedgerScale.batch safe room (auth := auth)
    (show Ledger.run auth l [op] = some out by simp [Ledger.run,op,ok])).1
  have size := LedgerScale.op_fits safe room ok
  exact ⟨next,size,(LedgerScale.checked_step safe).mpr ⟨ok,size,next⟩⟩

private theorem payScale {l out : Ledger.State n} (safe : Safe sc l)
    (aligned : tick sc c.asset ∣ leg.amount) (ok : pay c auth l leg = some out) :
    Safe sc out ∧ AtScale (sc c.asset) leg.amount ∧ pay c (checked sc auth) l leg = some out := by
  unfold pay at ok ⊢
  split
  · rename_i zero
    rw [ite_eq_left zero] at ok
    cases ok
    exact ⟨safe,atScale (safe.digits _) aligned
      (by rw [zero]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) (safe.capacity _)),rfl⟩
  · rename_i positive
    rw [ite_eq_right positive] at ok
    split
    · rename_i self
      rw [ite_eq_left self] at ok
      contradiction
    · rename_i apart
      rw [ite_eq_right apart] at ok
      split
      · rename_i incoming
        rw [ite_eq_left incoming] at ok
        exact move safe aligned ok
      · rename_i outgoing
        rw [ite_eq_right outgoing] at ok
        exact move safe aligned ok

theorem accepted (h : Ready sc c s) (args : Inputs sc c s.book i)
    (ok : execute c auth s who i = some v) :
    Ready sc c v ∧ execute c (checked sc auth) s who i = some v ∧
    ∃ u, prepare c s who i = some u ∧ AtScale (sc c.asset) u.amount := by
  obtain ⟨u,plan,done,book⟩ := unpack ok
  obtain ⟨aligned,grid⟩ := prepared h args plan
  obtain ⟨safe,amount,paid⟩ := payScale h.ledger aligned done
  refine ⟨⟨(preserves h.sound ok).1,safe,book.symm ▸ grid⟩,?_,u,plan,amount⟩
  simp only [execute,plan,Option.bind_some,paid,Option.map_some,← book]

/-- Adding the full-scale ledger checks cannot turn any rejection into
    a success. Under these budgets it cannot reject a successful call either. -/
theorem same (h : Ready sc c s) (args : Inputs sc c s.book i) :
    execute c (checked sc auth) s who i = execute c auth s who i := by
  cases result : execute c auth s who i with
  | some next => exact (accepted h args result).2.1
  | none =>
    cases checkedResult : execute c (checked sc auth) s who i with
    | none => rfl
    | some next =>
      obtain ⟨u,plan,done,_⟩ := unpack checkedResult
      have original : pay c auth s.ledger u = some next.ledger := by
        unfold pay at done ⊢
        split at done <;> rename_i z
        · rw [ite_eq_left z]; exact done
        rw [ite_eq_right z]
        split at done <;> rename_i self
        · contradiction
        rw [ite_eq_right self]
        split at done <;> rename_i incoming
        · rw [ite_eq_left incoming]
          exact ((LedgerScale.checked_step h.ledger).mp done).1
        · rw [ite_eq_right incoming]
          exact ((LedgerScale.checked_step h.ledger).mp done).1
      simp [execute,plan,original] at result

/-- A declined call leaves this state intact. An accepted call has a
    representable payment and the same result under checked admission. -/
inductive History (sc : Ledger.Asset → Nat) (c : Config n) (s : Factory n m p) :
    Factory n m p → Prop where
  | start : History sc c s s
  | next {u : Factory n m p} (prior : History sc c s u) (a : Ledger.Admit n)
      (actor : Fin n) (call : Call (n := n) m p)
      (inputs : Inputs sc c u.book call) :
      History sc c s (applyCall c a u actor call)

theorem preserved (h : Ready sc c s) (history : History sc c s v) : Ready sc c v := by
  induction history with
  | start => exact h
  | @next u _ a actor call inputs ih =>
    unfold applyCall
    cases result : execute c a u actor call with
    | none => exact ih
    | some w => exact (accepted ih inputs result).1

theorem remainder (h : Ready sc c s) (seen : s.book.positions k = some pos)
    (aligned : tick sc c.asset ∣ desired) :
    AtScale (sc c.asset) (min desired pos.locked) ∧
    AtScale (sc c.asset) (pos.locked - min desired pos.locked) := by
  have digits := h.ledger.digits c.asset
  have lock := (atScale_iff digits).mp (h.grid.positions k pos seen).locked
  have paid := alignedMin aligned lock.1
  exact ⟨atScale digits paid (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) lock.2),
    atScale digits (Nat.dvd_sub lock.1 paid) (Nat.lt_of_le_of_lt (Nat.sub_le ..) lock.2)⟩

/-- The writer is debited before the premium is credited. The two
    temporary balances fit at settlement precision. -/
theorem debit {j : Fin m} {lock : Nat} (h : Ready sc c s)
    (aligned : tick sc c.asset ∣ lock) :
    AtScale (sc c.asset) ((s.book.seats j).free - lock) ∧
    AtScale (sc c.asset) (s.book.free - lock) := by
  have digits := h.ledger.digits c.asset
  have size := (stored h).2.2.2.2.1 j
  have lower {x : Nat} (bound : AtScale (sc c.asset) x) : AtScale (sc c.asset) (x - lock) := by
    obtain ⟨dvd,lt⟩ := (atScale_iff digits).mp bound
    exact atScale digits (Nat.dvd_sub dvd aligned) (Nat.lt_of_le_of_lt (Nat.sub_le ..) lt)
  exact ⟨lower size.1,lower (stored h).1⟩

/-- Only caller-supplied amounts need alignment hypotheses. For the
    purchase, both budgets apply after adding the computed amounts. -/
def Request (sc : Ledger.Asset → Nat) (mgr : OptionsPosted.Manager n m p)
    (u : OptionsPosted.State n m p) : OptionsPosted.Action n m p → Prop
  | .fund _ q | .withdraw _ q | .surplus _ q => tick sc mgr.config.asset ∣ q
  | .buy j _ q =>
    let series := (u.rounds j).series
    let b := u.cash.book
    tick sc mgr.config.asset ∣ q ∧
    b.premiums + OptionsPurchase.Projection.premium series q < limit sc mgr.config.asset ∧
    b.settled + b.reserved + OptionsPurchase.Projection.collateral series q < limit sc mgr.config.asset
  | .exercise .. | .sync .. | .close .. => True

theorem selection {mgr : OptionsPosted.Manager n m p} {u : OptionsPosted.State n m p}
    {act : OptionsPosted.Action n m p} {t : AssetIntent.Ticket}
    (sel : OptionsPosted.Selected mgr u t who act i)
    (scale : sc mgr.config.asset = mgr.scale.val) (args : Request sc mgr u act) :
    Inputs sc mgr.config u.cash.book i := by
  cases sel with
  | fund | withdraw | surplus => exact args
  | close | sync => trivial
  | buy found fresh valid allowed =>
    rename_i j k kind q
    have eq : (u.rounds j).series.tick = tick sc mgr.config.asset := by
      rw [tick,scale]; exact valid.2.1
    obtain ⟨aligned,income,room⟩ := args
    refine ⟨aligned,?_,?_,income,room⟩
    · unfold OptionsPurchase.Projection.premium
      rw [← eq]
      dsimp only
      split
      · exact Nat.dvd_add (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)
      · exact Nat.dvd_mul_left ..
    · rw [← eq]
      exact Nat.dvd_mul_left ..
  | exercise seen oracle valid agrees funded choice tested sameAmount =>
    rename_i key route x f msg amount
    let terms := (u.rounds x.series).terms
    have eq : terms.tick = tick sc mgr.config.asset := by
      rw [tick,scale]; exact valid.2.1
    have positive : 0 < terms.tick := by rw [eq]; exact Nat.pow_pos (by decide)
    unfold Inputs
    rw [← eq]
    exact (OptionsExercise.rounded (t := terms) positive _ _ _).2.2

/-- All ten public payment roots use the same checked ledger and leave a
    scaled book, for applied calls satisfying the input budgets. -/
theorem applied {d : PostedHistory.Policy n} {mgr : OptionsPosted.Manager n m p}
    {x : MultiSigner.Call n} {a : AssetPermit.Approval n} {r : OptionsPosted.Route}
    {act : OptionsPosted.Action n m p} {u w : OptionsPosted.State n m p}
    (app : OptionsPosted.Applied d mgr u x w a r who act)
    (h : Ready sc mgr.config u.cash) (scale : sc mgr.config.asset = mgr.scale.val)
    (args : Request sc mgr u act) :
    Ready sc mgr.config w.cash ∧
    Ledger.run (checked sc x.inv.auth) u.ledger x.inv.ops = some w.ledger ∧
    ∃ leg : Leg n m p, AtScale (sc mgr.config.asset) leg.amount ∧
      x.inv.ops = [OptionsPosted.payment mgr.config leg] := by
  obtain ⟨call,sel,ok,leg,plan,posAmt,apart,ops,paid⟩ := app.selected
  have inputs := selection sel scale args
  obtain ⟨_,size,scaled⟩ := payScale h.ledger (prepared h inputs plan).1 paid
  refine ⟨(accepted h inputs ok).1,?_,leg,size,ops⟩
  rw [ops]
  cases dir : leg.incoming <;>
    simp [Ledger.run,OptionsPosted.payment,pay,Nat.ne_of_gt posAmt,apart,dir] at scaled ⊢ <;>
    exact scaled

/-- Reference payment for either product, selected from the actual
    accepted history, with the same scale as the ledger. -/
theorem posted {d : PostedHistory.Policy n} {mgr : OptionsPosted.Manager n m p}
    {x : MultiSigner.Call n} {a : AssetPermit.Approval n} {r : OptionsPosted.Route}
    {path : OptionsExercise.Projection.Route} {u w : OptionsPosted.State n m p}
    (app : OptionsPosted.Applied d mgr u x w a r who (.exercise k path))
    (h : Ready sc mgr.config u.cash) (same : sc mgr.config.asset = mgr.scale.val) :
    Ready sc mgr.config w.cash ∧
    ∃ pos payment, u.cash.book.positions k = some pos ∧
      AtScale (sc mgr.config.asset) payment ∧ AtScale (sc mgr.config.asset) (pos.locked - payment) ∧
      x.inv.ops = [⟨mgr.config.asset,.transfer mgr.config.factory pos.buyer payment⟩] ∧
      Ledger.run (checked sc x.inv.auth) u.ledger x.inv.ops = some w.ledger := by
  obtain ⟨safe,run,_⟩ := applied app h same trivial
  obtain ⟨_,selected,_,leg,plan,_,_,ops,_⟩ := app.selected
  cases selected with
  | @exercise _ _ pos f msg amount seen oracle valid agrees funded choice tested sameAmount =>
    have aligned : Inputs sc mgr.config u.cash.book
        (.close k (OptionsPosted.quoted (u.rounds pos.series) pos f msg)) :=
      selection (.exercise seen oracle valid agrees funded choice tested sameAmount) same trivial
    have both := remainder (desired := OptionsPosted.quoted (u.rounds pos.series) pos f msg)
      h seen aligned
    simp only [prepare,seen,Option.bind_some] at plan
    split at plan
    · cases plan
      exact ⟨safe,pos,_,seen,both.1,both.2,ops,run⟩
    · contradiction

theorem shout {mgr : OptionsPosted.Manager n m p} {u : OptionsPosted.State n m p}
    {t : AssetIntent.Ticket} {path : OptionsExercise.Projection.Route}
    {f : OptionsPosted.Feed n} {msg : OptionsExercise.Projection.Packet}
    (picked : ShoutPosted.Input mgr u t who k path pos f msg)
    (h : Ready sc mgr.config u.cash) (same : sc mgr.config.asset = mgr.scale.val) :
    (OptionsPosted.plan mgr u t who (.exercise k path)).isSome = true ∧
    Fits (ShoutPosted.payout u pos f msg) ∧ Fits (pos.locked - ShoutPosted.payout u pos f msg) := by
  have lock := (h.grid.positions k pos picked.seen).locked
  have small := ((atScale_iff (h.ledger.digits mgr.config.asset)).mp lock).2
  apply ShoutPosted.capacity picked
  have scale : (u.rounds pos.series).terms.tick = tick sc mgr.config.asset := by
    rw [tick,same]
    exact picked.valid.2.1
  rw [scale]
  exact (Nat.div_lt_iff_lt_mul (show 0 < tick sc mgr.config.asset from Nat.pow_pos (by decide))).mpr small

set_option maxRecDepth 8192 in
/-- At scale four even the exact subtraction at close can fail while
    payment is representable. This is a numeric example, independent
    of series admission, previous balances or any live ticket. -/
theorem partial_limits :
    let q := 2 ^ 510 * 10 ^ 28
    let t : OptionsExercise.Projection.Terms := ⟨.shout,10,10_000,10_000,10 ^ 24⟩
    let low := ShoutPayout.Projection.payout t q q 0 10_001
    let high := ShoutPayout.Projection.payout t q q 0 19_999
    OptionsPurchase.Projection.amount q t.multiplier t.tick = q ∧ Fits q ∧
      0 < low ∧ low < q ∧ 0 < high ∧ high < q ∧
      ShoutPayout.Projection.checked t q q 0 10_001 = some low ∧
      Fits low ∧ ¬ Fits (q - low) ∧ ¬ Fits high ∧
      ShoutPayout.Projection.checked t q q 0 19_999 = none := by
  intro q t low high
  simp only [Fits,← Outperformance.stores_iff]
  decide +kernel

end SoraSwap.OptionsScale
