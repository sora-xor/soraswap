/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BinCache
import SoraSwap.SwapFees
import SoraSwap.Flows

/-!
Connect the reserve and fee writes of SwapExecution to BinLedger histories.
The complete list of physical bins can include dormant keys with unclaimed
fees. Each invocation may reverse direction and has its own trader,
recipient, amount, limit and fee. Assume a faithful snapshot and atomic
ledger execution as in SwapFees. No intervening liquidity edits occur in
a sequence of swaps.
-/
namespace SoraSwap.SwapHistory

open SwapExecution SwapFees SwapArithmetic.Projection
open BinLedger (Bin Batch Edit)
open BinCache (orient keysFor)

/-- The incoming reserve and fee post to one bin in two edits. -/
private inductive Edits : Bin → Bin → Nat → Nat → Prop
  | start (b : Bin) : Edits b b 0 0
  | step {a b c : Bin} {i o j q : Nat} :
      Edits a b i o → Edit b c j q → Edits a c (i + j) (o + q)

private theorem applyEdits {a b : Bin} {l r bs : List Bin} {x y i o : Nat}
    (prior : Batch bs (l ++ a :: r) x y) (edits : Edits a b i o) :
    Batch bs (l ++ b :: r) (x + i) (y + o) := by
  induction edits with
  | start => exact prior
  | step _ edit ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    exact .apply ih edit

/-- Lift an unordered collection of distinct writes into the fixed order of
the backing book. A key that is absent from the writes stays in place. -/
private theorem sparse {ks : List Int} {ws : List Write} {b c : Int → Bin}
    (inc out : Write → Nat) (keys : ks.Nodup) (distinct : (ws.map Write.key).Nodup)
    (absent : ∀ k, k ∉ ws.map Write.key → c k = b k)
    (each : ∀ w ∈ ws, w.key ∈ ks ∧ Edits (b w.key) (c w.key) (inc w) (out w)) :
    Batch (ks.map b) (ks.map c) (ws.map inc).sum (ws.map out).sum := by
  induction ws generalizing c with
  | nil =>
    have eq : c = b := funext fun k => absent k (by simp)
    subst c
    exact .start _
  | cons w ws ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    obtain ⟨member, update⟩ := each w (by simp)
    let mid := fun k => if k = w.key then b k else c k
    have prior : Batch (ks.map b) (ks.map mid) (ws.map inc).sum (ws.map out).sum := by
      apply ih tail
      · intro k skipped
        by_cases eq : k = w.key
        · simp [mid,eq]
        · exact (ite_eq_right eq).trans (absent k (by simp [eq, skipped]))
      · intro v hv
        have ne : v.key ≠ w.key := by
          intro same
          exact fresh (same ▸ List.mem_map_of_mem (f := Write.key) hv)
        rw [show mid v.key = c v.key from ite_eq_right ne]
        exact each v (List.mem_cons_of_mem _ hv)
    obtain ⟨l,r,rfl⟩ := List.append_of_mem member
    obtain ⟨_,right,left⟩ := List.nodup_append.mp keys
    have eqL : l.map mid = l.map c :=
      List.map_congr_left fun k hk => ite_eq_right (left k hk w.key (by simp))
    have eqR : r.map mid = r.map c := by
      apply List.map_congr_left
      intro k hk
      exact ite_eq_right (fun (eq : k = w.key) => (List.nodup_cons.mp right).1 (eq ▸ hk))
    rw [List.map_append (f := mid), List.map_cons, eqL, eqR,
      show mid w.key = b w.key from ite_eq_left rfl] at prior
    rw [List.map_append (f := c), List.map_cons, List.map_cons, List.map_cons,
      List.sum_cons, List.sum_cons, Nat.add_comm (inc w), Nat.add_comm (out w)]
    exact applyEdits prior update

variable {p : Pool} {s : Inventory} {amount minOut used paid : Nat} {full : Bool}

private def net (p : Pool) (amount : Nat) (w : Write) :=
  reserveIn p.cfg (postBin p amount w.key) - reserveIn p.cfg (p.read w.key)

private def withdrawal (p : Pool) (amount : Nat) (w : Write) :=
  reserveOut p.cfg (p.read w.key) - reserveOut p.cfg (postBin p amount w.key)

private theorem reserve_order (report : Report p amount minOut used paid full)
    {w : Write} (mem : w ∈ posted p amount) :
    w.key ∈ p.ids ∧
    reserveIn p.cfg (p.read w.key) ≤ reserveIn p.cfg (postBin p amount w.key) ∧
    reserveOut p.cfg (postBin p amount w.key) ≤ reserveOut p.cfg (p.read w.key) := by
  rw [report.records] at mem
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
  obtain ⟨live,_,_,_,_,increase,decrease,_⟩ := report.updates f hf
  refine ⟨live, ?_, ?_⟩
  · change reserveIn p.cfg (p.read f.key) ≤ reserveIn p.cfg (postBin p amount f.key)
    rw [increase]
    exact Nat.le_add_right _ _
  · change reserveOut p.cfg (postBin p amount f.key) ≤ reserveOut p.cfg (p.read f.key)
    rw [← decrease]
    exact Nat.le_add_right _ _

private theorem bin_eq {a b : Bin} (fields : a.reserve = b.reserve ∧ a.pot = b.pot ∧
    a.growth = b.growth ∧ a.total = b.total ∧ a.positions = b.positions) : a = b := by
  cases a; cases b; rw [BinLedger.Bin.mk.injEq]; exact fields

private theorem edit_pair (linked : Linked p s) (report : Report p amount minOut used paid full)
    {w : Write} (mem : w ∈ posted p amount) :
    let d := p.cfg.baseInput
    let t := post p amount s
    w.key ∈ p.ids ∧
    Edits (s w.key d) (t w.key d) (net p amount w + w.fee) 0 ∧
    Edits (s w.key (!d)) (t w.key (!d)) 0 (withdrawal p amount w) := by
  obtain ⟨live,inc,dec⟩ := reserve_order report mem
  obtain ⟨_,_,_,oldIn,oldOut⟩ := linked w.key live
  obtain ⟨_,_,_,newIn,newOut⟩ := preservation linked report w.key live
  have h := credited linked report w mem
  let i := s w.key p.cfg.baseInput
  let o := s w.key (!p.cfg.baseInput)
  let mid := {i with reserve := i.reserve + net p amount w}
  have add : Edits i mid (net p amount w) 0 := by
    simpa using Edits.step (.start i) (.input i (net p amount w) h.live)
  have fee := Edits.step add (.fee mid w.fee h.live)
  have take : withdrawal p amount w ≤ o.reserve := by
    unfold withdrawal
    rw [← oldOut]
    exact Nat.sub_le _ _
  have pay := Edits.step (.start o) (.output o _ take)
  have inEq : post p amount s w.key p.cfg.baseInput =
      {mid with pot := mid.pot + w.fee, growth := mid.growth + w.fee * BinFees.scale / mid.total} := by
    apply bin_eq
    exact ⟨by rw [newIn]; dsimp [mid,i,net]; rw [oldIn]; omega,
      h.inputPot, h.growth, h.supply.1, h.positions.1⟩
  have outEq : post p amount s w.key (!p.cfg.baseInput) =
      {o with reserve := o.reserve - withdrawal p amount w} := by
    apply bin_eq
    exact ⟨by rw [newOut]; dsimp [o,withdrawal]; rw [oldOut]; omega,
      h.outputFixed.1, h.outputFixed.2, h.supply.2, h.positions.2⟩
  dsimp only
  rw [inEq, outEq]
  exact ⟨live,fee,by simpa using pay⟩

def book (keys : List Int) (s : Inventory) (side : Bool) :=
  keys.map fun k => s k side

private theorem split_sum (ws : List Write) (f g : Write → Nat) :
    (ws.map (fun w => f w + g w)).sum = (ws.map f).sum + (ws.map g).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem zero_sum (ws : List Write) : (ws.map fun _ => 0).sum = (0 : Nat) := by
  induction ws <;> simp_all

/-- The two projections have the same unique writes. The input projection
receives gross units, while the output projection loses exactly the quote. -/
theorem batches {ks : List Int} (unique : ks.Nodup) (all : ∀ k ∈ p.ids, k ∈ ks)
    (linked : Linked p s) (report : Report p amount minOut used paid full) :
    let d := p.cfg.baseInput
    let t := post p amount s
    Batch (book ks s d) (book ks t d) used 0 ∧
    Batch (book ks s (!d)) (book ks t (!d)) 0 paid := by
  have fixed (side : Bool) (k : Int) (absent : k ∉ (posted p amount).map Write.key) :
      post p amount s k side = s k side := by rw [post, untouched absent]
  have credit := sparse (fun w => net p amount w + w.fee) (fun _ => 0)
    unique report.unique (fixed p.cfg.baseInput) fun w mem =>
      ⟨all _ (edit_pair linked report mem).1, (edit_pair linked report mem).2.1⟩
  have debit := sparse (fun _ => 0) (withdrawal p amount)
    unique report.unique (fixed (!p.cfg.baseInput)) fun w mem =>
      ⟨all _ (edit_pair linked report mem).1, (edit_pair linked report mem).2.2⟩
  rw [split_sum _ (net p amount) Write.fee, zero_sum] at credit
  rw [zero_sum] at debit
  rw [← report.split, ← report.paidOut]
  exact ⟨credit,debit⟩

/-- Keep custody indexed by physical IDs across alternating directions. -/
def turn (dir : Bool) (s : Inventory) : Inventory := fun k => s (orient dir k)

def updated (p : Pool) (amount : Nat) (s : Inventory) :=
  turn p.cfg.baseInput (post p amount (turn p.cfg.baseInput s))

private theorem turn_keys (d : Bool) (ks : List Int) (s : Inventory) (side : Bool) :
    book (keysFor d ks) s side = book ks (turn d s) side := by
  cases d <;> simp [keysFor, BinIndex.reflect, book, turn, orient, Function.comp_def]

private theorem turn_twice (d : Bool) (s : Inventory) : turn d (turn d s) = s := by
  funext k
  cases d <;> simp [turn,orient]

private theorem turn_mem (d : Bool) {ks : List Int} {k : Int} :
    k ∈ keysFor d ks ↔ orient d k ∈ ks := by
  cases d <;> simp [keysFor, BinIndex.reflect, orient] <;> grind

private theorem turn_unique (d : Bool) {ks : List Int} (h : ks.Nodup) :
    (keysFor d ks).Nodup := by
  cases d
  · exact h
  · simpa [keysFor, BinIndex.reflect, List.Nodup, List.pairwise_map] using h

variable {n : Nat}

structure Market (n : Nat) where
  asset : Bool → Ledger.Asset
  distinct : asset true ≠ asset false
  vault : Fin n
  auth : Ledger.Admit n
  initial : Ledger.State n
  keys : List Int
  unique : keys.Nodup
  live : List Int
  included : ∀ k ∈ live, k ∈ keys

structure State (n : Nat) where
  cache : BinCache.Pool
  inventory : Inventory
  ledger : Ledger.State n

structure Sound (m : Market n) (a : State n) : Prop where
  index : BinCache.Sound a.cache m.live
  accounts : ∀ side, BinLedger.History (m.asset side) m.vault m.auth m.initial
    (book m.keys a.inventory side) a.ledger
  shares : ∀ k ∈ m.live, (a.inventory k true).total = (a.inventory k false).total

/-- Read constraints only. Validity of the books and links is derived. -/
structure Snapshot (m : Market n) (a : State n) (p : Pool) : Prop where
  view : BinCache.View a.cache m.live p
  reserves : ∀ k ∈ m.live,
    let r := p.read (orient p.cfg.baseInput k)
    (a.inventory k true).reserve = r.base ∧ (a.inventory k false).reserve = r.quoteReserve

variable {m : Market n} {a : State n}

theorem links (sound : Sound m a) (snap : Snapshot m a p) :
    BinIndex.Valid p.ids p.active p.step := by
  rw [snap.view.ids, snap.view.cursor, snap.view.direction]
  cases p.cfg.baseInput
  · exact sound.index.links.next
  · exact sound.index.links.previous

theorem inventory (sound : Sound m a) (snap : Snapshot m a p) :
    Linked p (turn p.cfg.baseInput a.inventory) := by
  intro k hk
  rw [snap.view.ids] at hk
  have live := (turn_mem _).mp hk
  have valid (side : Bool) : BinLedger.Valid (turn p.cfg.baseInput a.inventory k side) :=
    (BinLedger.custody (sound.accounts side)).1 _
      (List.mem_map_of_mem (f := fun key => a.inventory key side) (m.included _ live))
  have same := sound.shares _ live
  have reserves := snap.reserves _ live
  refine ⟨valid _,valid _,?_⟩
  cases d : p.cfg.baseInput <;>
    simp [turn, orient, reserveIn, reserveOut, d] at same reserves ⊢
  · exact ⟨same.symm,reserves.2,reserves.1⟩
  · exact ⟨same,reserves⟩

private theorem distinct (m : Market n) (d : Bool) : m.asset d ≠ m.asset (!d) := by
  cases d
  · exact m.distinct.symm
  · exact m.distinct

/-- A swap does not silently change any position, including a dormant one.
Fee entitlement may increase through the shared growth counter. -/
theorem positions (linked : Linked p (turn p.cfg.baseInput s))
    (report : Report p amount minOut used paid full) (k : Int) (side : Bool) :
    (updated p amount s k side).total = (s k side).total ∧
    (updated p amount s k side).positions = (s k side).positions := by
  let t := turn p.cfg.baseInput s
  have fixed (j : Int) :
      (post p amount t j side).total = (t j side).total ∧
      (post p amount t j side).positions = (t j side).positions := by
    by_cases present : j ∈ (posted p amount).map Write.key
    · obtain ⟨w,mem,rfl⟩ := List.mem_map.mp present
      have h := credited linked report w mem
      by_cases dir : side = p.cfg.baseInput
      · rw [dir]
        exact ⟨h.supply.1,h.positions.1⟩
      · have other : side = !p.cfg.baseInput := by cases side <;> cases e : p.cfg.baseInput <;> simp_all
        rw [other]
        exact ⟨h.supply.2,h.positions.2⟩
    · rw [post, untouched present]
      exact ⟨rfl,rfl⟩
  have both := fixed (orient p.cfg.baseInput k)
  change (updated p amount s k side).total = (turn p.cfg.baseInput t k side).total ∧
    (updated p amount s k side).positions = (turn p.cfg.baseInput t k side).positions at both
  unfold t at both
  rw [turn_twice] at both
  exact both

def swapped (a : State n) (p : Pool) (amount : Nat) (after : Ledger.State n) : State n :=
  ⟨{a.cache with active := BinCache.lastTraded p amount}, updated p amount a.inventory, after⟩

def transfers (m : Market n) (p : Pool) (trader recipient : Fin n) (used paid : Nat) :=
  IndexedSwap.transfers (m.asset p.cfg.baseInput) (m.asset (!p.cfg.baseInput))
    trader m.vault recipient used paid

variable {trader recipient : Fin n} {after : Ledger.State n}

theorem commit (sound : Sound m a) (snap : Snapshot m a p)
    (ok : execute p amount minOut full = some (used,paid))
    (sender : trader ≠ m.vault) (receiver : recipient ≠ m.vault)
    (run : Ledger.run m.auth a.ledger (transfers m p trader recipient used paid) = some after) :
    Sound m (swapped a p amount after) := by
  have report := execution (links sound snap) ok
  have linked := inventory sound snap
  have writes := batches (turn_unique p.cfg.baseInput m.unique) (by
    intro k hk
    rw [snap.view.ids] at hk
    exact (turn_mem _).mpr (m.included _ ((turn_mem _).mp hk))) linked report
  dsimp only at writes
  simp only [turn_keys, turn_twice] at writes
  refine ⟨(BinCache.after_swap sound.index snap.view ok).2.2, ?_, ?_⟩
  · intro side
    have diff := distinct m p.cfg.baseInput
    by_cases dir : side = p.cfg.baseInput
    · rw [dir]
      refine .commit (sound.accounts _) writes.1 sender ?_ run
      simp [BinLedger.project, BinLedger.leg, transfers, IndexedSwap.transfers,
        diff.symm, Nat.ne_of_gt report.debit.1]
    · have other : side = !p.cfg.baseInput := by cases side <;> cases e : p.cfg.baseInput <;> simp_all
      rw [other]
      refine .commit (sound.accounts _) writes.2 receiver ?_ run
      simp [BinLedger.project, BinLedger.leg, transfers, IndexedSwap.transfers,
        diff, Nat.ne_of_gt report.output.1]
  · intro k hk
    exact (positions linked report k true).1.trans
      ((sound.shares k hk).trans (positions linked report k false).1.symm)

def atKey (a : State n) (key : Int) : State n :=
  {a with cache := {a.cache with active := key}}

/-- We allow *any* move to a registered cursor between commits. Thus
custody does not depend on a particular governor scheduling policy. -/
inductive History (m : Market n) (start : State n) : State n → Prop
  | first : History m start start
  | outside {a : State n} {x y : Fin n} {q : Nat} {after : Ledger.State n} (side : Bool) :
      History m start a → x ≠ m.vault → y ≠ m.vault →
      Ledger.step m.auth a.ledger ⟨m.asset side, .transfer x y q⟩ = some after →
      History m start {a with ledger := after}
  | move {a : State n} {k : Int} :
      History m start a → k ∈ m.live → History m start (atKey a k)
  | swap {a : State n} {p : Pool} {amount minOut used paid : Nat} {full : Bool}
      {trader recipient : Fin n} {after : Ledger.State n} :
      History m start a → Snapshot m a p →
      execute p amount minOut full = some (used,paid) →
      trader ≠ m.vault → recipient ≠ m.vault →
      Ledger.run m.auth a.ledger (transfers m p trader recipient used paid) = some after →
      History m start (swapped a p amount after)

variable {start : State n}

theorem preserved (initial : Sound m start) (hist : History m start a) :
    Sound m a ∧
    (∀ k side, (a.inventory k side).total = (start.inventory k side).total ∧
      (a.inventory k side).positions = (start.inventory k side).positions) ∧
    (∀ asset, a.ledger.supply asset = start.ledger.supply asset) ∧
    (∀ asset, asset ≠ m.asset true → asset ≠ m.asset false →
      a.ledger.balance asset = start.ledger.balance asset) := by
  induction hist with
  | first => exact ⟨initial, fun _ _ => ⟨rfl,rfl⟩, fun _ => rfl, fun _ _ _ => rfl⟩
  | @outside a x y q after side _ src dst paid ih =>
    obtain ⟨sound,positions,supply,unchanged⟩ := ih
    refine ⟨⟨sound.index,fun d => .outside (sound.accounts d) src dst paid,sound.shares⟩,
      positions,?_,?_⟩
    · intro asset
      by_cases same : asset = m.asset side
      · subst asset
        have fixed : after.supply (m.asset side) = a.ledger.supply (m.asset side) :=
          (Ledger.exact_step paid).2.2
        exact fixed.trans (supply _)
      · exact (Ledger.frame paid asset same).2.1.trans (supply _)
    · intro asset base quote
      have diff : asset ≠ m.asset side := by cases side <;> assumption
      exact (Ledger.frame paid asset diff).2.2.trans (unchanged _ base quote)
  | move _ live ih =>
    obtain ⟨sound,rest⟩ := ih
    exact ⟨⟨BinCache.moved sound.index ((sound.index.members _).mpr live),
      sound.accounts,sound.shares⟩,rest⟩
  | @swap a p amount minOut used paid full trader recipient after _ snap ok sender receiver run ih =>
    obtain ⟨sound,old,supply,unchanged⟩ := ih
    obtain ⟨report,_,_,_,_,fixed,other⟩ :=
      SwapExecution.settlement (links sound snap) ok (distinct m p.cfg.baseInput)
        sender.symm receiver.symm run
    refine ⟨commit sound snap ok sender receiver run, ?_, fun asset =>
      (fixed asset).trans (supply asset), ?_⟩
    · intro k side
      have step := positions (inventory sound snap) report k side
      exact ⟨step.1.trans (old k side).1, step.2.trans (old k side).2⟩
    · intro asset base quote
      have outside (side : Bool) : asset ≠ m.asset side := by cases side <;> assumption
      exact (other asset (outside _) (outside _)).trans (unchanged asset base quote)

/-- The vault covers both assets' reserves and even the fractional fee
claims at the growth scale, with all pre-pool balances set aside. -/
theorem custody (initial : Sound m start) (hist : History m start a) (side : Bool) :
    let asset := m.asset side
    let bins := book m.keys a.inventory side
    a.ledger.balance asset m.vault =
      m.initial.balance asset m.vault + BinLedger.assets bins ∧
    m.initial.balance asset m.vault * BinFees.scale + BinLedger.obligations bins ≤
      a.ledger.balance asset m.vault * BinFees.scale ∧
    a.ledger.supply asset = m.initial.supply asset ∧
    ∀ b ∈ bins, b.total = BinFees.supply b.positions ∧ (b.total = 0 → b.reserve = 0) := by
  have account := (preserved initial hist).1.accounts side
  obtain ⟨_,exactFunds,supply⟩ := BinLedger.custody account
  obtain ⟨issued,backing⟩ := BinLedger.backed account
  exact ⟨exactFunds,backing,supply,issued⟩

/-- Every modeled governor activation is one of the admitted cursor
transitions, including no-ops when the target is blocked or not due. -/
theorem governor (hist : History m start a) {r : RangeGovernor.State}
    (valid : RangeGovernor.Sound r) (keys : r.book.keys = m.live)
    (cursor : r.active = a.cache.active) (c : RangeGovernor.Config) (now : Nat) :
    History m start (atKey a (RangeGovernor.Projection.run c now r).active) := by
  by_cases ready : RangeGovernor.Due c now r
  · rw [(RangeGovernor.due_result valid ready).2.2.2.2.1]
    split
    · rename_i move
      have live := ((RangeGovernor.allowed_iff valid _).mp (Bool.and_eq_true_iff.mp move).2).1
      exact .move hist (keys ▸ live)
    · rw [cursor]; exact hist
  · rw [RangeGovernor.idle ready, cursor]; exact hist

/-- Decompose the router's single committed trace at its actual intermediate
ledger states. The two middle operations are precisely the pool's batch. -/
theorem routed {user router : Fin n} (hist : History m start a) (snap : Snapshot m a p)
    (ok : execute p amount minOut true = some (used,paid))
    (outside : user ≠ m.vault) (middle : router ≠ m.vault) (separate : router ≠ user)
    (run : Ledger.run m.auth a.ledger
      (Flows.route (m.asset p.cfg.baseInput) (m.asset (!p.cfg.baseInput))
        user router m.vault used paid) = some after) :
    History m start (swapped a p amount after) ∧
      ∀ asset, after.balance asset router = a.ledger.balance asset router := by
  refine ⟨?_,Flows.router_flat (distinct m _) separate middle run⟩
  simp only [Flows.route,Ledger.run] at run
  obtain ⟨l,enter,rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨u,credit,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨r,debit,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,leave,ending⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj ending
  have front := History.outside p.cfg.baseInput hist outside middle enter
  have pool : Ledger.run m.auth l (transfers m p router router used paid) = some r := by
    simp [transfers,IndexedSwap.transfers,Ledger.run,credit,debit]
  have core := History.swap front ⟨snap.view,snap.reserves⟩ ok middle middle pool
  exact History.outside (!p.cfg.baseInput) core middle outside leave

end SoraSwap.SwapHistory
