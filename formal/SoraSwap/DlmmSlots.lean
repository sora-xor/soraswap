/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmEdit

/-! Enumerate every model position by physical bin and slot. A book
keeps the oldest position on the right, so enumeration visits it first.
Equal records at different slots count separately. Zero-share records
stay in the enumeration because they may still hold fee credits. -/
namespace SoraSwap.DlmmSlots
open LiquidityPosted (Manager State Ready)
open LiquidityHistory (lookup)
open BinFees (Position)
open DlmmCustody (view)

variable {n : Nat} {c : Manager n} {s : State n} {k : Int} {i : Nat}
    {side : Bool} {p : Position}

def slots (s : State n) (k : Int) :=
  (List.range (s.now.inventory k true).positions.length).map (fun i => (k,i))

def indices (s : State n) : List (Int × Nat) :=
  s.market.keys.flatMap (slots s)

theorem nodup (s : State n) : (indices s).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro k _
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun ne eq => ne (congrArg Prod.snd eq)) List.nodup_range
  · apply List.Pairwise.imp _ s.market.unique
    intro k j ne x left y right eq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp left
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp right
    exact ne (congrArg Prod.fst eq)

theorem listed :
    (k,i) ∈ indices s ↔ k ∈ s.market.keys ∧ i < (s.now.inventory k true).positions.length := by
  simp [indices,slots]

theorem lengths (ready : Ready c s) (key : k ∈ s.market.keys) (side : Bool) :
    (s.now.inventory k true).positions.length = (s.now.inventory k side).positions.length := by
  cases side
  · have same := ((LiquidityHistory.preserved ready.2).sound.paired k key).positions
    simpa only [List.length_map] using congrArg List.length same
  · rfl

theorem mem (ready : Ready c s) (side : Bool) :
    (k,i) ∈ indices s ↔ k ∈ s.market.keys ∧ ∃ p, lookup s.now k side i = some p := by
  rw [listed]
  constructor
  · rintro ⟨key,lt⟩
    have bound : i < (s.now.inventory k side).positions.reverse.length := by
      rw [List.length_reverse,← lengths ready key side]
      exact lt
    exact ⟨key,_,List.getElem?_eq_getElem bound⟩
  · rintro ⟨key,p,found⟩
    have bound := (List.getElem?_eq_some_iff.mp found).choose
    rw [List.length_reverse,← lengths ready key side] at bound
    exact ⟨key,bound⟩

theorem position (ready : Ready c s) (key : k ∈ s.market.keys)
    (hit : p ∈ (s.now.inventory k side).positions) :
    ∃ i, (k,i) ∈ indices s ∧ lookup s.now k side i = some p := by
  obtain ⟨j,seen⟩ := List.getElem?_of_mem (List.mem_reverse.mpr hit)
  exact ⟨j,(mem ready side).mpr ⟨key,p,seen⟩,seen⟩

theorem paired (ready : Ready c s) (hit : (k,i) ∈ indices s) :
    ∃ b q, lookup s.now k true i = some b ∧ lookup s.now k false i = some q ∧
      b.shares = q.shares := by
  obtain ⟨key,b,left⟩ := (mem ready true).mp hit
  obtain ⟨_,q,right⟩ := (mem ready false).mp hit
  have same := ((LiquidityHistory.preserved ready.2).sound.paired k key).positions
  have reverse := congrArg List.reverse same
  rw [← List.map_reverse,← List.map_reverse] at reverse
  have shares := congrArg (fun xs => xs[i]?) reverse
  simp only [List.getElem?_map] at shares
  unfold lookup at left right
  rw [left,right] at shares
  exact ⟨b,q,left,right,Option.some.inj shares⟩

/-- The default is unreachable for each listed index by `mem`. -/
def project (s : State n) (side : Bool) (f : Int → Position → Nat) (idx : Int × Nat) :=
  ((lookup s.now idx.1 side idx.2).map (f idx.1)).getD 0

def shares (s : State n) (side : Bool) := project s side (fun _ => Position.shares)

def payout (s : State n) (side : Bool) (tick : Nat) :=
  project s side fun k => BinFees.payout (s.now.inventory k side).growth tick

def accrued (s : State n) (side : Bool) :=
  project s side fun k => BinFees.due (s.now.inventory k side).growth

theorem amounts (hit : lookup s.now k side i = some p) (tick : Nat) :
    shares s side (k,i) = p.shares ∧
    payout s side tick (k,i) = BinFees.payout (s.now.inventory k side).growth tick p ∧
    accrued s side (k,i) = BinFees.due (s.now.inventory k side).growth p := by
  simp [shares,payout,accrued,project,hit]

theorem mapped (ready : Ready c s) (key : k ∈ s.market.keys) (side : Bool)
    (f : Int → Position → Nat) :
    (slots s k).map (project s side f) =
      (s.now.inventory k side).positions.reverse.map (f k) := by
  apply List.ext_getElem
  · simp [slots,lengths ready key side]
  · intro i left right
    have bound : i < (s.now.inventory k side).positions.reverse.length := by
      simpa only [List.length_map] using right
    simp only [slots,List.getElem_map,List.getElem_range,project,lookup,
      List.getElem?_eq_getElem bound,Option.map_some,Option.getD_some]

theorem supply (ready : Ready c s) (key : k ∈ s.market.keys) (side : Bool) :
    ((slots s k).map (shares s side)).sum = (view s k).total := by
  have funded := DlmmCustody.funded ready key (DlmmCustody.aligned ready key)
  rw [shares,mapped ready key,List.map_reverse,List.sum_reverse]
  exact (funded.shares side).symm

theorem aggregate (ready : Ready c s) (side : Bool) (f : Nat → Position → Nat)
    (ks : List Int) (tracked : ∀ k ∈ ks, k ∈ s.market.keys) :
    ((ks.flatMap (slots s)).map
      (project s side (fun k => f (s.now.inventory k side).growth))).sum =
    (ks.zipWith (fun k (r : DlmmCustody.Row) =>
      ((s.now.inventory k side).positions.map (f (r.growth side))).sum)
      (ks.map (view s))).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have key := tracked k List.mem_cons_self
    have same : (view s k).growth side = (s.now.inventory k side).growth := by
      cases side <;> rfl
    rw [List.flatMap_cons,List.map_append,List.sum_append,mapped ready key,List.map_reverse,
      List.sum_reverse,List.map_cons,List.zipWith_cons_cons,List.sum_cons,same,
      ih (fun j mem => tracked j (List.mem_cons_of_mem k mem))]

theorem claims (ready : Ready c s) (side : Bool) (tick : Nat) :
    ((indices s).map (payout s side tick)).sum =
    DlmmCustody.claims s s.market.keys (s.market.keys.map (view s)) side tick :=
  aggregate ready side (fun g => BinFees.payout g tick) s.market.keys (fun _ hit => hit)

theorem fees (ready : Ready c s) (side : Bool) :
    ((indices s).map (accrued s side)).sum =
    DlmmCustody.fees s s.market.keys (s.market.keys.map (view s)) side :=
  aggregate ready side BinFees.due s.market.keys (fun _ hit => hit)

theorem atKey (key : k ∈ s.market.keys) :
    (indices s).filter (fun idx => decide (idx.1 = k)) = slots s k := by
  suffices ∀ ks : List Int, ks.Nodup → k ∈ ks →
      (ks.flatMap (slots s)).filter (fun idx => decide (idx.1 = k)) = slots s k from
    this _ s.market.unique key
  intro ks
  induction ks with
  | nil => simp
  | cons j js ih =>
    intro unique hit
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp unique
    rw [List.flatMap_cons,List.filter_append]
    by_cases eq : j = k
    · subst j
      have first : (slots s k).filter (fun idx => decide (idx.1 = k)) = slots s k := by
        apply List.filter_eq_self.mpr
        rintro idx mem
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
        simp
      have rest : (js.flatMap (slots s)).filter (fun idx => decide (idx.1 = k)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro idx mem
        obtain ⟨j,key,slot⟩ := List.mem_flatMap.mp mem
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp slot
        exact fun h => absent (of_decide_eq_true h ▸ key)
      rw [first,rest,List.append_nil]
    · have first : (slots s j).filter (fun idx => decide (idx.1 = k)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro idx mem
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
        exact fun h => eq (of_decide_eq_true h)
      rw [first,List.nil_append]
      exact ih tail ((List.mem_cons.mp hit).resolve_left (Ne.symm eq))

theorem issued (ready : Ready c s) (key : k ∈ s.market.keys) (side : Bool) :
    (((indices s).filter (fun idx => decide (idx.1 = k))).map (shares s side)).sum =
      (s.now.inventory k side).total := by
  rw [atKey key,supply ready key side]
  cases side
  · exact (DlmmCustody.aligned ready key).quoteTotal
  · rfl

theorem funded (ready : Ready c s) (side : Bool) {tick : Nat} (positive : 0 < tick) :
    let market := c.pool.market
    let asset := market.asset side
    let initial := market.initial.balance asset market.vault
    let vault := s.ledger.balance asset market.vault
    let rows := s.market.keys.map (view s)
    let reserved := DlmmCustody.reserves rows side
    ((indices s).map (payout s side tick)).sum ≤ DlmmCustody.pots rows side ∧
    initial + reserved + ((indices s).map (payout s side tick)).sum ≤ vault ∧
    initial * BinFees.scale + (reserved * BinFees.scale +
      ((indices s).map (accrued s side)).sum) ≤ vault * BinFees.scale := by
  have safe := DlmmCustody.custody ready ((DlmmCustody.aligned_iff ready).mpr rfl)
  have cash := (safe.funding side).2 tick positive
  obtain ⟨balance,obligations⟩ := safe.vault side
  rw [claims ready,fees ready]
  exact ⟨cash,Nat.le_trans (Nat.add_le_add_left cash _) (Nat.le_of_eq balance.symm),obligations⟩

open LiquidityPostedExamples (start paid unit)

set_option maxRecDepth 4096 in
theorem retired :
    indices start = [] ∧ indices LiquidityPostedExamples.funded = [(5,0)] ∧
    shares LiquidityPostedExamples.funded true (5,0) = 6 * unit ∧
    paid.market.live = [] ∧ indices paid = [(5,0)] ∧ shares paid false (5,0) = 0 := by
  decide +kernel

end SoraSwap.DlmmSlots
