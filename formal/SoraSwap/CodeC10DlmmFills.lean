/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DlmmBook
import SoraSwap.DlmmRules

/-! Tie each directed fill to the physical bin opened on both sides.
The model reflects base-input keys, while storage always uses the bin ID. -/
namespace SoraSwap.CodeC10DlmmFills
open LiquidityPosted (Manager State Ready)
open CodeC10DlmmBook (Bound Stored)
open CodeC10DlmmLayout (Names)
open StateCell (Codec)
open StatePoint (Store)
open DlmmCustody (view)
open DlmmPayment (Paid)
open DlmmReturn (Notice)
open PostedHistory (Policy)
open MultiSigner (Call)
open SwapIntent (Venue)
open SwapExecution (Pool Write fills Report posted postBin fromFill)
open SwapHistory (turn updated)
open SwapArithmetic.Projection (reserveIn reserveOut outputTick inputTick)
open BinCache (orient keysFor)
open IndexedSwap (Fill deposit charge)

variable {n : Nat} {c : Manager n} {s z : State n} {k : Int} {v : Venue n}
    {codec : Codec} {d : Policy n} {names : Names} {before after : Store}
    {x : Call n} {r : Notice n} {p : Pool} {amount minimum used paid : Nat} {full : Bool}

theorem reflect (side : Bool) (k : Int) : orient side (orient side k) = k := by
  cases side <;> simp [orient]

theorem live (fresh : SwapContinuity.Fresh s.market s.now v)
    (key : k ∈ v.pool.ids) : orient v.base k ∈ s.market.live := by
  have ids : v.pool.ids = keysFor v.base s.market.live := fresh.market.snapshot.view.ids
  rw [ids] at key
  cases eq : v.base
  · simpa [keysFor,orient,eq] using key
  · simp [keysFor,eq,BinIndex.reflect] at key
    obtain ⟨a,mem,rfl⟩ := key
    simpa [orient] using mem

theorem linked (ready : Ready c s) (fresh : SwapContinuity.Fresh s.market s.now v) :
    SwapFees.Linked v.pool (turn v.base s.now.inventory) := by
  have same := SwapHistory.inventory (LiquidityHistory.preserved ready.2).sound.toSound fresh.market.snapshot
  exact same

def Changed (p : Pool) (amount : Nat) (f : Fill) (s z : State n) :=
  let side := p.cfg.baseInput
  let physical := orient side f.key
  let old := s.now.inventory physical
  let new := z.now.inventory physical
  let gross := f.gross * inputTick p.cfg
  let output := f.out * outputTick p.cfg
  let fee := charge p.book f
  (new side).reserve = (old side).reserve + deposit p.book f ∧
  (new (!side)).reserve + output = (old (!side)).reserve ∧
  deposit p.book f + fee = gross ∧
  fee = Pricing.up (gross * p.cfg.fee) 1000000 ∧
  SwapFees.Credited (old side) (old (!side)) (new side) (new (!side)) fee ∧
  SwapExecution.Effects p amount f

theorem changed (book : SwapFees.Linked p (turn p.cfg.baseInput s.now.inventory))
    (run : Report p amount minimum used paid full)
    (write : z.now.inventory = updated p amount s.now.inventory)
    (f : Fill) (mem : f ∈ fills p amount) : Changed p amount f s z := by
  have h := run.updates f mem
  have key := h.1
  have input := book f.key key
  have output := SwapFees.preservation book run f.key key
  have postedFill : fromFill p f ∈ posted p amount := by
    rw [run.records]
    exact List.mem_map_of_mem mem
  have credit := SwapFees.credited book run (fromFill p f) postedFill
  rw [SwapFees.AtWrite,SwapExecution.recorded_fee] at credit
  have next (side : Bool) :
      z.now.inventory (orient p.cfg.baseInput f.key) side =
        SwapFees.post p amount (turn p.cfg.baseInput s.now.inventory) f.key side := by
    rw [write,updated,turn,reflect]
  refine ⟨?_,?_,?_,DlmmExecutionBounds.fee p f,?_,h⟩
  · rw [next,output.2.2.2.1,h.2.2.2.2.2.1,← input.2.2.2.1]
    rfl
  · rw [next,output.2.2.2.2,h.2.2.2.2.2.2.1,← input.2.2.2.2]
    rfl
  · have split := h.2.2.2.2.2.2.2.1
    rwa [SwapExecution.recorded_fee] at split
  · rw [next,next]
    exact credit

def Physical (codec : Codec) (c : Manager n) (s z : State n) (before after : Store)
    (v : Venue n) (amount : Nat) (f : Fill) :=
  let k := orient v.base f.key
  let old := view s k
  let new := view z k
  k ∈ s.market.live ∧
  Stored codec c.pool.poolAddress before k old ∧ Stored codec c.pool.poolAddress after k new ∧
  old.base = (v.pool.read f.key).base ∧ old.quote = (v.pool.read f.key).quoteReserve ∧
  new.base = (postBin v.pool amount f.key).base ∧
  new.quote = (postBin v.pool amount f.key).quoteReserve ∧
  BinPrice.price k c.cfg.step = some (v.pool.read f.key).price ∧
  CodeC10Cells.Holds codec CodeC10DlmmLayout.owner c.pool.poolAddress before
    ⟨CodeC10DlmmLayout.column "BinPrice" .decimal k none,
      some (.decimal (v.pool.read f.key).price)⟩ ∧
  Changed v.pool amount f s z

theorem physical (ready : Ready c s) (fresh : SwapContinuity.Fresh s.market s.now v)
    (run : Report v.pool amount minimum used paid full)
    (write : z.now.inventory = updated v.pool amount s.now.inventory)
    (same : z.market = s.market)
    (prior : Bound codec d c s names before) (finalState : Bound codec d c z names after)
    (f : Fill) (mem : f ∈ fills v.pool amount) :
    Physical codec c s z before after v amount f := by
  have hit := (run.updates f mem).1
  have active := live fresh hit
  have tracked := s.market.included _ active
  have tracked' := tracked
  rw [← same] at tracked'
  have book := linked ready fresh
  obtain ⟨price,valid,cached,opened,_⟩ := CodeC10DlmmLayout.pricing prior.config active
  have repr : (v.pool.read (orient v.base (orient v.base f.key))).price = price :=
    fresh.market.snapshot.view.snapshot _ _ cached
  rw [reflect] at repr
  obtain ⟨a,b⟩ := fresh.market.snapshot.reserves _ active
  change (s.now.inventory _ true).reserve = (v.pool.read (orient v.base (orient v.base f.key))).base at a
  change (s.now.inventory _ false).reserve = (v.pool.read (orient v.base (orient v.base f.key))).quoteReserve at b
  rw [reflect] at a b
  obtain ⟨_,_,_,i,o⟩ := SwapFees.preservation book run f.key hit
  refine ⟨active,prior.each _ tracked,finalState.each _ tracked',a,b,?_,?_,
    by rwa [repr],by rwa [repr],changed book run write f mem⟩
  all_goals
    simp only [view,write,updated,turn,SwapIntent.Venue.base,reflect]
    cases dir : v.pool.cfg.baseInput <;>
      simp [reserveIn,reserveOut,SwapIntent.Venue.base,dir] at i o ⊢
    all_goals assumption

def Filled (codec : Codec) (c : Manager n) (s z : State n) (before after : Store)
    (r : Notice n) :=
  ∀ side amount minimum full, r.terms = .swap side amount minimum full →
    let v := c.pool.snapshot r.ticket
    let p := v.pool
    (∀ f ∈ fills p amount, Physical codec c s z before after v amount f) ∧
    (∀ k, orient v.base k ∉ (posted p amount).map Write.key →
      z.now.inventory k = s.now.inventory k) ∧
    (∀ k dir, (z.now.inventory k dir).total = (s.now.inventory k dir).total ∧
      (z.now.inventory k dir).positions = (s.now.inventory k dir).positions) ∧
    z.now.cache.active = BinCache.lastTraded p amount

theorem filled (pay : Paid d c s z x r)
    (prior : Bound codec d c s names before) (finalState : Bound codec d c z names after) :
    Filled codec c s z before after r := by
  intro side amount min full shape
  cases pay.basis with
  | @edit _ _ _ _ _ kind _ _ _ _ =>
    cases kind <;> contradiction
  | @swap u a route q _ _ price =>
    cases shape
    let v := c.pool.snapshot a.ticket
    have write : u.inventory = updated v.pool q.amount s.now.inventory :=
      congrArg SwapHistory.State.inventory price.update
    have fresh : SwapContinuity.Fresh s.market s.now v := price.fresh
    have book := linked pay.prior fresh
    have run : Report v.pool q.amount q.minimum q.used q.paid route.full := price.effects
    refine ⟨fun f mem => physical (z := ⟨s.market,u⟩) pay.prior fresh run write rfl prior finalState f mem,?_,?_,
      congrArg (fun a => a.cache.active) price.update⟩
    · intro k absent
      change orient v.pool.cfg.baseInput k ∉ (posted v.pool q.amount).map Write.key at absent
      change u.inventory k = _
      rw [write,updated,turn,SwapFees.post,SwapFees.untouched absent,turn,reflect]
    · intro k dir
      have same := SwapHistory.positions book run k dir
      rw [← write] at same
      exact same

end SoraSwap.CodeC10DlmmFills
