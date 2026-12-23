/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PositionIsolation
import SoraSwap.DepositLoops

/-!
Executable deposits into a pool reached by LiquidityHistory. Position names
have already been translated to a bin and a stable slot counted from the
right. A new name gets the next unused slot. See DEPOSIT.md for assumptions.
-/
namespace SoraSwap.DepositHistory

open Liquidity (Request Terms Side)
open Liquidity.Projection (deposit accept route pair sized)
open LiquidityHistory (Config Row Deposit History fresh posted lookup ensureKeys)
open SwapHistory (State Market)
open BinFees (Position)
open PositionIsolation (Trace)

variable {n : Nat}

structure Parameters (n : Nat) where
  cfg : Config n
  pips : Nat
  cap : Nat
  fee : pips < 1000000

structure Order (n : Nat) where
  caller : Fin n
  bin : Int
  slot : Nat
  base : Nat
  quote : Nat
  minimum : Nat
  launch : Bool

def seed (caller : Fin n) (bin : Int) (slot base quote : Nat) : Order n :=
  ⟨caller,bin,slot,base,quote,0,false⟩

def launchpad (cfg : Config n) (caller : Fin n) (amountIn minOut : Nat) : Order n :=
  ⟨caller,cfg.initial,cfg.reservedSlot,amountIn,minOut,0,true⟩

def request (p : Parameters n) (a : State n) (o : Order n) (price : Nat) : Request :=
  ⟨o.base,o.quote,p.cfg.baseTick,p.cfg.quoteTick,price,p.pips,p.cap,o.minimum,o.bin,a.cache.active⟩

def prepare (a : State n) (o : Order n) :=
  if o.slot = (a.inventory o.bin true).positions.length then fresh a o.bin else a

/-- The two lists on either side of the requested position are recovered
    from the actual inventory, including all rows with zero shares. -/
def read (bin : BinLedger.Bin) (i : Nat) : Option Side := do
  let xs := bin.positions.reverse
  let current ← xs[i]?
  return ⟨bin.reserve,bin.pot,bin.growth,bin.total,(xs.drop (i+1)).reverse,
    current,(xs.take i).reverse⟩

structure Plan where
  cache : BinCache.Pool
  price : Nat
  b : Side
  q : Side
  terms : Terms

def previewWith (ensure : BinCache.Pool → Int → Option BinCache.Pool)
    (p : Parameters n) (a : State n) (o : Order n) : Option Plan := do
  let c ← ensure a.cache o.bin
  let price ← c.cache o.bin
  let r := request p a o price
  let start := prepare a o
  let b ← read (start.inventory o.bin true) o.slot
  let q ← read (start.inventory o.bin false) o.slot
  let terms ← accept r b.reserve q.reserve b.total
  let reserved := decide (o.bin = p.cfg.initial ∧ o.slot = p.cfg.reservedSlot)
  if p.cfg.owner o.bin o.slot = o.caller ∧
      route o.launch reserved o.caller p.cfg.executor p.cfg.initial r ∧
      sized (b.current.shares + terms.minted) then
    some ⟨c,price,b,q,terms⟩
  else none

def preview := @previewWith n BinCache.Projection.ensure

def payments (m : Market n) (o : Order n) :=
  pair o.caller m.vault (m.asset true) (m.asset false) o.base o.quote

def result (a : State n) (o : Order n) (plan : Plan) (after : Ledger.State n) :=
  posted (prepare a o) o.bin
    (deposit plan.b o.base plan.terms.fb plan.terms.minted).bin
    (deposit plan.q o.quote plan.terms.fq plan.terms.minted).bin plan.cache after

def applyPlan (m : Market n) (a : State n) (o : Order n) (quote : Option Plan) :
    Option (State n × Nat) := do
  let plan ← quote
  if o.caller = m.vault then none else
    let after ← Ledger.run m.auth a.ledger (payments m o)
    return (result a o plan after, plan.terms.minted)

def execute (p : Parameters n) (m : Market n) (a : State n) (o : Order n) :=
  applyPlan m a o (preview p a o)

/-- Keeping one conditional result per loop preserves rejection or the
    full successor state, including the caller's balance and both books. -/
theorem merged_execution (p : Parameters n) (m : Market n) (a : State n) (o : Order n) :
    applyPlan m a o (previewWith DepositLoops.insert p a o) = execute p m a o := by
  rw [show DepositLoops.insert = BinCache.Projection.ensure from
    funext fun s => funext (DepositLoops.same_cache s)]
  rfl

def commit (p : Parameters n) (m : Market n) (a : State n) (o : Order n) :=
  (execute p m a o).getD (a, 0)

variable {p : Parameters n} {m venue : Market n} {a z : State n} {o : Order n}
  {plan : Plan} {minted : Nat}

private theorem read_ok {bin : BinLedger.Bin} {i : Nat} {s : Side} (ok : read bin i = some s) :
    bin = s.bin ∧ s.right.length = i := by
  obtain ⟨current, hit, eq⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp hit
  have parts := List.take_append_drop i bin.positions.reverse
  rw [List.drop_eq_getElem_cons inside, same] at parts
  have whole := congrArg List.reverse parts
  simp only [List.reverse_append, List.reverse_cons, List.reverse_reverse, List.append_assoc,
    List.singleton_append] at whole
  cases Option.some.inj eq
  rw [List.length_reverse] at inside
  refine ⟨?_, by simp [Nat.min_eq_left (Nat.le_of_lt inside)]⟩
  simp only [Side.bin, whole]

private theorem cache : (prepare a o).cache = a.cache := by
  unfold prepare
  split <;> rfl

private theorem cash : (prepare a o).ledger = a.ledger := by
  unfold prepare
  split <;> rfl

/-- No external row witness, bin price or admission premise is needed. -/
structure Quoted (p : Parameters n) (m : Market n) (a : State n) (o : Order n)
    (plan : Plan) : Prop where
  row : Row m (prepare a o) o.bin plan.b plan.q
  index : plan.b.right.length = o.slot
  call : Deposit p.cfg (prepare a o) plan.cache plan.b.right.length (request p a o plan.price)
    o.caller o.launch
  accepted : accept (request p a o plan.price) plan.b.reserve plan.q.reserve plan.b.total =
    some plan.terms
  size : sized (plan.b.current.shares + plan.terms.minted) = true

theorem quoted (key : o.bin ∈ m.keys) (ok : preview p a o = some plan) :
    Quoted p m a o plan := by
  obtain ⟨c, indexed, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨price, priced, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨b, base, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨q, quote, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨terms, accepted, gate⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨left, i⟩ := read_ok base
  obtain ⟨right, j⟩ := read_ok quote
  dsimp only at gate
  split at gate
  · rename_i checked
    cases Option.some.inj gate
    refine ⟨⟨key, left, right, i.trans j.symm⟩, i, ?_, accepted, checked.2.2⟩
    change Deposit p.cfg (prepare a o) c b.right.length (request p a o price) o.caller o.launch
    rw [i]
    exact ⟨checked.1, checked.2.1, by rw [cache]; rfl, by rw [cache]; exact indexed, priced,
      rfl, rfl, p.fee⟩
  · contradiction

private theorem ready (h : History p.cfg venue m a) (info : Quoted p m a o plan)
    (outside : o.caller ≠ m.vault) :
    History p.cfg venue m (prepare a o) ∧ Trace p.cfg a (prepare a o) [] := by
  have caller : p.cfg.owner o.bin o.slot = o.caller := info.index ▸ info.call.caller
  unfold prepare
  split
  · rename_i eq
    rw [eq] at caller
    exact ⟨.allocate h info.row.key (caller ▸ outside), .allocate _ .first⟩
  · exact ⟨h,.first⟩

def position (a : State n) (o : Order n) (d : Bool) :=
  (lookup a o.bin d o.slot).getD ⟨0,0,0⟩

/-- Gross funds divide between reserve and fee pot. Only the old shares
    earn fees through the new growth checkpoint. -/
structure Credited (a z : State n) (o : Order n) (d : Bool) (amount fee minted : Nat) : Prop where
  reserve : (z.inventory o.bin d).reserve + fee = (a.inventory o.bin d).reserve + amount
  pot : (z.inventory o.bin d).pot = (a.inventory o.bin d).pot + fee
  growth : (z.inventory o.bin d).growth = (a.inventory o.bin d).growth +
    fee * BinFees.scale / (a.inventory o.bin d).total
  supply : (z.inventory o.bin d).total = (a.inventory o.bin d).total + minted
  checkpoint : lookup z o.bin d o.slot = some
    (BinFees.replace (z.inventory o.bin d).growth (position a o d)
      ((position a o d).shares + minted) 0)

theorem Credited.shares {d : Bool} {amount fee : Nat} (ok : Credited a z o d amount fee minted) :
    (position z o d).shares = (position a o d).shares + minted := by
  unfold position
  rw [ok.checkpoint]
  rfl

private theorem slot (b : Side) :
    b.bin.positions.reverse[b.right.length]? = some b.current := by
  simp only [Side.bin, List.reverse_append, List.reverse_cons, List.append_assoc,
    List.singleton_append]
  rw [List.getElem?_append_right (by simp)]
  simp

private theorem amounts {d : Bool} {b : Side}
    (old : (prepare a o).inventory o.bin d = b.bin) :
      (a.inventory o.bin d).reserve = b.reserve ∧ (a.inventory o.bin d).pot = b.pot ∧
      (a.inventory o.bin d).growth = b.growth ∧ (a.inventory o.bin d).total = b.total := by
    rw [← show b.bin.reserve = b.reserve from rfl, ← show b.bin.pot = b.pot from rfl,
      ← show b.bin.growth = b.growth from rfl, ← show b.bin.total = b.total from rfl, ← old]
    unfold prepare
    split
    · cases d <;> simp [fresh,posted,LiquidityHistory.store,LiquidityHistory.register]
    · exact ⟨rfl,rfl,rfl,rfl⟩

private theorem credited {cfg : Config n} {d : Bool} {b : Side} {amount fee : Nat}
    (trace : Trace cfg a (prepare a o) [])
    (old : (prepare a o).inventory o.bin d = b.bin)
    (new : z.inventory o.bin d = (deposit b amount fee minted).bin)
    (whereAt : b.right.length = o.slot) (charge : fee ≤ amount) :
    Credited a z o d amount fee minted := by
  have selected : lookup (prepare a o) o.bin d o.slot = some b.current := by
    rw [lookup, old, ← whereAt, slot]
  have initial : position a o d = b.current := by
    have fixed := PositionIsolation.frame (k := o.bin) (i := o.slot) trace
      (by simp [PositionIsolation.Untouched]) d
    unfold position
    cases hit : lookup a o.bin d o.slot with
    | some v => exact Option.some.inj ((fixed.slot v hit).symm.trans selected)
    | none =>
      by_cases eq : b.current = ⟨0,0,0⟩
      · exact eq.symm
      · rw [fixed.source _ selected eq] at hit
        contradiction
  obtain ⟨rb,pot,g,total⟩ := amounts old
  constructor
  · rw [new,rb]
    change b.reserve + (amount - fee) + fee = _
    omega
  · rw [new,pot]; rfl
  · rw [new,g,total]; rfl
  · rw [new,total]; rfl
  · rw [lookup, new, initial, ← whereAt]
    exact slot (deposit b amount fee minted)

structure Receipt (p : Parameters n) (m : Market n) (a z : State n) (o : Order n)
    (minted : Nat) : Prop where
  caller : p.cfg.owner o.bin o.slot = o.caller
  outside : o.caller ≠ m.vault
  reserved : o.launch = true ↔ o.bin = p.cfg.initial ∧ o.slot = p.cfg.reservedSlot
  executor : o.launch = true → o.caller = p.cfg.executor ∧ o.bin = p.cfg.initial ∧
    0 < o.base ∧ 0 < o.quote ∧ o.minimum = 0
  positive : 0 < minted
  minimum : o.minimum ≤ minted
  base : AuctionSettlement.Paid a.ledger z.ledger o.caller m.vault (m.asset true) o.base
  quote : AuctionSettlement.Paid a.ledger z.ledger o.caller m.vault (m.asset false) o.quote
  frame : AuctionSettlement.Frame a.ledger z.ledger (m.asset true) (m.asset false)
  priced : ∃ price fb fq, z.cache.cache o.bin = some price ∧
    Liquidity.Market (request p a o price) ∧
    Liquidity.Admitted (request p a o price) (a.inventory o.bin true).reserve
      (a.inventory o.bin false).reserve (a.inventory o.bin true).total ⟨minted,fb,fq⟩ ∧
    Credited a z o true o.base fb minted ∧ Credited a z o false o.quote fq minted
  other : ∀ k i d, (k = o.bin → i ≠ o.slot) → PositionIsolation.Frame a z k i d

/-- The two actual ledger debits, quoted terms and both owner checkpoints
    come from a single successful execution on the original state. -/
theorem correct (prior : History p.cfg venue m a) (key : o.bin ∈ m.keys)
    (ok : execute p m a o = some (z,minted)) :
    History p.cfg venue (ensureKeys m o.bin key) z ∧ Receipt p m a z o minted := by
  obtain ⟨plan, found, gate⟩ := Option.bind_eq_some_iff.mp ok
  split at gate
  · contradiction
  rename_i outside
  obtain ⟨after, paid, eq⟩ := Option.bind_eq_some_iff.mp gate
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  have info := quoted key found
  obtain ⟨hist,trace⟩ := ready prior info outside
  have safe := (LiquidityHistory.preserved hist).sound
  obtain ⟨market,reserved,executor⟩ := LiquidityHistory.deposit_terms safe _ info.call
  have admitted := Liquidity.admission info.accepted
  obtain ⟨bl,ql,_⟩ := Liquidity.charges market admitted
  have funds : Ledger.run m.auth (prepare a o).ledger (payments m o) = some after := by
    rw [cash]; exact paid
  have chain := History.deposit hist info.row info.call info.accepted info.size outside funds
  have extended := Trace.deposit plan.terms after trace info.row info.call
  have base : Credited a (result a o plan after) o true o.base plan.terms.fb plan.terms.minted :=
    credited trace info.row.base (by simp [result,posted,LiquidityHistory.store]) info.index bl
  have quote : Credited a (result a o plan after) o false o.quote plan.terms.fq plan.terms.minted :=
    credited trace info.row.quote (by simp [result,posted,LiquidityHistory.store])
      (info.row.slot.symm.trans info.index) ql
  obtain ⟨bp,qp,frame⟩ := AuctionSettlement.legs outside m.distinct paid
  refine ⟨chain, info.index ▸ info.call.caller, outside, ?_, executor, admitted.positive,
    admitted.minimum, bp, qp, frame, ⟨_, _, _, info.call.price, market, ?_, base, quote⟩, ?_⟩
  · rw [← info.index]
    exact reserved
  · have baseInfo := amounts info.row.base
    have quoteInfo := amounts info.row.quote
    rw [baseInfo.1, quoteInfo.1, baseInfo.2.2.2]
    exact admitted
  · intro k i d diff
    apply PositionIsolation.frame extended
    simp only [PositionIsolation.Untouched, List.nil_append, List.mem_singleton, forall_eq,
      info.index]
    exact fun same => Ne.symm (diff same.symm)

/-- The returned quantity is the observed share increase in both books.
    A successful call must have spent at least one of the two assets. -/
theorem Receipt.exact (r : Receipt p m a z o minted) :
    (∀ d, (position z o d).shares = (position a o d).shares + minted) ∧
    (z.ledger.balance (m.asset true) o.caller < a.ledger.balance (m.asset true) o.caller ∨
      z.ledger.balance (m.asset false) o.caller < a.ledger.balance (m.asset false) o.caller) := by
  obtain ⟨price,fb,fq,_,market,admitted,base,quote⟩ := r.priced
  refine ⟨fun d => ?_, ?_⟩
  · cases d
    · exact quote.shares
    · exact base.shares
  · have left := r.base.1
    have right := r.quote.1
    have positive := r.positive
    apply Classical.byContradiction
    intro neither
    have x : o.base = 0 := by omega
    have y : o.quote = 0 := by omega
    obtain ⟨_,_,_,_,_,first,next⟩ := Liquidity.charges market admitted
    have zero : minted = 0 := by
      by_cases empty : (a.inventory o.bin true).total = 0
      · simpa [request,x,y,BinFees.value] using (first empty).2.2
      · simpa [request,x,y,BinFees.value] using next (Nat.pos_of_ne_zero empty)
    omega

/-! ## What the provider must fund -/

open AuctionSettlement.Projection (leg)
open TwammHistory (Granted)

def Covered (s : Ledger.State n) (user : Fin n) (asset amount : Nat) : Prop :=
  0 < amount → s.policy asset ≠ .absent ∧ amount ≤ s.balance asset user

private theorem leg_iff {auth : Ledger.Admit n} {s : Ledger.State n}
    {src dst : Fin n} {asset amount : Nat} {ops : List (Ledger.Op n)}
    (Q : Ledger.State n → Prop)
    (rest : ∀ u, (∃ t, Ledger.run auth u ops = some t) ↔ Q u ∧ Granted auth u ops)
    (fixed : ∀ u, Ledger.step auth s ⟨asset,.transfer src dst amount⟩ = some u → (Q u ↔ Q s)) :
    (∃ t, Ledger.run auth s (leg src dst asset amount ++ ops) = some t) ↔
      Covered s src asset amount ∧ Q s ∧ Granted auth s (leg src dst asset amount ++ ops) := by
  by_cases pos : 0 < amount
  · let op : Ledger.Op n := ⟨asset,.transfer src dst amount⟩
    have step : (∃ u, Ledger.step auth s op = some u) ↔
        auth s op = true ∧ Covered s src asset amount := by
      simp [op, Ledger.step, Ledger.allowed, pos, Covered]
    rw [leg, ite_eq_left pos, List.singleton_append, Granted]
    constructor
    · rintro ⟨t, ok⟩
      obtain ⟨u, first, tail⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨paid, enough⟩ := step.mp ⟨_,first⟩
      obtain ⟨q, allow⟩ := (rest u).mp ⟨_,tail⟩
      refine ⟨enough, (fixed u first).mp q, paid, ?_⟩
      intro v eq
      rw [first] at eq
      cases eq
      exact allow
    · rintro ⟨enough, q, allow, grants⟩
      obtain ⟨u, first⟩ := step.mpr ⟨allow, enough⟩
      obtain ⟨t, tail⟩ := (rest u).mpr ⟨(fixed u first).mpr q, grants u first⟩
      exact ⟨t,Option.bind_eq_some_iff.mpr ⟨_, first, tail⟩⟩
  · simpa [leg,pos,Covered] using rest s

def Funded (m : Market n) (a : State n) (o : Order n) : Prop :=
  o.caller ≠ m.vault ∧ Covered a.ledger o.caller (m.asset true) o.base ∧
  Covered a.ledger o.caller (m.asset false) o.quote ∧ Granted m.auth a.ledger (payments m o)

private theorem pair_iff :
    (∃ after, Ledger.run m.auth a.ledger (payments m o) = some after) ↔
      Covered a.ledger o.caller (m.asset true) o.base ∧
      Covered a.ledger o.caller (m.asset false) o.quote ∧
      Granted m.auth a.ledger (payments m o) := by
  unfold payments pair
  apply leg_iff (fun s => Covered s o.caller (m.asset false) o.quote)
  · intro u
    have second := leg_iff (auth := m.auth) (s := u)
      (src := o.caller) (dst := m.vault) (asset := m.asset false) (amount := o.quote)
      (ops := []) (fun _ => True) (by simp [Ledger.run,Granted]) (by simp)
    simpa only [List.append_nil, true_and] using second
  · intro u first
    obtain ⟨pol, _, bal⟩ := Ledger.frame first _ m.distinct.symm
    simp [Covered, pol, bal]

/-- For any accepted quote, opening balances suffice. Host permission for
    the second transfer is needed at the actual intermediate ledger. -/
theorem succeeds :
    (∃ z, execute p m a o = some (z,minted)) ↔
      (∃ plan, preview p a o = some plan ∧ plan.terms.minted = minted) ∧ Funded m a o := by
  constructor
  · rintro ⟨z, ok⟩
    obtain ⟨plan, found, gate⟩ := Option.bind_eq_some_iff.mp ok
    split at gate
    · contradiction
    rename_i outside
    obtain ⟨after, paid, eq⟩ := Option.bind_eq_some_iff.mp gate
    exact ⟨⟨plan, found, (Prod.mk.inj (Option.some.inj eq)).2⟩, outside,
      pair_iff.mp ⟨after, paid⟩⟩
  · rintro ⟨⟨plan, found, rfl⟩, outside, balance⟩
    obtain ⟨after, paid⟩ := pair_iff.mpr balance
    refine ⟨result a o plan after, ?_⟩
    simp [execute, applyPlan, found, outside, paid]

theorem rejected (key : o.bin ∈ m.keys) :
    commit p m a o = (a,0) ↔ preview p a o = none ∨ ¬ Funded m a o := by
  unfold commit
  cases ok : execute p m a o with
  | none =>
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    cases found : preview p a o with
    | none => exact Or.inl rfl
    | some plan =>
      right
      intro funds
      obtain ⟨z, success⟩ := (succeeds (minted := plan.terms.minted)).mpr
        ⟨⟨plan,found,rfl⟩,funds⟩
      rw [ok] at success
      contradiction
  | some out =>
    obtain ⟨z,minted⟩ := out
    obtain ⟨⟨plan, found, eq⟩, funds⟩ := succeeds.mp ⟨z,ok⟩
    have pos := (Liquidity.admission (quoted key found).accepted).positive
    rw [eq] at pos
    simp [found, funds, Nat.ne_of_gt pos]

end SoraSwap.DepositHistory
