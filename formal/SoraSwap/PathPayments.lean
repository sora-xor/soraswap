/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PathJournal

/-!
Narrow the abstract path counts using the quoted operation builder.
A completed TWAMM route contributes exactly four transfers. Index the
completed routes separately from configuration probes and quotes.
-/
namespace SoraSwap.PathPayments
open Ledger (Op)
open TwammReplay (Host Entry transfers)
open TwammOnline (effects routed)
open SourceBatch (Inputs)
open AssetIntent (Ticket)
open SwapIntent (Route)

structure Fill where
  base : Bool
  input : Nat
  minimum : Nat
  paid : Nat
  deriving DecidableEq

def fill : Entry → Option Fill
  | (.route d q low,some (.amount p)) => some ⟨d,q,low,p⟩
  | _ => none

def fills (es : List Entry) := es.filterMap fill

variable {n : Nat} {h : Host n} {es : List Entry} {ops : List (Op n)}
  {env : Inputs n} {t : Ticket}

def legs (h : Host n) (f : Fill) := transfers h f.base f.input f.paid

theorem four (h : Host n) (f : Fill) : (legs h f).length = 4 :=
  rfl

theorem count (es : List Entry) : (fills es).length = (es.filter routed).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold fills at *
    rcases e with ⟨(_ | ⟨_,_,_⟩ | ⟨_,_,_⟩), (_ | (⟨_⟩ | ⟨_⟩))⟩ <;>
      simp [List.filterMap_cons,List.filter_cons,fill,routed,ih]

theorem flatten (h : Host n) (es : List Entry) :
    es.flatMap (effects h) = (fills es).flatMap (legs h) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold fills at *
    rcases e with ⟨(_ | ⟨_,_,_⟩ | ⟨_,_,_⟩), (_ | (⟨_⟩ | ⟨_⟩))⟩ <;>
      simp [List.filterMap_cons,fill,effects,ih,legs]

theorem length (h : Host n) (fs : List Fill) :
    (fs.flatMap (legs h)).length = 4 * fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih => rw [List.flatMap_cons,List.length_append,four,ih,List.length_cons]; omega

theorem atLeg (h : Host n) (fs : List Fill) (j k : Nat) (bound : k < 4) :
    (fs.flatMap (legs h))[4*j + k]? = fs[j]?.bind fun f => (legs h f)[k]? := by
  induction fs generalizing j with
  | nil => simp
  | cons f fs ih =>
    rw [List.flatMap_cons]
    cases j with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,List.getElem?_append_left (by rw [four]; exact bound)]
      rfl
    | succ j =>
      rw [List.getElem?_append_right (by rw [four]; omega),four,
        show 4*(j+1)+k-4 = 4*j+k by omega,ih,List.getElem?_cons_succ]

theorem indexed (word : ops = es.flatMap (effects h)) (i : Nat) :
    ops[i]? = (fills es)[i/4]?.bind fun f => (legs h f)[i%4]? := by
  have eq := atLeg h (fills es) (i/4) (i%4) (by omega)
  rw [show 4*(i/4)+i%4 = i by omega] at eq
  rw [word,flatten,eq]

def Tick (env : Inputs n) (t : Ticket) (ops : List (Op n)) :=
  ∃ x p, env.tick t = some x ∧ t.address = x.manager.address ∧ x.manager.assetOps t = true ∧
    x.state.slot ≤ x.manager.now t ∧
    TwammIndexed.prepare x.state (x.manager.now t) = .ready p ∧ p.ops = ops ∧
    ops.length = 4 * (fills p.entries).length ∧ (fills p.entries).length ≤ 64 ∧
    (∀ i, ops[i]? = (fills p.entries)[i/4]?.bind fun f => (legs x.manager.host f)[i%4]?) ∧
    (TwammIndexed.Ready x.manager x.state →
      (fills p.entries).length = TwammTick.Projection.processed
        (TwammOnline.observed x.manager.host x.state.scan (x.manager.now t) p) (x.manager.now t))

theorem tick (name : t.signature.root = AmountRoute.root)
    (size : PathIntervals.Has (PathCounts.expected t.signature.root) ops.length)
    (quoted : SourceBatch.quote env.model env.users env.resolve env.tick t = some ops) :
    Tick env t ops := by
  have cap : PathCounts.expected AmountRoute.root = [(0,0),(2,256)] := by decide +kernel
  rw [name,cap,PathIntervals.cons,PathIntervals.cons] at size
  have limit : ops.length ≤ 256 := by
    rcases size with h | h | ⟨_,mem,_⟩
    · exact Nat.le_trans h.2 (by decide)
    · exact h.2
    · contradiction
  rw [SourceBatch.quote,ite_eq_left name] at quoted
  obtain ⟨x,atTick,priced⟩ := Option.bind_eq_some_iff.mp quoted
  dsimp only at priced
  split at priced
  · rename_i ready
    split at priced
    · rename_i p prepared
      cases Option.some.inj priced
      have queue := TwammOnline.queue prepared
      have len := congrArg List.length (queue.trans (flatten x.manager.host p.entries))
      rw [length] at len
      refine ⟨x,p,atTick,ready.1,ready.2.1,ready.2.2,prepared,rfl,len,by omega,indexed queue,?_⟩
      intro good
      rw [count]
      exact TwammOnline.processed_count good.snapshot prepared
    · contradiction
  contradiction

def Swap (env : Inputs n) (t : Ticket) (ops : List (Op n)) (r : Route) :=
  ∃ q, SwapIntent.price (env.model.pool t) r env.users env.resolve t = some q ∧
    SwapIntent.instructions (env.model.pool t) r q = ops ∧
    ops.length = (if r.via then 4 else 2)

theorem swap (r : Route) (name : t.signature.root = r.name)
    (quoted : SourceBatch.quote env.model env.users env.resolve env.tick t = some ops) :
    Swap env t ops r := by
  have different : r.name ≠ AmountRoute.root := by cases r <;> decide +kernel
  rw [SourceBatch.quote,name,ite_eq_right different,SwapIntent.named] at quoted
  obtain ⟨q,price,rfl⟩ := Option.map_eq_some_iff.mp quoted
  exact ⟨q,price,rfl,by cases r <;> rfl⟩

/-- Every entrypoint is checked against both the source operands and
    the count policy. The six swap variants and the tick also carry
    their tighter bounds and leg order from the price calculation. -/
def Checked (entries : List AssetAccess.Entry) (table : List AssetPath.Rule)
    (fs : List AssetBinding.Function) :=
  ∀ {n : Nat} (env : Inputs n), env.model.entries = entries → env.model.table = table →
    env.model.functions = fs → ∀ k req ops, SourceBatch.predict env k req = some ops →
    ∃ t r, SourceValidity.Result env k req ops t r ∧
      PathCounts.permits t.signature.root (AssetPath.kinds ops) = true ∧
      PathIntervals.Has (PathCounts.expected t.signature.root) ops.length ∧
      (t.signature.root = AmountRoute.root → Tick env t ops) ∧
      ∀ route : Route, t.signature.root = route.name → Swap env t ops route

theorem verified {entries : List AssetAccess.Entry} {table : List AssetPath.Rule}
    {fs : List AssetBinding.Function} (counts : PathCounts.Checked entries table)
    (valid : SourceValidity.Checked entries table fs) :
    Checked entries table fs := by
  intro n env entriesEq tableEq fsEq k req ops yes
  obtain ⟨t,r,result,ok,size⟩ := PathJournal.predict counts valid entriesEq tableEq fsEq yes
  exact ⟨t,r,result,ok,size,fun name => tick name size result.parsed.priced,
    fun route name => swap route name result.parsed.priced⟩

end SoraSwap.PathPayments
