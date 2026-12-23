/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.LifeCoverage

/-! Locate the live token at the exact signed host operation. Its
origin is either the opening table or a unique earlier registration. -/
namespace SoraSwap.LifeHistory
open StateRoot (Bytes)
open LifeClock (Capture)
open LifeRun (Row endState issue)
open LifeCoverage (context grid rows Verified)
open LifeBlock (before)
open LifeOnce (births)
open SignerTimeline (Population)
open PurposeContract (Data)
open MultiSigner (Call)
open QuantityFact (Fact monetary)
open QuantitySource (Entry)
open QuantityTape (count registrations)
open EffectAudit (batches)
open SignerAudit (inputs)
open PurposePlan (Policy)
open Ledger (State Op)

variable {n : Nat} {pop : Population}

def prior (c : Data pop n) (b : Capture) (i h : Nat) := before (grid c b) i h

def Origin (c : Data pop n) (b : Capture) (i h : Nat) (key token : Bytes) :=
  (c.e.tokens.initial.image key = some token ∧ births key (rows c b) = []) ∨
  (c.e.tokens.initial.image key = none ∧
    ∃ l a t r, prior c b i h = l ++ a :: r ∧ a.key = key ∧ a.action = .birth t ∧
      issue (context c b) a t = token ∧ births key (rows c b) = [(a,t)])

structure Live (c : Data pop n) (b : Capture) (i h : Nat) (y : Entry) (raw : Fact Bytes) : Prop where
  source : c.e.source[i]? = some y
  position : ∃ tail, rows c b = prior c b i h ++
    ⟨y.index,y.identity,h,raw.definition,.payment raw.ordinal raw.incarnation⟩ :: tail
  current : endState (context c b) c.e.tokens.initial.image (prior c b i h) raw.definition =
    some raw.incarnation
  final : c.e.tokens.final.image raw.definition = some raw.incarnation
  valid : LifeCodec.uuid raw.definition = true ∧ LifeCodec.token raw.incarnation = true
  origin : Origin c b i h raw.definition raw.incarnation

structure Birth (c : Data pop n) (b : Capture) (i h rank : Nat) (y : Entry)
    (p : Policy) (key : Bytes) (t : Nat) : Prop where
  source : c.e.source[i]? = some y
  trace : ∃ tr, b.traces[i]? = some tr ∧ tr.identity = y.identity ∧
    tr.seeds[t]? = some ⟨t,some ⟨h,key⟩⟩
  header : p.header = some b.header
  approved : p.ordinals[rank]? = some t
  bound : t+1 < 256^8
  position : ∃ tail, rows c b = prior c b i h ++ ⟨y.index,y.identity,h,key,.birth t⟩ :: tail
  fresh : c.e.tokens.initial.image key = none
  token : c.e.tokens.final.image key = some
    (QuantityLifecycle.derive c.pin.network (QuantityLifecycle.aid key) b.header.val y.identity t)
  unique : births key (rows c b) = [(⟨y.index,y.identity,h,key,.birth t⟩,t)]

variable {c : Data pop n} {b : Capture} {i j : Nat} {x : Call n} {y : Entry} {p : Policy}
  {l r : List (Op n)} {o : Op n} {raw : Fact Bytes} {f : Fact Nat} {s u : State n}

theorem fields {plan : QuantitySource.Plan}
    (paid : QuantityTape.Paid c.r.keys c.e.tokens plan y s u o j raw f) :
    monetary o = true ∧ raw.definition = c.r.keys.definition o.asset := by
  have key := (QuantityFact.original paid.original).2.2.1
  have ex := paid.exact
  cases o with
  | mk a action =>
    cases action <;> try contradiction
    all_goals
      cases Option.some.inj ex
      exact ⟨rfl,key⟩

theorem payment {plan : QuantitySource.Plan} (pass : Verified c b)
    (call : (batches c.s (inputs c.xs))[i]? = some x) (source : c.e.source[i]? = some y)
    (ops : x.inv.ops = l ++ o :: r) (ordinal : count l = j)
    (paid : QuantityTape.Paid c.r.keys c.e.tokens plan y s u o j raw f) :
    Live c b i l.length y raw := by
  subst j
  obtain ⟨tr,_,_,atCall⟩ := LifeBlock.selected pass.clock call source
  obtain ⟨money,key⟩ := fields (c := c) paid
  have placed := LifeColumn.payment c.r.keys tr ops money paid.effect key paid.ordinal
  rw [← key,← paid.ordinal] at placed
  obtain ⟨tail,eq⟩ := LifeBlock.placed atCall placed
  have run := pass.steps
  change rows c b = prior c b i l.length ++ _ at eq
  rw [eq] at run
  refine ⟨source,⟨tail,eq⟩,(LifeRun.paid run rfl).1,?_,?_,?_⟩
  · rw [key]; exact paid.current
  · exact LifeCodec.wellFormed pass.closing (by rw [key]; exact paid.current)
  · unfold Origin
    rw [eq]
    exact LifeOnce.previous run rfl

theorem registration (pass : Verified c b)
    (call : (batches c.s (inputs c.xs))[i]? = some x) (source : c.e.source[i]? = some y)
    (ops : x.inv.ops = l ++ o :: r) (reg : monetary o = false)
    (policy : PurposePlan.lookup c.rules x = some p) :
    ∃ time, Birth c b i l.length (registrations l) y p (c.r.keys.definition o.asset) time := by
  obtain ⟨tr,trace,check,atCall⟩ := LifeBlock.selected pass.clock call source
  obtain ⟨time,header,rank,atSeed,bound,atHost⟩ := LifeColumn.registration check ops reg policy
  obtain ⟨tail,eq⟩ := LifeBlock.placed atCall atHost
  have name := (of_decide_eq_true (Bool.and_eq_true_iff.mp check.clock).2).1
  obtain ⟨_,fresh,token,_,only⟩ := LifeCoverage.installed pass eq rfl
  exact ⟨time,source,⟨tr,trace,name,atSeed⟩,header,rank,bound,⟨tail,eq⟩,fresh,token,only⟩

end SoraSwap.LifeHistory
