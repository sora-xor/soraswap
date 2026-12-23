/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeClauses
import SoraSwap.Settlement

/-!
Consecutive successful calls on one initialized bridge. The authority is
the actual caller at each step. Every postcondition refers to the same
two snapshots of the registry, settlement maps and queued ledger.
-/
namespace SoraSwap.BridgePublic

inductive Event (n : Nat) where
  | rotate (actor proof : Fin n)
  | enable (actor : Fin n) (flag : Int)
  | register (actor : Fin n) (key : Nat) (asset : Ledger.Asset) (domain decimals : Int)
  | bind (actor : Fin n) (key : Nat) (vault : Fin n)
  | activate (actor : Fin n) (route key : Nat) (remote : Int)
  | govern (actor : Fin n) (message route key : Nat) (remote : Int)
  | pause (actor : Fin n) (route : Nat)
  | resume (actor : Fin n) (route : Nat)
  | freeze (actor : Fin n) (key : Nat)
  | lift (actor : Fin n) (key : Nat)
  | send (actor : Fin n) (route transfer recipient : Nat) (amount result : Int)
  | receive (actor : Fin n) (route message : Nat) (recipient : Fin n) (amount : Int)

variable {n : Nat}

inductive Step (s t : View n) : Event n → Prop where
  | rotate {a p} (h : Rotate s t a p) : Step s t (.rotate a p)
  | enable {a f} (h : Enable s t a f) : Step s t (.enable a f)
  | register {a k c d z} (h : Register s t a k c d z) : Step s t (.register a k c d z)
  | bind {a k v} (h : Bind s t a k v) : Step s t (.bind a k v)
  | activate {a r k d} (h : Activate s t a r k d) : Step s t (.activate a r k d)
  | govern {a m r k d} (h : Govern s t a m r k d) : Step s t (.govern a m r k d)
  | pause {a r} (h : Pause s t a r) : Step s t (.pause a r)
  | resume {a r} (h : Resume s t a r) : Step s t (.resume a r)
  | freeze {a k} (h : Freeze s t a k) : Step s t (.freeze a k)
  | lift {a k} (h : Lift s t a k) : Step s t (.lift a k)
  | send {a r i dst q nonce} (h : Send s t a r i dst q nonce) : Step s t (.send a r i dst q nonce)
  | receive {a r i dst q} (h : Receive s t a r i dst q) : Step s t (.receive a r i dst q)

inductive Trace : View n → List (Event n) → View n → Prop where
  | nil {s} : Trace s [] s
  | cons {s t u e es} (step : Step s t e) (tail : Trace t es u) : Trace s (e :: es) u

variable {s t u : View n} {e : Event n} {es : List (Event n)}
  {r k i j : Nat} {a b x : Fin n} {q d z : Int} {c : Ledger.Asset}

theorem Step.permanent (step : Step s t e) : Permanent s t := by
  cases step <;> rename_i h <;> exact h.toPermanent

theorem Permanent.trans (p : Permanent s t) (q : Permanent t u) : Permanent s u := by
  constructor
  · obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := p.constants
    obtain ⟨⟨⟨⟨f,g⟩,h⟩,i⟩,j⟩ := q.constants
    exact ⟨⟨⟨⟨f.trans a,g.trans b⟩,h.trans c⟩,i.trans d⟩,j.trans e⟩
  · intro k existsAt
    obtain ⟨⟨⟨x,b⟩,c⟩,d⟩ := p.listed k existsAt
    obtain ⟨⟨⟨y,f⟩,g⟩,h⟩ := q.listed k x
    exact ⟨⟨⟨y,f.trans b⟩,g.trans c⟩,h.trans d⟩
  · intro k existsAt
    obtain ⟨x,b⟩ := p.bound k existsAt
    obtain ⟨y,c⟩ := q.bound k x
    exact ⟨y,c.trans b⟩
  · intro r existsAt
    obtain ⟨⟨⟨⟨⟨⟨⟨x,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,h⟩ := p.routes r existsAt
    obtain ⟨⟨⟨⟨⟨⟨⟨y,l⟩,m⟩,o⟩,v⟩,w⟩,j⟩,a⟩ := q.routes r x
    exact ⟨⟨⟨⟨⟨⟨⟨y,l.trans b⟩,m.trans c⟩,o.trans d⟩,v.trans e⟩,w.trans f⟩,j.trans g⟩,a.trans h⟩
  · intro i existsAt
    obtain ⟨⟨⟨⟨⟨⟨x,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := p.sent i existsAt
    obtain ⟨⟨⟨⟨⟨⟨y,l⟩,m⟩,o⟩,v⟩,w⟩,j⟩ := q.sent i x
    exact ⟨⟨⟨⟨⟨⟨y,l.trans b⟩,m.trans c⟩,o.trans d⟩,v.trans e⟩,w.trans f⟩,j.trans g⟩
  · exact fun i used => q.used i (p.used i used)

theorem Trace.permanent (h : Trace s es t) : Permanent s t := by
  induction h with
  | nil => constructor <;> simp
  | cons step _ ih => exact step.permanent.trans ih

structure Linked (s : View n) (r : Nat) : Prop where
  listed : s.hasAsset (s.key r) = true
  bound : s.bound (s.key r) = true
  coin : s.coin r = s.asset (s.key r)
  custody : s.custody r = s.vault (s.key r)
  remote : 0 < s.remote r

structure Ready (s : View n) : Prop where
  domains : ∀ k, s.hasAsset k = true → 0 ≤ s.home k
  linked : ∀ r, s.existsRoute r = true → Linked s r
  nonce : ∀ r, 1 ≤ s.nextNonce r
  locked : ∀ k, 0 ≤ s.locked k
  localKey : ∀ k, 0 < s.locked k → s.hasAsset k = true ∧ s.bound k = true ∧ s.home k = 0

theorem Init.ready {a' : Fin n} (h : Init s t a c b q x a') : Ready t := by
  exact ⟨fun k listed => False.elim ((h.assets k).1 listed),
    fun r route => False.elim ((h.routes r).1 route),
    fun r => Int.le_of_eq (h.reserve r).2.symm,fun k => Int.le_of_eq (h.reserve k).1.symm,
    fun k pos => False.elim ((Int.ne_of_gt pos) (h.reserve k).1)⟩

theorem Linked.keep (h : Linked s r) (existsAt : s.existsRoute r = true)
    (p : Permanent s t) : Linked t r := by
  obtain ⟨⟨⟨⟨⟨⟨⟨_,key⟩,coin⟩,vault⟩,remote⟩,_⟩,_⟩,_⟩ := p.routes r existsAt
  obtain ⟨⟨⟨listed,asset⟩,_⟩,_⟩ := p.listed _ h.listed
  obtain ⟨bound,custody⟩ := p.bound _ h.bound
  constructor <;> simp only [key,coin,vault,remote,asset,custody,listed,bound,h.coin,h.custody,h.remote]

theorem Step.domains (step : Step s t e) (prior : Ready s) (k : Nat)
    (listed : t.hasAsset k = true) : 0 ≤ t.home k := by
  by_cases old : s.hasAsset k = true
  · rw [(step.permanent.listed k old).1.2]
    exact prior.domains k old
  cases step <;> rename_i h
  all_goals try exact False.elim (old ((h.entries k).mp listed))
  rename_i who key coin home places
  by_cases same : k = key
  · subst k
    rw [h.domain]
    exact h.admitted.1.1.2
  exact False.elim (old ((h.entries k same).mp listed))

theorem Step.linked (step : Step s t e) (prior : Ready s) (r : Nat)
    (route : t.existsRoute r = true) : Linked t r := by
  by_cases old : s.existsRoute r = true
  · exact (prior.linked r old).keep old step.permanent
  cases step <;> rename_i h
  all_goals try exact False.elim (old ((h.keys r).mp route))
  all_goals
    have same : r = _ := Classical.byContradiction fun ne => old ((h.keys r ne).mp route)
    rw [same]
    obtain ⟨present,bound⟩ := h.present
    obtain ⟨coin,vault⟩ := h.asset
    exact ⟨by rw [h.created.2]; exact present,by rw [h.created.2]; exact bound,
      by rw [h.created.2]; exact coin,by rw [h.created.2]; exact vault,
      by rw [h.domain.2]; exact h.domain.1⟩

theorem Step.nonce (step : Step s t e) (r : Nat) : s.nextNonce r ≤ t.nextNonce r := by
  cases step <;> rename_i h
  all_goals try exact Int.le_of_eq (h.nonces r).symm
  rename_i who route id recipient amount result
  by_cases same : r = route
  · subst r
    rw [h.nextNonce,h.nonce]
    omega
  exact Int.le_of_eq (h.nonces r same).symm

theorem Step.reserve (step : Step s t e) (prior : Ready s) (k : Nat) :
    0 ≤ t.locked k ∧
    (0 < t.locked k → t.hasAsset k = true ∧ t.bound k = true ∧ t.home k = 0) := by
  have old := prior.locked k
  have keep : t.locked k = s.locked k → 0 ≤ t.locked k ∧
      (0 < t.locked k → t.hasAsset k = true ∧ t.bound k = true ∧ t.home k = 0) := by
    intro eq
    rw [eq]
    refine ⟨old, fun pos => ?_⟩
    obtain ⟨listed,bound,home⟩ := prior.localKey k pos
    obtain ⟨⟨⟨entry,_⟩,domain⟩,_⟩ := step.permanent.listed k listed
    exact ⟨entry,(step.permanent.bound k bound).1,domain.trans home⟩
  cases step <;> rename_i h
  all_goals try exact keep (h.reserves k)
  case' send who route id dst amount result => skip
  case' receive who route id dst amount => skip
  all_goals
    have active := h.active.1
    have linked := (prior.linked _ active).keep active h.toPermanent
    have key := (h.routes _ active).1.1.1.1.1.1.2
    by_cases other : k ≠ t.key route
    · exact keep (h.reserves k other)
    have selected := Classical.byContradiction other
    subst k
    have eq := h.lock
    rw [← key] at eq
    by_cases localKey : t.home (t.key route) = 0
    · rw [ite_eq_left localKey] at eq
      have pos := h.safe.2
      first
      | have cap := h.cap localKey
        rw [← key] at cap
        exact ⟨by omega,fun _ => ⟨linked.listed,linked.bound,localKey⟩⟩
      | exact ⟨by omega,fun _ => ⟨linked.listed,linked.bound,localKey⟩⟩
    · rw [ite_eq_right localKey] at eq
      exact keep (by omega)

theorem Step.ready (step : Step s t e) (prior : Ready s) : Ready t :=
  ⟨step.domains prior,step.linked prior,fun r => Int.le_trans (prior.nonce r) (step.nonce r),
   fun k => (step.reserve prior k).1,fun k => (step.reserve prior k).2⟩

theorem Trace.ready (h : Trace s es t) (prior : Ready s) : Ready t := by
  induction h with
  | nil => exact prior
  | cons step _ ih => exact ih (step.ready prior)

end SoraSwap.BridgePublic
