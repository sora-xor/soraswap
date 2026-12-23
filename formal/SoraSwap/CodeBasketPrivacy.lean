/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBasketApproval
import SoraSwap.PrivateCoverage

/-!
Disclosure boundary for the complete stateful result. The staged
receipt includes accounts, assets, amounts and storage writes. It
excludes the ledger, the key, frame contents and ghost custody.
A successful ledger commit adds a visible admission decision.
-/
namespace SoraSwap.CodeBasketPrivacy
open CodeBasketEval (Receipt stage run expected)
open CodeBasketTable (Checked)
open CodePolicy (Loaded)
open CodeQuoteEval (Table Scales)
open N3xExecution.Projection

variable {n : Nat} {x y : Loaded} {c : Config n} {sc : Nat → Option Nat}

def clear (l : N3x.Leg) := {l with custody := 0}

def publicBook (s : Book) :=
  {s with basket := ⟨clear s.basket.a,clear s.basket.b,clear s.basket.c,s.basket.total⟩}

def publicConfig (c : Config n) :=
  {c with hub := {c.hub with surplus := fun _ => 0}}

def publicContext (c : Config n) (ctx : Context n) :=
  {ctx with auth := fun _ _ => false, readable := fun _ => scales c.hub ctx}

def projection (c : Config n) (ctx : Context n) (s : Book) :=
  (publicConfig c,publicContext c ctx,publicBook s)

def receipt (k : Input n) (p : Config n × Context n × Book) :=
  (prepare p.1 p.2.1 p.2.2 k).map (expected k)

theorem available (c : Config n) (ctx : Context n) :
    scales (publicConfig c).hub (publicContext c ctx) = scales c.hub ctx := by
  simp only [scales,publicContext,Bool.and_self]

theorem map_guard (k : Input n) (p : Prop) [Decidable p] (plan : Plan n) :
    (if p then some plan else none).map (expected k) =
      if p then some (expected k plan) else none := by split <;> rfl

theorem projected (c : Config n) (ctx : Context n) (s : Book) (k : Input n) :
    receipt k (projection c ctx s) = (prepare c ctx s k).map (expected k) := by
  have mint (a b z : Nat) : quoteMint (publicConfig c) (publicContext c ctx) (publicBook s) a b z =
      quoteMint c ctx s a b z := by simp only [quoteMint,available]; rfl
  have burn (q : Nat) : quoteRedeem (publicConfig c) (publicContext c ctx) (publicBook s) q =
      quoteRedeem c ctx s q := by
    simp only [quoteRedeem,quoteAssets,available]
    rfl
  cases k <;> simp only [receipt,projection,prepare,mint,burn] <;>
    erw [map_guard,map_guard] <;> rfl

theorem independent (ok : Checked x) (c : Privacy.Secrets → Config n)
    (ctx : Privacy.Secrets → Context n) (s : Privacy.Secrets → Book)
    (sc : Privacy.Secrets → Nat → Option Nat) (t : Privacy.Secrets → Table)
    (precision : ∀ i, Scales (c i) (sc i))
    (same : ∀ i j, projection (c i) (ctx i) (s i) = projection (c j) (ctx j) (s j)) :
    ∀ i j d e k, stage x.file (c i) (ctx i) (s i) (sc i) (t i) d k =
      stage x.file (c j) (ctx j) (s j) (sc j) (t j) e k := by
  intro i j d e k
  rw [CodeBasketPrograms.refinement ok (precision i),CodeBasketPrograms.refinement ok (precision j),
    ← projected,← projected,same i j]

def visible (o : Option (Receipt n × Ledger.State n)) := o.map Prod.fst

theorem admission {a b : Context n} {l m : Ledger.State n} {s : Book} {t u : Table}
    {d e : Nat} {k : Input n}
    (staged : stage x.file c a s sc t d k = stage y.file c b s sc u e k)
    (decision : ∀ r, stage y.file c b s sc u e k = some r →
      (Ledger.run a.auth l r.ops).isSome = (Ledger.run b.auth m r.ops).isSome) :
    visible (run x.file c a s l sc t d k) = visible (run y.file c b s m sc u e k) := by
  unfold run visible
  rw [staged]
  cases h : stage y.file c b s sc u e k with
  | none => rfl
  | some r =>
    have same := decision r h
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases ha : Ledger.run a.auth l r.ops <;> cases hb : Ledger.run b.auth m r.ops <;>
      simp [ha,hb] at same ⊢

end SoraSwap.CodeBasketPrivacy
