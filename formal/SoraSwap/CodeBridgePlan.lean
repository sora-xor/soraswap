/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBridgePost

/-! A public call proposes exactly the ledger operation and writes of
the local settlement model iff its contract guards permit the call. -/
namespace SoraSwap.CodeBridgePlan
open Settlement (Registry State Controls Call operation record permitted)
open CodeBridgeDecode (Proposal)
open CodeBridgeStore (relay)
open CodeBridgeSelect (Encoding select stored opening outbound inbound)
open CodeBridgePost (moved burned minted released retired current)
open CodeBridgeSpec (spec)

variable {n : Nat}

def result (s : State n) (e : Call n) :=
  if e.outgoing then some (s.nextNonce e.route) else none

def proposal (c : Registry n) (s : State n) (e : Call n) : Proposal n (State n) :=
  ⟨operation c e,(fun l => record c s e l),result s e⟩

def expected (c : Registry n) (p : Controls n) (s : State n) (e : Call n) :=
  if permitted c p s e then some (proposal c s e) else none

variable (z : Encoding) (c : Registry n) (p : Controls n) (s : State n)
  (r i q : Nat) (a u : Fin n) (dest : Nat)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem denied (e : Call n) (b : Bool) (why : CodeBridgeMachine.Denial) :
    relay c s e (spec (.denied b why)) = none := by
  cases why <;> rfl

def live (c : Registry n) (p : Controls n) (r : Nat) :=
  p.registered r = true ∧ p.enabled r = true ∧ p.paused (c.asset (c.key r)) = false

instance (c : Registry n) (p : Controls n) (r : Nat) : Decidable (live c p r) := by
  unfold live; infer_instance

theorem controls (b : Encoding) (e : Call n) (path : CodeBridgeMachine.Path) :
    relay c s e (spec ((opening b c p e).getD path)) =
      if live c p e.route then relay c s e (spec path) else none := by
  simp only [opening,live]
  by_cases h : p.registered e.route = true <;>
    by_cases k : p.enabled e.route = true <;>
    by_cases a : p.paused (c.asset (c.key e.route)) = true <;> simp [h,k,a,denied]

theorem sent :
    let e : Call n := ⟨r,i,q,.send a dest⟩
    relay c s e (spec (select z c p s e)) = expected c p s e := by
  intro e
  simp only [e,select,controls,expected,permitted]
  by_cases active : live c p r
  · obtain ⟨existsAt,enabled,clear⟩ := active
    simp only [live,existsAt,enabled,clear,Bool.not_false,Bool.true_and,
      true_and,↓reduceIte,outbound]
    cases hit : s.outbound i with
    | some row => simp; rfl
    | none =>
      by_cases amount : q = 0
      · subst q; rfl
      have pos := Nat.pos_of_ne_zero amount
      simp only [amount,pos,decide_true,Option.isSome_none,Option.isNone_none,
        Bool.false_eq_true,↓reduceIte,Bool.true_and]
      by_cases foreign : c.homeDomain (c.key r) ≠ 0
      · simp [foreign,burned,proposal,result,operation,record,Call.outgoing,stored,
          current,CodeBridgePost.outgoing]
        funext l; congr 1; funext j; split <;> simp_all
      · have home := Classical.byContradiction foreign
        by_cases same : a = c.vault (c.key r)
        · simp [home,same]; rfl
        · simp [home,same,moved,proposal,result,operation,record,Call.outgoing,stored,
            current,CodeBridgePost.outgoing]
          funext l; congr 1 <;> funext j <;> try unfold CodeBridgePost.add
          all_goals split <;> simp_all
  · simp [active]
    unfold live at active
    grind

theorem received :
    let e : Call n := ⟨r,i,q,.receive a u⟩
    relay c s e (spec (select z c p s e)) = expected c p s e := by
  intro e
  simp only [e,select,expected,permitted]
  by_cases proof : a = p.proofAuthority
  · subst a
    simp only [ne_eq,not_true_eq_false,↓reduceIte,controls,beq_self_eq_true,Bool.true_and]
    by_cases active : live c p r
    · obtain ⟨existsAt,enabled,clear⟩ := active
      simp only [live,existsAt,enabled,clear,Bool.not_false,Bool.true_and,
        true_and,↓reduceIte,inbound]
      by_cases amount : q = 0
      · subst q; rfl
      have pos := Nat.pos_of_ne_zero amount
      simp only [amount,pos,decide_true,↓reduceIte,Bool.true_and]
      cases used : s.consumed i with
      | true => rfl
      | false =>
        by_cases foreign : c.homeDomain (c.key r) ≠ 0
        · simp [foreign,minted,proposal,result,operation,record,Call.outgoing,
            CodeBridgePost.inbound]
        · have home := Classical.byContradiction foreign
          by_cases funds : s.locked (c.key r) < q
          · simp [home,funds,Nat.not_le_of_lt funds]; rfl
          · by_cases same : u = c.vault (c.key r)
            · simp [home,funds,Nat.le_of_not_gt funds,same,retired,proposal,result,operation,
                record,Call.outgoing,CodeBridgePost.inbound]
              funext l; congr 1; funext j; unfold CodeBridgePost.sub; split <;> simp_all
            · simp [home,funds,Nat.le_of_not_gt funds,same,released,proposal,result,operation,
                record,Call.outgoing,CodeBridgePost.inbound]
              funext l; congr 1; funext j; unfold CodeBridgePost.sub; split <;> simp_all
    · simp [active]
      unfold live at active
      grind
  · simp [proof]; rfl

theorem proposed (e : Call n) :
    relay c s e (spec (select z c p s e)) = expected c p s e := by
  cases e with
  | mk r i q dir =>
    cases dir with
    | send => exact sent _ _ _ _ _ _ _ _ _
    | receive => exact received _ _ _ _ _ _ _ _ _

end SoraSwap.CodeBridgePlan
