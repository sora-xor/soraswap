/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeUser

/-!
Account for every operand occurrence in the source table. State and context
are interpreted by Reads. Helper parameters and aliases have separate
history theorems. The remaining inputs need their own interpretation.
-/
namespace SoraSwap.CodeInputs
open CodeCatalog (Card Place book)
open CodeDelivery (residual)
open CodePolicy (Loaded number)
open CodeImage (text Root)
open CodePassage (History previous)
open CodeOrigin (start stop)

def remaining (c : Card) :=
  if CodeHelper.helper c then CodeHelper.pending c else CodeUser.pending c

def outstanding (owner : String) :=
  ((book.filter fun c => c.owner == owner).flatMap remaining).length

def count (kind : Place → Bool) :=
  ((book.flatMap Card.args).filter fun arg => kind arg.2).length

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

theorem census :
    (book.map Card.count).sum = 449 ∧
    (book.map (fun c => CodePublish.width (number c.op))).sum = 586 ∧
    (book.flatMap Card.terms).length = 162 ∧
    count (fun | .state .. => true | _ => false) = 31 ∧
    count (fun p => decide (p = .authority)) = 7 ∧ count (fun p => decide (p = .subject)) = 3 ∧
    count (fun | .reg .. => true | _ => false) = 101 ∧
    count (fun | .stack .. => true | _ => false) = 13 ∧
    count (fun | .load .. => true | _ => false) = 3 ∧
    count (fun | .dereference .. => true | _ => false) = 1 ∧
    (book.flatMap residual).length = 118 ∧
    ((book.filter CodeHelper.helper).flatMap CodeUser.aliases).isEmpty = true ∧
    (book.flatMap remaining).length = 50 := by
  decide +kernel

theorem breakdown :
    (["bridge.sccp_bridge","dlmm.dlmm_router","launchpad.sale_factory","margin.portfolio_margin",
      "n3x.n3x_hub","perps.perps_engine","rwa.market","vaults.manager"].map outstanding) =
    [6,4,4,1,14,1,10,10] := by
  decide +kernel

variable {x : Loaded} {c : Card} {r : Root} {stack prior : List Nat}

/-- Delivery for an actual helper site. Values of the parameter table
    are required only at capture. No assumption about their continued
    presence in memory is needed. -/
theorem helper (bound : CodeOrigins.Bound x c) (kind : CodeHelper.helper c = true)
    (root : r ∈ x.directory)
    (path : History (text x.file) (r.address / 4) ⟨c.pc,stack⟩ prior) :
    ∃ p before saved tail, CodeHelper.Matches x c p ∧
    History (text x.file) (r.address / 4) ⟨p.capture,saved⟩ before ∧
    prior = previous c.pc (CodePublish.width (number c.op)) ++ (previous (stop c) c.count ++
      (tail ++ (previous (p.capture + (p.slots+1)) (p.slots+1) ++ before))) ∧
    ∀ (α : Type) (a : CodeSelection.Algebra α), ∃ loaded,
      CodeSelection.run x.file a (CodeSelection.initial a) (CodeCarry.front p.capture p.slots) =
        some loaded ∧
      ∀ (change : CodeCarry.Changes α) (β : Type) (view : α → β) (source : String → β),
        (∀ i name, (CodeHelper.params c)[i]? = some name →
          view (a.load (a.reg 10) (8*i)) = source name) →
        ∀ (b : CodeSelection.Algebra α) (host : CodePublish.Primitives α),
          b.reg = CodeCarry.replay (text x.file) change loaded tail →
          CodeDelivery.Reads x.file b view source →
          (∀ arg ∈ remaining c,
            view (CodeSelection.eval b (CodeOrigin.term arg.2)) = source arg.1) →
          CodeDelivery.Preserves c b host view →
          CodeDelivery.observe x.file c b host view =
            some (CodeDelivery.expected c (view b.zero) source) := by
  obtain ⟨p,matched⟩ := bound.helper kind
  obtain ⟨_,_,_,split,earlier⟩ := bound.history _ root _ _ rfl path
  obtain ⟨before,saved,tail,history,cut,forwarded⟩ := CodeHelper.forwarded matched root earlier
  refine ⟨p,before,saved,tail,matched,history,by rw [split,cut],?_⟩
  intro α a
  obtain ⟨loaded,ran,carried⟩ := forwarded α a
  refine ⟨loaded,ran,?_⟩
  intro change β view source table b host reg env left keep
  rw [remaining,ite_eq_left kind] at left
  apply CodeDelivery.delivered bound.delivery env (carried change β view source table b reg left) _ keep
  intro sale
  simp [CodeHelper.helper,sale] at kind

end SoraSwap.CodeInputs
