/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeCarry
import SoraSwap.CodeDelivery
import SoraSwap.CodeEntry

/-!
Connect helper parameter names and their declared positions to the
incoming word table. For each parameter used verbatim, the operand
remaining at selection comes from the correct table slot. Computed
expressions in margin and perpetuals remain separate inputs.
-/
namespace SoraSwap.CodeHelper
open CodeCatalog (Card Place book)
open CodePolicy (Loaded)
open CodeImage (text Root)
open CodeDelivery (residual Opening)
open CodeSelection (Algebra eval)
open CodeOrigin (term start)
open AssetBinding (get)
open AssetBindings (all privateWriters)
open CodeCarry (Slots Verified)

structure Plan where
  capture : Nat
  slots : Nat
  keep : Slots
  cold : List (Nat × Nat)

def helper (c : Card) :=
  decide (c.op = .transfer) && privateWriters.contains c.name &&
    c.name != "dlmm.dlmm_router.route_swap_impl"

def params (c : Card) := ((get all c.name).map AssetBinding.Function.params).getD []

def pending (c : Card) :=
  (residual c).filter fun arg => !(params c).contains arg.1

def bound (c : Card) (p : Plan) (arg : String × Place) :=
  p.keep.any fun pair => decide (arg.2 = .reg pair.1) &&
    (params c)[pair.2]? == some arg.1

def check (x : Loaded) (p : Plan) :=
  (CodeEntry.cards x).all fun c => !helper c ||
    ((params c).length == p.slots &&
      ((residual c).all fun arg => !(params c).contains arg.1 || bound c p arg) &&
      CodeCarry.check x p.capture (start c) p.slots p.keep p.cold)

structure Matches (x : Loaded) (c : Card) (p : Plan) : Prop where
  count : (params c).length = p.slots
  carried : Verified x p.capture (start c) p.slots p.keep
  args : ∀ arg ∈ residual c, arg.1 ∈ params c →
    ∃ pair ∈ p.keep, arg.2 = .reg pair.1 ∧ (params c)[pair.2]? = some arg.1

inductive All : List Loaded → Prop
  | nil : All []
  | cons {x xs} (p : Plan) : check x p = true → All xs → All (x :: xs)

variable {files : List Loaded} {x : Loaded} {c : Card} {p : Plan}

theorem matched (ok : All files) (mem : x ∈ files) (card : c ∈ CodeEntry.cards x)
    (kind : helper c = true) : ∃ p, Matches x c p := by
  induction ok with
  | nil => contradiction
  | cons plan valid _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · have h := List.all_eq_true.mp valid c card
      simp only [kind,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at h
      refine ⟨plan,h.1.1,CodeCarry.verified h.2,?_⟩
      intro arg here used
      have yes := List.all_eq_true.mp h.1.2 arg here
      simpa [bound,used] using yes
    · exact ih later

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem census :
    (book.filter helper).length = 15 ∧
    ((book.filter helper).flatMap residual).length = 58 ∧
    ((book.filter helper).flatMap pending).map Prod.fst =
      ["collateral_asset","checked_quantity(amount)"] := by
  decide +kernel

variable {r : Root} {stack prior : List Nat}

/-- A client of this lemma supplies the values of the formal parameters
    at capture and the computed expressions at selection. The intervening
    destination writes can have arbitrary results. -/
theorem forwarded (ok : Matches x c p) (root : r ∈ x.directory)
    (path : CodePassage.History (text x.file) (r.address / 4) ⟨start c,stack⟩ prior) :
    ∃ before saved tail, CodePassage.History (text x.file) (r.address / 4)
      ⟨p.capture,saved⟩ before ∧
    prior = tail ++ (CodePassage.previous (p.capture + (p.slots+1)) (p.slots+1) ++ before) ∧
    ∀ (α : Type) (a : Algebra α), ∃ loaded,
      CodeSelection.run x.file a (CodeSelection.initial a) (CodeCarry.front p.capture p.slots) =
        some loaded ∧
      ∀ (change : CodeCarry.Changes α) (β : Type) (view : α → β) (source : String → β),
        (∀ i name, (params c)[i]? = some name → view (a.load (a.reg 10) (8*i)) = source name) →
        ∀ b : Algebra α, b.reg = CodeCarry.replay (text x.file) change loaded tail →
        (∀ arg ∈ pending c, view (eval b (term arg.2)) = source arg.1) →
        Opening c b view source := by
  obtain ⟨before,saved,tail,history,cut,_,copy⟩ := ok.carried.trace r root stack prior path
  refine ⟨before,saved,tail,history,cut,?_⟩
  intro α a
  obtain ⟨loaded,ran,_,stored⟩ := copy α a
  refine ⟨loaded,ran,?_⟩
  intro change β view source table b reg other arg mem
  by_cases used : arg.1 ∈ params c
  · obtain ⟨pair,hit,eq,slot⟩ := ok.args arg mem used
    rw [eq,term,eval,reg,stored change _ hit]
    exact table _ _ slot
  · exact other arg (by simp [pending,mem,used])

end SoraSwap.CodeHelper
