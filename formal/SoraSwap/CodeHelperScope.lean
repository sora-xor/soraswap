/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeExchange

/-!
The thirteen transfer helpers with no computed parameters. Recover the
entire visible payment directly from table reads at capture, the named
settlement asset (only cover and options), and the scope. Later changes
to the argument table need not preserve any of its contents.
-/
namespace SoraSwap.CodeHelperScope
open CodeCatalog (Card Place book)
open CodeDelivery (Preserves observe values)
open CodeSelection (Algebra eval)
open CodeImage (text Root)
open CodePolicy (Loaded number)
open CodePassage (History previous)
open CodeOrigin (start stop term)
open CodeHelper (helper Matches pending)

def plain (c : Card) := helper c && (pending c).isEmpty

def supported : Place → Bool
  | .reg _ | .state .. => true
  | _ => false

def named (c : Card) :=
  c.args.filter fun pair => match pair.2 with | .state .. => true | _ => false

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem census :
    (book.filter plain).length = 13 ∧
    ((book.filter plain).flatMap named).map Prod.fst =
      ["CoverSettlementAsset","OptFactorySettlementAsset"] ∧
    (book.filter plain).all (fun c => c.args.all (fun pair => supported pair.2)) = true := by
  decide +kernel

def offset (r : Nat) := if r = 24 then 0 else if r = 23 then 8 else if r = 9 then 16 else 24

variable {α β γ : Type} {x : Loaded} {c : Card} {p : CodeHelper.Plan}

theorem position {pair : Nat × Nat} (hit : pair ∈ CodeCarry.loaded p.slots) :
    offset pair.1 = 8 * pair.2 := by
  have mem : pair ∈ [(24,0),(23,1),(9,2),(8,3)] := List.mem_of_mem_take hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> rfl

def word (a b : Algebra α) : Place → α
  | .reg i => a.load (a.reg 10) (offset i)
  | .state key schema => b.load (b.unpack (b.literal schema) (b.read (b.literal key))) 8
  | _ => b.zero

def fields (c : Card) (a b : Algebra α) :=
  (c.args.map fun arg => word a b arg.2) ++ [b.zero]

def Held (p : CodeHelper.Plan) (a b : Algebra α) :=
  ∀ pair ∈ p.keep, b.reg pair.1 = a.load (a.reg 10) (8 * pair.2)

variable {a b : Algebra α} {pub : CodePublish.Primitives α} {v : α → β}

theorem origin (bound : CodeOrigins.Bound x c) (simple : plain c = true)
    (ok : Matches x c p) (kept : Held p a b) {arg : String × Place} (mem : arg ∈ c.args) :
    eval b (term arg.2) = word a b arg.2 := by
  have fromBook := (CodeEntry.member.mp bound.member).1
  have available := List.all_eq_true.mp (List.all_eq_true.mp census.2.2 c
    (List.mem_filter.mpr ⟨fromBook,simple⟩)) arg mem
  change supported arg.2 = true at available
  cases eq : arg.2 with
  | state => rfl
  | reg i =>
    have outside : arg ∈ CodeDelivery.residual c :=
      List.mem_filter.mpr ⟨mem,by simp [eq,CodeDelivery.outside]⟩
    have used : arg.1 ∈ CodeHelper.params c := by
      apply Classical.byContradiction
      intro absent
      have left : arg ∈ pending c := List.mem_filter.mpr ⟨outside,by simp [absent]⟩
      simp [plain] at simple
      simp [simple.2] at left
    obtain ⟨pair,hit,whereAt,_⟩ := ok.args arg outside used
    have same := Place.reg.inj (eq.symm.trans whereAt)
    rw [same,term,eval,word,position (ok.carried.subset hit)]
    exact kept _ hit
  | _ => simp [eq,supported] at available

theorem payment (bound : CodeOrigins.Bound x c) (simple : plain c = true)
    (ok : Matches x c p) (kept : Held p a b) (preserves : Preserves c b pub v) :
    observe x.file c b pub v = some ((fields c a b).map v) := by
  have transfer : c.op = .transfer := by simp [plain,helper] at simple; exact simple.1.1.1
  rw [CodeExchange.transfer bound transfer preserves]
  have same : values c b = fields c a b := by
    simp only [values,CodeOrigin.input,transfer,↓reduceIte,CodeOrigin.variables,List.map_append,
      List.map_map,Function.comp_def,List.map_cons,List.map_nil,eval,fields]
    exact congrArg (· ++ [b.zero]) (List.map_congr_left fun _ mem => origin bound simple ok kept mem)
  rw [same]

/-- The retained register values are a consequence of the checked
    capture and actual path to the instruction. -/
theorem history (bound : CodeOrigins.Bound x c) (simple : plain c = true)
    {r : Root} {stack prior : List Nat} (root : r ∈ x.directory)
    (path : History (text x.file) (r.address / 4) ⟨c.pc,stack⟩ prior) :
    ∃ p before saved tail, Matches x c p ∧
    History (text x.file) (r.address / 4) ⟨p.capture,saved⟩ before ∧
    prior = previous c.pc (CodePublish.width (number c.op)) ++ (previous (stop c) c.count ++
      (tail ++ (previous (p.capture + (p.slots+1)) (p.slots+1) ++ before))) ∧
    ∀ (α : Type) (a : Algebra α), ∃ loaded,
      CodeSelection.run x.file a (CodeSelection.initial a) (CodeCarry.front p.capture p.slots) =
        some loaded ∧
      ∀ (change : CodeCarry.Changes α) (b : Algebra α),
        b.reg = CodeCarry.replay (text x.file) change loaded tail → Held p a b := by
  obtain ⟨plan,matched⟩ := bound.helper (by simp [plain] at simple; exact simple.1)
  obtain ⟨_,_,_,split,earlier⟩ := bound.history _ root _ _ rfl path
  obtain ⟨before,saved,tail,history,cut,_,carried⟩ := matched.carried.trace _ root _ _ earlier
  refine ⟨plan,before,saved,tail,matched,history,by rw [split,cut],?_⟩
  intro α input
  obtain ⟨loaded,ran,_,held⟩ := carried α input
  exact ⟨loaded,ran,fun change _ eq => by unfold Held; rw [eq]; exact held change⟩

/-- Distinct machines, translations and capture histories are allowed.
    Equality of the interpreted projections is both necessary and sufficient. -/
theorem exposure {y : Loaded} {d : Card} {q : CodeHelper.Plan} {u w : Algebra γ}
    {host : CodePublish.Primitives γ} {view : γ → β}
    (left : CodeOrigins.Bound x c) (first : plain c = true)
    (ok : Matches x c p) (kept : Held p a b) (preserves : Preserves c b pub v)
    (right : CodeOrigins.Bound y d) (second : plain d = true)
    (other : Matches y d q) (retained : Held q u w) (keep : Preserves d w host view) :
    observe x.file c b pub v = observe y.file d w host view ↔
      (fields c a b).map v = (fields d u w).map view := by
  rw [payment left first ok kept preserves,payment right second other retained keep,Option.some.injEq]

end SoraSwap.CodeHelperScope
