/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Carry
import SoraSwap.CodeDelivery
import SoraSwap.CodeC10Entry
import SoraSwap.CodeC10Visible

/-!
Connect helper parameter names and their declared positions to the
incoming word table. For each parameter used verbatim, the operand
remaining at selection comes from the correct table slot. Computed
expressions in margin and perpetuals remain separate inputs.
-/
namespace SoraSwap.CodeC10Helper
open CodeCatalog (Card Place)
open CodeC10Catalog (book)
open CodeC10Policy (Loaded)
open CodeC10Image (text Root)
open CodeDelivery (residual Opening)
open CodeSelection (Algebra eval)
open CodeOrigin (term)
open CodeC10Origin (start)
open AssetBinding (get)
open AssetBindings (all privateWriters)
open CodeC10Carry (Slots)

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

def saved (c : Card) :=
  (residual c).filter fun arg => (params c).contains arg.1

def reads (c : Card) := c.args.filter fun arg => !CodeDelivery.outside arg.2

def bound (c : Card) (p : Plan) (arg : String × Place) :=
  p.keep.any fun pair => decide (arg.2 = .reg pair.1) &&
    (params c)[pair.2]? == some arg.1

def check (x : Loaded) (p : Plan) :=
  (CodeC10Entry.cards x).all fun c => !helper c ||
    ((params c).length == p.slots &&
      ((residual c).all fun arg => !(params c).contains arg.1 || bound c p arg) &&
      CodeC10Carry.check x p.capture (start c) p.slots p.keep p.cold)

structure Matches (x : Loaded) (c : Card) (p : Plan) : Prop where
  count : (params c).length = p.slots
  carried : CodeC10Carry.Verified x p.capture (start c) p.slots p.keep
  args : ∀ arg ∈ residual c, arg.1 ∈ params c →
    ∃ pair ∈ p.keep, arg.2 = .reg pair.1 ∧ (params c)[pair.2]? = some arg.1

inductive All : List Loaded → Prop
  | nil : All []
  | cons {x xs} (p : Plan) : check x p = true → All xs → All (x :: xs)

variable {files : List Loaded} {x : Loaded} {c : Card} {p : Plan}

theorem matched (ok : All files) (mem : x ∈ files) (card : c ∈ CodeC10Entry.cards x)
    (kind : helper c = true) : ∃ p, Matches x c p := by
  induction ok with
  | nil => contradiction
  | cons plan valid _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · have h := List.all_eq_true.mp valid c card
      simp only [kind,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at h
      refine ⟨plan,h.1.1,CodeC10Carry.verified h.2,?_⟩
      intro arg here used
      have yes := List.all_eq_true.mp h.1.2 arg here
      simpa [bound,used] using yes
    · exact ih later

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem census :
    (book.filter helper).length = 15 ∧
    ((book.filter helper).flatMap residual).length = 58 ∧
    ((book.filter helper).flatMap saved).length = 56 ∧
    ((book.filter helper).flatMap reads) =
      [("CoverSettlementAsset",.state 46 47),("OptFactorySettlementAsset",.state 40 41)] ∧
    ((book.filter helper).flatMap pending).map Prod.fst =
      ["collateral_asset","checked_quantity(amount)"] := by
  decide +kernel

structure Verified (files : List Loaded) : Prop where
  writers : CodeC10Entry.Verified files
  helpers : All files

/-- The writer audit supplies total coverage, including helpers whose
    code is in a different file from the public caller. -/
theorem covers (ok : Verified files) (card : c ∈ book) (kind : helper c = true) :
    ∃ x ∈ files, c.owner = x.file.owner ∧ ∃ p, Matches x c p := by
  obtain ⟨x,mem,name⟩ := ok.writers.total c card
  exact ⟨x,mem,name,matched ok.helpers mem (CodeC10Entry.member.mpr ⟨card,name⟩) kind⟩

variable {r : Root} {stack prior : List Nat}

/-- For this particular reached transfer, cut the observed history into
    capture, preserving steps, selection, and the publication suffix. -/
theorem atWrite (ok : Verified files) (mem : x ∈ files) (root : r ∈ x.directory)
    (card : c ∈ CodeC10Entry.cards x) (kind : helper c = true)
    (path : CodeC10TargetFlow.History (text x.file) (r.address / 4) ⟨c.pc,stack⟩ prior) :
    ∃ p before saved, Matches x c p ∧
      prior = CodePassage.previous c.pc (CodeC10Entry.span c) ++ before ∧
      CodeC10TargetFlow.History (text x.file) (r.address / 4) ⟨start c,saved⟩ before ∧
      CodeC10Carry.Carried x (r.address / 4) p.capture p.slots p.keep before := by
  obtain ⟨p,found⟩ := matched ok.helpers mem card kind
  obtain ⟨_,checks⟩ := CodeC10Entry.find ok.writers.checked mem
  obtain ⟨before,saved,split,_,earlier⟩ := (CodeC10Entry.through checks root path card rfl).1
  have eq : c.pc - CodeC10Entry.span c = start c := by
    simp [CodeC10Entry.span,start,CodeC10Origin.stop,Nat.sub_sub,Nat.add_comm]
  rw [eq] at earlier
  exact ⟨p,before,saved,found,split,earlier,found.carried.trace r root saved before earlier⟩

/-- A client of this lemma supplies the values of the formal parameters
    at capture and the computed expressions at selection. The intervening
    destination writes can have arbitrary results. -/
theorem forwarded (ok : Matches x c p) (root : r ∈ x.directory)
    (path : CodeC10TargetFlow.History (text x.file) (r.address / 4) ⟨start c,stack⟩ prior) :
    ∃ before saved tail, CodeC10TargetFlow.History (text x.file) (r.address / 4)
      ⟨p.capture,saved⟩ before ∧
    prior = tail ++ (CodePassage.previous (p.capture + (p.slots+1)) (p.slots+1) ++ before) ∧
    ∀ (α : Type) (a : Algebra α), ∃ loaded,
      CodeC10Selection.run x.file a (CodeSelection.initial a) (CodeC10Carry.front p.capture p.slots) =
        some loaded ∧
      ∀ (change : CodeC10Carry.Changes α) (β : Type) (view : α → β) (source : String → β),
        (∀ i name, (params c)[i]? = some name → view (a.load (a.reg 10) (8*i)) = source name) →
        ∀ b : Algebra α, b.reg = CodeC10Carry.replay (text x.file) change loaded tail →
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

open CodeC10Visible (observe)
open CodePublish (Primitives)
open CodeDelivery (Preserves values)
open CodePolicy (number)

variable {α β γ : Type} {b : Algebra α} {view : α → β} {host : Primitives α}
  {source : String → β}

/-- The remaining two scalar reads use the exact literal slots in the
    census. Publication is assumed to preserve the observed values. -/
structure Ready (c : Card) (b : Algebra α) (host : Primitives α)
    (view : α → β) (source : String → β) : Prop where
  arguments : Opening c b view source
  scalars : ∀ arg ∈ reads c, view (eval b (term arg.2)) = source arg.1
  keep : Preserves c b host view

def expected (c : Card) (source : String → β) (scope : β) :=
  (c.args.map Prod.fst).map source ++ [scope]

theorem observed (ok : Verified files) (mem : x ∈ files)
    (card : c ∈ CodeC10Entry.cards x) (kind : helper c = true)
    (h : Ready c b host view source) :
    observe x.file c b host view =
      some (expected c source (view b.zero),expected c source (view b.zero)) := by
  have transfer : c.op = .transfer := by
    simp only [helper,Bool.and_eq_true,decide_eq_true_eq] at kind
    exact kind.1.1
  have args : ((CodeOrigin.variables c).map (eval b)).map view =
      (c.args.map Prod.fst).map source := by
    simp only [CodeOrigin.variables,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro arg hit
    cases eq : CodeDelivery.outside arg.2 with
    | true => exact h.arguments arg (List.mem_filter.mpr ⟨hit,eq⟩)
    | false => exact h.scalars arg (List.mem_filter.mpr ⟨hit,by simp [eq]⟩)
  have terms : (values c b).map view = expected c source (view b.zero) := by
    simp only [values,CodeOrigin.input,transfer,ite_true,List.map_append,
      List.map_cons,List.map_nil,eval,args,expected]
  obtain ⟨_,checks⟩ := CodeC10Entry.find ok.writers.checked mem
  obtain ⟨selected,verified,_⟩ := checks.operands c card
  obtain ⟨bank,t,setup,_,ran,log,packet⟩ := CodeC10Origin.delivered selected verified b host
  have same : CodeC10Publish.original (number c.op) host bank =
      CodePublish.inputs (number c.op) bank := by rw [transfer]; rfl
  have eq := packet.preserves β view (by rw [log]; exact h.keep)
  rw [same,← packet.order,log] at eq
  unfold values at terms
  simp only [observe,setup,ran,Option.bind_eq_bind,Option.bind_some,Option.pure_def,log,eq,terms]

/-- Start at a specific occurrence of the service and expose the
    preceding capture in the same history. For any effects on the
    intervening destinations, both observers see the named transfer
    arguments and scope if the arguments agree with the capture table. -/
theorem exactPacket (ok : Verified files) (mem : x ∈ files) (root : r ∈ x.directory)
    (card : c ∈ CodeC10Entry.cards x) (kind : helper c = true)
    (path : CodeC10TargetFlow.History (text x.file) (r.address / 4) ⟨c.pc,stack⟩ prior) :
    ∃ p before saved tail, Matches x c p ∧
      CodeC10TargetFlow.History (text x.file) (r.address / 4) ⟨p.capture,saved⟩ before ∧
      prior = CodePassage.previous c.pc (CodeC10Entry.span c) ++
        (tail ++ (CodePassage.previous (p.capture + (p.slots+1)) (p.slots+1) ++ before)) ∧
      ∀ (α : Type) (a : Algebra α), ∃ loaded,
        CodeC10Selection.run x.file a (CodeSelection.initial a) (CodeC10Carry.front p.capture p.slots) =
          some loaded ∧
        ∀ (change : CodeC10Carry.Changes α) (β : Type) (view : α → β) (source : String → β)
          (b : Algebra α) (host : Primitives α),
          (∀ i name, (params c)[i]? = some name → view (a.load (a.reg 10) (8*i)) = source name) →
          b.reg = CodeC10Carry.replay (text x.file) change loaded tail →
          (∀ arg ∈ pending c, view (eval b (term arg.2)) = source arg.1) →
          (∀ arg ∈ reads c, view (eval b (term arg.2)) = source arg.1) →
          Preserves c b host view →
          observe x.file c b host view =
            some (expected c source (view b.zero),expected c source (view b.zero)) := by
  obtain ⟨p,_,_,found,split,history,_⟩ := atWrite ok mem root card kind path
  obtain ⟨before,saved,tail,captured,equal,all⟩ := forwarded found root history
  refine ⟨p,before,saved,tail,found,captured,by rw [split,equal],?_⟩
  intro δ a
  obtain ⟨loaded,run,carried⟩ := all δ a
  refine ⟨loaded,run,?_⟩
  intro change ε see meaning b publish table reg other scalars preserve
  exact observed ok mem card kind
    ⟨carried change ε see meaning table b reg other,scalars,preserve⟩

/-- Hidden inputs can vary across the two executions. Agreement on
    the helper's argument names and scope fixes both observations. -/
theorem independent (ok : Verified files) (mem : x ∈ files)
    (card : c ∈ CodeC10Entry.cards x) (kind : helper c = true)
    {b' : Algebra γ} {host' : Primitives γ} {view' : γ → β} {source' : String → β}
    (left : Ready c b host view source) (right : Ready c b' host' view' source')
    (terms : ∀ name ∈ c.args.map Prod.fst, source name = source' name)
    (scope : view b.zero = view' b'.zero) :
    observe x.file c b host view = observe x.file c b' host' view' := by
  rw [observed ok mem card kind left,observed ok mem card kind right,scope]
  simp only [expected,List.map_congr_left terms]

end SoraSwap.CodeC10Helper
