/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AmountCoverage
import SoraSwap.ApprovalSites

/-! Count sites in the original route tree, preserving repeated calls.
    Each additional calculation is disjoint from signed fields, direct
    swaps and hub quotes, and from the other calculation family. -/
namespace SoraSwap.AmountBindingCoverage
open AssetPath (Rule Site)
open AssetABI (Signature)
open AssetBinding (Binding)
open AmountCoverage (source)

inductive Kind where
  | other | cell | difference | slice | listing | deposit | settle
  | surplus | inventory | solver | premium | accrual | perps | removal | fees | exercise | order
  | fund | collect | pay
  deriving DecidableEq, Repr

def route (b : Binding) : Option Kind :=
  match AmountRoute.leg b with
  | some .fund => some .fund
  | some .collect => some .collect
  | some .pay => some .pay
  | _ => none

def kind (sig : Signature) (b : Binding) : Option Kind :=
  match AmountRead.select b,AmountFormula.select b,AmountLocal.select b,source sig b with
  | none,none,none,.product => route b
  | none,none,none,_ => some .other
  | some (_,r),none,none,.product => some (match r.operation with
    | .required | .zero => .cell
    | .difference .. => .difference
    | .slice .. => .slice)
  | none,some (_,r),none,.product => some (match r with
    | .listing => .listing
    | .deposit .. => .deposit
    | .settle => .settle
    | .surplus => .surplus
    | .inventory => .inventory
    | .solver .. => .solver
    | .premium => .premium)
  | none,none,some (_,r),.product => some (match r with
    | .market (.withdraw _) => .removal
    | .market (.fees _) => .fees
    | .market (.exercise _) => .exercise
    | .market (.order ..) => .order
    | .accrual _ => .accrual
    | .perps _ => .perps)
  | _,_,_,_ => none

def project (sigs : List Signature) (fs : List AssetBinding.Function) (r : Rule)
    (s : Site) : Option Kind := do
  let sig ← sigs.find? fun sig => decide (sig.root = r.entry.name)
  let b ← AssetBinding.bind fs s
  kind sig b

def sites (table : List Rule) (sigs : List Signature) (fs : List AssetBinding.Function) :=
  table.flatMap fun r => (r.body.sites [r.entry.name]).map (project sigs fs r)

def counts (xs : List (Option Kind)) :=
  [xs.length,xs.count none] ++
    ([Kind.other,.cell,.difference,.slice,.listing,.deposit,.settle,.surplus,.inventory,
      .solver,.premium,.accrual,.perps,.removal,.fees,.exercise,.order,.fund,.collect,.pay].map fun k => xs.count (some k))

def expected := [168,0,84,29,3,4,1,4,2,1,1,2,2,3,7,2,2,5,4,4,4,4]

def check (table : List Rule) (sigs : List Signature) (fs : List AssetBinding.Function) :=
  decide (counts (sites table sigs fs) = expected)

variable {table : List Rule} {sigs : List Signature} {fs : List AssetBinding.Function}

def Checked (table : List Rule) (sigs : List Signature) (fs : List AssetBinding.Function) : Prop :=
  counts (sites table sigs fs) = expected ∧
  ∀ r ∈ table, ∀ s ∈ r.body.sites [r.entry.name],
    ∃ sig ∈ sigs, sig.root = r.entry.name ∧ ∃ b k,
      AssetBinding.bind fs s = some b ∧ kind sig b = some k ∧
      (source sig b = .product →
       AmountRead.select b ≠ none ∨ AmountFormula.select b ≠ none ∨
       AmountLocal.select b ≠ none ∨ route b ≠ none)

theorem verified (pass : check table sigs fs = true) : Checked table sigs fs := by
  have total : counts (sites table sigs fs) = expected := of_decide_eq_true pass
  have zero : (sites table sigs fs).count none = 0 := (List.cons.inj (List.cons.inj total).2).1
  refine ⟨total,?_⟩
  intro r listed s seen
  have mem : project sigs fs r s ∈ sites table sigs fs :=
    List.mem_flatMap.mpr ⟨_,listed,List.mem_map.mpr ⟨_,seen,rfl⟩⟩
  obtain ⟨k,hit⟩ := Option.ne_none_iff_exists'.mp (show project sigs fs r s ≠ none from by
    intro h
    rw [h] at mem
    exact List.count_eq_zero.mp zero mem)
  simp only [project,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨sig,lookup,b,bound,h⟩ := hit
  have root := List.find?_some lookup
  refine ⟨sig,List.mem_of_find?_eq_some lookup,of_decide_eq_true root,
    b,k,bound,h,?_⟩
  intro product
  by_cases a : AmountRead.select b = none
  · right
    by_cases c : AmountFormula.select b = none
    · right
      by_cases d : AmountLocal.select b = none
      · right
        simp only [kind,a,c,d,product] at h
        rw [h]; simp
      · exact .inl d
    · exact .inl c
  · exact .inl a

/-- Invert the inventory at a specific occurrence in an accepted execution.
    No assumption about which of the selectors is defined is required. -/
theorem enforced {entries : List AssetAccess.Entry} {n : Nat} {a : AssetPermit.Approval n}
    {network : CanonicalRequest.Bytes} {users : MultiSigner.Directory}
    {word : AssetIntent.Ticket → List Site} {ρ : AssetInstruction.Resolution n}
    {book : List (AssetPermit.Approval n)} {k i : Nat} {req : CanonicalRequest.Request}
    {vs : AssetValues.Values} {ops : List (Ledger.Op n)} {op : Ledger.Op n}
    {site : Site} {line : AssetInstruction.Instruction n} {b : Binding}
    (abi : AssetABI.Complete entries sigs) (inventory : Checked table sigs fs)
    (approval : ApprovalSites.Checked table fs word network users sigs ρ book k req a vs ops)
    (seen : ApprovalSites.Line fs word ρ (users k).account a vs i line site b op)
    (product : source a.ticket.signature b = .product) :
    let q := LedgerScale.amount op.action
    (∃ f r, AmountRead.select b = some (f,r) ∧ 0 < q ∧ AmountRead.Evidence ρ a.ticket f r i q) ∨
    (∃ f r, AmountFormula.select b = some (f,r) ∧ 0 < q ∧
      AmountFormula.compute (AmountFormula.inputs ρ a.ticket i op.asset) r = some q) ∨
    (∃ f r, AmountLocal.select b = some (f,r) ∧ 0 < q ∧
      AmountLocal.compute (AmountFormula.inputs ρ a.ticket i op.asset) r = some q) ∨
    (route b ≠ none ∧ a.ticket.signature.root = AmountRoute.root ∧
      AmountRoute.Cycles (AmountRoute.labels fs (word a.ticket)) ops) := by
  obtain ⟨entry,listed,name,runs⟩ := approval.path
  have hit := runs.sites site (List.mem_of_getElem? seen.position)
  obtain ⟨sig,mem,root,c,_,atSite,_,cases⟩ := inventory.2 _ listed _ hit
  have identity := AssetABI.unique abi.distinct mem approval.issued.valid.declared (root.trans name)
  subst sig
  cases Option.some.inj (atSite.symm.trans seen.binding)
  rcases cases product with read | formula | localRule | leg
  · obtain ⟨⟨f,r⟩,choice⟩ := Option.ne_none_iff_exists'.mp read
    obtain ⟨positive,used⟩ := seen.amount.mapped _ _ choice
    exact .inl ⟨f,r,choice,positive,AmountRead.evaluate_evidence used⟩
  · obtain ⟨⟨f,r⟩,choice⟩ := Option.ne_none_iff_exists'.mp formula
    obtain ⟨_,_,computed,positive⟩ := AmountFormula.evaluated (seen.amount.formula _ _ choice)
    exact .inr (.inl ⟨f,r,choice,positive,computed⟩)
  · obtain ⟨⟨f,r⟩,choice⟩ := Option.ne_none_iff_exists'.mp localRule
    obtain ⟨_,_,computed,positive⟩ := AmountLocal.evaluated (seen.amount.product _ _ choice)
    exact .inr (.inr (.inl ⟨f,r,choice,positive,computed⟩))
  · have tick : a.ticket.signature.root = AmountRoute.root := by
      apply Classical.byContradiction
      intro wrong
      simp [route,AmountRoute.leg,seen.root,wrong] at leg
    exact .inr (.inr (.inr ⟨leg,tick,approval.cycles tick⟩))

end SoraSwap.AmountBindingCoverage
