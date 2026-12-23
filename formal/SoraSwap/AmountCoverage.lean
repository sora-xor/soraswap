/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetOperandCoverage
import SoraSwap.SwapIntent
import SoraSwap.N3xIntent

/-!
Classify the amount obligations of the same static sites used for principal
coverage. A route class describes the required evidence. It does not attest
that a quote or a product replay has been supplied for a particular call.
-/
namespace SoraSwap.AmountCoverage
open AssetPath (Rule Site)
open AssetABI (Signature Param)
open AssetBinding (Binding)
open AssetOperands (Link slots)
open AssetOperandCoverage (SiteRefs Row references row rows)

inductive Class where
  | register
  | signed
  | swap
  | hub
  | product
  deriving DecidableEq

/-- In the projected schema every amount-bearing write has an account.
    Registration has only the asset definition. -/
def hasAmount (site : SiteRefs) : Bool :=
  site.principals.any fun x => decide (x.1 = .account)

def direct (site : SiteRefs) : Bool :=
  site.params.any fun p => decide (p.kind = .quantity)

def classify (root : String) (site : SiteRefs) : Class :=
  if !hasAmount site then .register
  else if direct site then .signed
  else if (SwapIntent.route root).isSome then .swap
  else if (N3xIntent.route root).isSome then .hub
  else .product

def source (sig : Signature) (b : Binding) := classify sig.root (references sig b)

variable {sig : Signature} {b : Binding} {slot : String}

theorem hasAmount_iff :
    hasAmount (references sig b) = true ↔ b.write.kind ≠ .register := by
  cases kind : b.write.kind <;> simp [hasAmount,references,kind,slots]

theorem quantity_iff {kind : AssetAccess.Op} :
    (slot,.quantity) ∈ slots kind ↔ slot = "amount" ∧ kind ≠ .register := by
  cases kind <;> simp [slots]

theorem direct_iff (field : (slot,.quantity) ∈ slots b.write.kind) :
    direct (references sig b) = true ↔ ∃ k, Link sig b slot k := by
  rw [direct,List.any_eq_true]
  constructor
  · rintro ⟨⟨key,ty⟩,mem,typed⟩
    have same : ty = .quantity := of_decide_eq_true typed
    subst ty
    obtain ⟨⟨name,kind⟩,seen,hit⟩ := List.mem_filterMap.mp mem
    obtain ⟨k,ref,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    have alias := (quantity_iff.mp seen).1.trans (quantity_iff.mp field).1.symm
    subst name
    exact ⟨_,AssetOperands.reference_iff.mp ref⟩
  · rintro ⟨k,path⟩
    exact ⟨_,AssetOperands.mem_refs field path,decide_eq_true rfl⟩

/-- Signed fields take precedence. In particular an outer router debit
    may have both a direct parameter and a separately recomputed quote. -/
def Spec (sig : Signature) (b : Binding) (c : Class) : Prop :=
  (c = .register ↔ b.write.kind = .register) ∧
  ∀ slot, (slot,.quantity) ∈ slots b.write.kind →
    (c = .signed ↔ ∃ k, Link sig b slot k) ∧
    (c = .swap ↔ ¬ (∃ k, Link sig b slot k) ∧ (SwapIntent.route sig.root).isSome = true) ∧
    (c = .hub ↔ ¬ (∃ k, Link sig b slot k) ∧ SwapIntent.route sig.root = none ∧
      (N3xIntent.route sig.root).isSome = true) ∧
    (c = .product ↔ ¬ (∃ k, Link sig b slot k) ∧
      SwapIntent.route sig.root = none ∧ N3xIntent.route sig.root = none)

theorem source_spec (sig : Signature) (b : Binding) : Spec sig b (source sig b) := by
  constructor
  · have reg : hasAmount (references sig b) = false ↔ b.write.kind = .register := by
      rw [Bool.eq_false_iff,ne_eq,hasAmount_iff,Decidable.not_not]
    rw [← reg]
    cases h : hasAmount (references sig b) <;> simp [source,classify,h]
    split <;> simp_all
    split <;> simp_all
    split <;> simp_all
  · intro slot field
    have amount := (hasAmount_iff (sig := sig)).mpr (quantity_iff.mp field).2
    rw [← direct_iff field]
    cases h : direct (references sig b) <;>
      cases swap : SwapIntent.route sig.root <;> cases hub : N3xIntent.route sig.root <;>
      simp [source,classify,amount,h,swap,hub]


def classes (x : Row) := x.2.map (classify x.1.root)

def repriced : Class → Bool
  | .swap | .hub => true
  | _ => false

def computed (c : Class) := repriced c || c == .product

def counts (projection : List Row) : List Nat :=
  let writers := projection.map classes
  let sites := writers.flatten
  let signed := fun xs : List Class => xs.contains .signed
  let derived := fun xs : List Class => xs.any computed
  [writers.length,sites.length,sites.countP (· == .register),sites.countP (· != .register),
   sites.countP (· == .signed),sites.countP repriced,sites.countP (· == .swap),
   sites.countP (· == .hub),sites.countP (· == .product),
   writers.countP (fun xs => signed xs && !derived xs),
   writers.countP (fun xs => signed xs && derived xs),
   writers.countP (fun xs => !signed xs && derived xs),
   writers.countP (·.contains .product)]

/-- Roots, sites, registrations, amounts, direct amounts, repriced amounts
    (then split by swap and hub), product amounts, roots with only direct,
    both, or only computed amounts, and roots requiring product replay. -/
def expected := [87,168,1,167,52,31,24,7,84,30,8,49,48]

/-- Check the original site lists as well as the filtered projection. No
    site may disappear because its signature or binding was unavailable. -/
def siteCheck (sigs : List Signature) (fs : List AssetBinding.Function) (r : Rule) (s : Site) :=
  (sigs.find? fun sig => decide (sig.root = r.entry.name)).any fun sig =>
    (AssetBinding.bind fs s).any fun b =>
      decide (b.root = r.entry.name ∧ b.write.kind = s.kind ∧
        (source sig b = .product → s.kind = .transfer)) &&
      (references sig b).params.all fun p => decide (p ∈ sig.params)

def check (table : List Rule) (sigs : List Signature) (fs : List AssetBinding.Function) :=
  let projection := rows table sigs fs
  decide (counts projection = expected ∧ projection.map Prod.fst = sigs) &&
    table.all fun r => (r.body.sites [r.entry.name]).all (siteCheck sigs fs r)

variable {table : List Rule} {sigs : List Signature} {fs : List AssetBinding.Function}

def Checked (table : List Rule) (sigs : List Signature) (fs : List AssetBinding.Function) : Prop :=
  counts (rows table sigs fs) = expected ∧ (rows table sigs fs).map Prod.fst = sigs ∧
  ∀ r ∈ table, ∀ s ∈ r.body.sites [r.entry.name],
    ∃ sig ∈ sigs, sig.root = r.entry.name ∧
      (∀ alt ∈ sigs, alt.root = r.entry.name → alt = sig) ∧
      row fs r sig ∈ rows table sigs fs ∧
      ∃ b, AssetBinding.bind fs s = some b ∧ b.root = r.entry.name ∧ b.write.kind = s.kind ∧
        source sig b ∈ classes (row fs r sig) ∧ Spec sig b (source sig b) ∧
        (source sig b = .product → s.kind = .transfer) ∧
        ∀ slot k, (slot,.quantity) ∈ slots b.write.kind → Link sig b slot k →
          (⟨k,.quantity⟩ : Param) ∈ sig.params

theorem verified {entries : List AssetAccess.Entry} (abi : AssetABI.Complete entries sigs)
    (ok : check table sigs fs = true) : Checked table sigs fs := by
  obtain ⟨stats,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨total,roots⟩ := of_decide_eq_true stats
  refine ⟨total,roots,?_⟩
  intro r mem s here
  have site := List.all_eq_true.mp (List.all_eq_true.mp all _ mem) _ here
  simp only [siteCheck,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at site
  obtain ⟨sig,found,b,bound,⟨name,kind,payment⟩,typed⟩ := site
  have declared := List.mem_of_find?_eq_some found
  have hit := List.find?_some found
  have root : sig.root = r.entry.name := of_decide_eq_true hit
  refine ⟨sig,declared,root,?_,?_,b,bound,name,kind,?_,source_spec sig b,payment,?_⟩
  · intro alt listed same
    exact AssetABI.unique abi.distinct listed declared (same.trans root.symm)
  · exact List.mem_filterMap.mpr ⟨r,mem,by rw [found]; rfl⟩
  · have present : references sig b ∈ (row fs r sig).2 :=
      List.mem_filterMap.mpr ⟨s,here,by rw [bound]; rfl⟩
    exact List.mem_map.mpr ⟨_,present,rfl⟩
  · intro slot k field path
    exact of_decide_eq_true (List.all_eq_true.mp typed _ (AssetOperands.mem_refs field path))

end SoraSwap.AmountCoverage
