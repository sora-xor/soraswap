/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetAlignment

/-! Count references by syntactic site before unrolling any loops.
    Multiple guards can make a site unavailable at runtime. -/
namespace SoraSwap.AssetOperandCoverage
open AssetPath (Rule Site)
open AssetABI (Param Signature)
open AssetBinding (Binding)
open AssetOperands (refs slots roleAt FromAuthority Role)
open AssetAccess (Op)

abbrev Field := AssetABI.Kind × Option AssetPrincipal.Source

structure SiteRefs where
  params : List Param
  actors : List ((Op × String) × Role)
  principals : List Field

abbrev Row := Signature × List SiteRefs

def references (sig : Signature) (b : Binding) : SiteRefs :=
  { params := refs sig b
    actors := (slots b.write.kind).filterMap fun x =>
      (roleAt b x.1).map fun role => ((b.write.kind,x.1),role)
    principals := ((slots b.write.kind).filter (fun x => decide (x.2 ≠ .quantity))).map fun x =>
      (x.2,AssetPrincipal.select sig b x.1) }

theorem authority_iff {sig : Signature} {b : Binding} {slot : String} :
    (∃ role, ((b.write.kind,slot),role) ∈ (references sig b).actors) ↔
      (∃ k, (slot,k) ∈ slots b.write.kind) ∧ FromAuthority b slot := by
  simp only [references,List.mem_filterMap,Option.map_eq_some_iff]
  constructor
  · rintro ⟨r,⟨s,k⟩,mem,role,hit,eq⟩
    cases eq
    exact ⟨⟨k,mem⟩,AssetOperands.rootAuthority_iff.mp (Option.isSome_iff_exists.mpr ⟨_,hit⟩)⟩
  · rintro ⟨⟨k,mem⟩,path⟩
    obtain ⟨r,hit⟩ := Option.isSome_iff_exists.mp (AssetOperands.rootAuthority_iff.mpr path)
    exact ⟨r,(slot,k),mem,r,hit,rfl⟩

def row (fs : List AssetBinding.Function) (r : Rule) (sig : Signature) : Row :=
  (sig,(r.body.sites [r.entry.name]).filterMap fun s =>
    (AssetBinding.bind fs s).map (references sig))

def rows (table : List Rule) (sigs : List Signature) (fs : List AssetBinding.Function) :=
  table.filterMap fun r =>
    ((sigs.find? fun sig => decide (sig.root = r.entry.name))).map (row fs r)

def typed (xs : List Row) : Bool :=
  xs.all fun x => x.2.all fun site =>
    (site.params.all fun p => decide (p ∈ x.1.params)) &&
    (site.actors.all fun a => decide ((a.1.2,.account) ∈ slots a.1.1)) &&
    (site.principals.all fun x => x.2.any fun src => decide (src.kind = x.1))

def covered (r : SiteRefs) := !r.params.isEmpty || !r.actors.isEmpty

def stateField (x : Field) : Bool :=
  match x.2 with
  | some (.scalar _ .caller) => false
  | some (.scalar _ _) => true
  | _ => false

def principalCounts (xs : List Row) : List Nat :=
  let sites := xs.flatMap Prod.snd
  let fields := sites.flatMap SiteRefs.principals
  let uses := fun s : SiteRefs => s.principals.any stateField
  [fields.countP (·.1 == .account),fields.countP (·.1 == .asset),
   xs.countP (fun x => x.2.any uses),sites.countP uses,
   fields.countP (fun x => x.2 matches some (.scalar _ .account)),
   fields.countP (fun x => x.2 matches some (.scalar _ .asset)),
   fields.countP (fun x => x.2 matches some (.scalar _ .subject)),
   fields.countP (fun x => x.2 matches some (.scalar _ .caller)),
   fields.countP (fun x => x.2 matches some (.choice _ _)),
   fields.countP (fun x => x.1 == .account && (x.2 matches some (.mapped _ _))),
   fields.countP (fun x => x.1 == .asset && (x.2 matches some (.mapped _ _)))]

def counts (xs : List Row) : List Nat :=
  let sites := xs.flatMap Prod.snd
  let params := sites.flatMap SiteRefs.params
  let actors := sites.flatMap SiteRefs.actors
  [xs.length,sites.length,xs.countP (fun x => x.2.any (!·.params.isEmpty)),sites.countP (!·.params.isEmpty),
   params.length,params.countP (·.kind == .quantity),params.countP (·.kind == .account),
   params.countP (·.kind == .asset),
   xs.countP (fun x => x.2.any (!·.actors.isEmpty)),sites.countP (!·.actors.isEmpty),actors.length,
   actors.countP (·.1 == (.transfer,"source")),actors.countP (·.1 == (.transfer,"destination")),
   actors.countP (·.1 == (.mint,"account")),actors.countP (·.1 == (.burn,"account")),
   actors.countP (·.2 == .direct),actors.countP (·.2 == .alias),actors.countP (·.2 == .helper),
   xs.countP (fun x => x.2.any covered),sites.countP covered] ++ principalCounts xs

/-- Writers and sites, parameter coverage, authority coverage, then
    writers and sites reached by either check. Finally count every
    account and asset slot, scalar writers and sites, scalar reads by
    kind, nested authorities, direction choices and map reads by kind. -/
def expected := [87,168,40,58,66,52,9,5,59,91,91,44,42,2,3,55,33,3,68,109,
  327,168,75,150,160,96,3,28,31,36,36]

def check (table : List Rule) (sigs : List Signature) (fs : List AssetBinding.Function) :=
  let projection := rows table sigs fs
  typed projection && decide (counts projection = expected)

variable {table : List Rule} {sigs : List Signature} {fs : List AssetBinding.Function}

def Checked (table : List Rule) (sigs : List Signature) (fs : List AssetBinding.Function) : Prop :=
  counts (rows table sigs fs) = expected ∧
  ∀ r ∈ table, ∀ sig ∈ sigs, sig.root = r.entry.name →
    ∀ s ∈ r.body.sites [r.entry.name], ∀ b, AssetBinding.bind fs s = some b →
    (∀ p ∈ refs sig b, p ∈ sig.params) ∧
    (∀ slot k, (slot,k) ∈ slots b.write.kind → FromAuthority b slot →
      (slot,.account) ∈ slots b.write.kind) ∧
    (∀ slot k, (slot,k) ∈ slots b.write.kind → k ≠ .quantity →
      ∃ src, AssetPrincipal.select sig b slot = some src ∧ src.kind = k)

theorem verified {entries : List AssetAccess.Entry} (abi : AssetABI.Complete entries sigs)
    (ok : check table sigs fs = true) : Checked table sigs fs := by
  obtain ⟨types,total⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true total,?_⟩
  intro r mem sig declared root s here b found
  have take : (sigs.find? fun x => decide (x.root = r.entry.name)) = some sig := by
    cases h : sigs.find? (fun x => decide (x.root = r.entry.name)) with
    | none =>
      have no := List.find?_eq_none.mp h sig declared
      simp [root] at no
    | some u =>
      have yes := List.find?_some h
      have eq : u.root = r.entry.name := of_decide_eq_true yes
      exact congrArg some (AssetABI.unique abi.distinct (List.mem_of_find?_eq_some h)
        declared (eq.trans root.symm))
  have listed : row fs r sig ∈ rows table sigs fs :=
    List.mem_filterMap.mpr ⟨r,mem,by rw [take]; rfl⟩
  have present : references sig b ∈ (row fs r sig).2 :=
    List.mem_filterMap.mpr ⟨s,here,by rw [found]; rfl⟩
  have all := List.all_eq_true.mp types _ listed
  obtain ⟨pair,principals⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all _ present)
  obtain ⟨parameters,actors⟩ := Bool.and_eq_true_iff.mp pair
  refine ⟨?_,?_,?_⟩
  · intro p ref
    exact of_decide_eq_true (List.all_eq_true.mp parameters _ ref)
  · intro slot k seen path
    obtain ⟨_,ref⟩ := (authority_iff (sig := sig)).mpr ⟨⟨k,seen⟩,path⟩
    exact of_decide_eq_true (List.all_eq_true.mp actors _ ref)

  · intro slot k seen kind
    have mem : (k,AssetPrincipal.select sig b slot) ∈ (references sig b).principals :=
      List.mem_map.mpr ⟨(slot,k),List.mem_filter.mpr ⟨seen,decide_eq_true kind⟩,rfl⟩
    simpa only [Option.any_eq_true,decide_eq_true_eq] using List.all_eq_true.mp principals _ mem

end SoraSwap.AssetOperandCoverage
