/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Data
import SoraSwap.CodeC10Walk
import SoraSwap.CodeC10Ranks
import SoraSwap.CodeC10Entry
import SoraSwap.CodeResolved

/-!
Resolve the C10 activation words to typed dependencies. The signer alias
uses its proved incoming value, including all eight n3x user locations.
A missing mandatory read excludes every selection in this activation.
-/
namespace SoraSwap.CodeC10Resolved
open CodeResolved (Dependency kind Arg find schema writer signature binding)
open CodeRecipes (Job Goal modes scenarios missing profile)
open CodeC10Recipes (jobs goals entry privateRead projected)
open CodeFacts (Word Bank)
open CodeCatalog (Card Place)
open CodeC10Policy (Loaded)
open CodeC10Values (Run)
open CodePolicy (number)
open AssetABI (Kind Param)

def field (j : Job) (i s : Nat) (k : Option Nat) :=
  (CodeC10Data.fields j.owner).find? fun a =>
    a.index == i && a.schema == s && a.key == k

def decode (j : Job) : Word → Option Dependency
  | .param i => j.params[i]?.map Dependency.param
  | .authority => some .authority
  | .lit i => if CodeC10Data.zero j.owner = some i then some .quantityZero else none
  | .value s (.lit i) => (field j i s none).map fun a => .scalar a.name a.ty
  | .value s (.path i (.encode k key)) => do
      let a ← field j i s (some k)
      let arg ← decode j key
      if kind arg = .name then some (.indexed a.name a.ty arg) else none
  | .result target size slot args => do
      let p ← j.params[0]?
      if args = .pair (.param 0) (.num 0) then
        if j.owner = CodeRecipes.bridge ∧ target = 3880 ∧ size = 1 ∧ slot = 0 ∧ p.kind = .name then
          some (.routeAsset p)
        else if j.owner = CodeRecipes.market ∧ target = 657 ∧ size = 1 ∧ slot = 0 ∧ p.kind = .name then
          some (.redemptionMarket p)
        else if j.owner = CodeRecipes.hub ∧ target = 2651 ∧ size = 6 ∧ slot < 3 ∧ p.kind = .quantity then
          some (.redeemed slot p)
        else none
      else if j.owner = CodeRecipes.hub ∧ Word.result target size slot args = CodeC10Recipes.minted then
        let q ← j.params[1]?
        let r ← j.params[2]?
        if [p.kind,q.kind,r.kind] = [.quantity,.quantity,.quantity] then some (.minted p q r)
        else none
      else none
  | _ => none

def input (j : Job) (g : Goal) (a : Arg) : Option Dependency :=
  match a.2 with
  | .authority => some .authority
  | .subject => some .subject
  | .state _ _ => (AssetBindings.scalars.lookup (j.owner,a.1)).map (.scalar a.1)
  | _ => (find g a).bind fun t => decode j t.2.2

def dependencies (j : Job) (g : Goal) (c : Card) : Option (List Dependency) := do
  let args ← c.args.mapM (input j g)
  return args ++ if c.op = .transfer then [.scope] else []

def fallback (j : Job) (slot : String) :=
  j.owner == CodeRecipes.market && j.root == 127 && slot == "destination"

def linked (j : Job) (b : AssetBinding.Binding) (pair : String × Dependency) :=
  match pair.2 with
  | .param p => AssetOperands.reference (signature j) b pair.1 == some p.key
  | .authority => AssetOperands.rootAuthority b pair.1 || fallback j pair.1
  | _ => true

def aligned (j : Job) (c : Card) (g : Goal) :=
  (binding j c).any fun b => decide (b.write = c.write) &&
    (dependencies j g c).any fun ds =>
      (AssetBinding.schema c.op).length ≤ ds.length &&
      ((AssetBinding.schema c.op).zip ds).all (linked j b)

def checked (j : Job) (c : Card) (g : Goal) :=
  decide (c.owner = j.owner ∧ CodeC10Origin.start c = g.start ∧ CodeDelivery.residual c = g.slots) &&
  !(privateRead j) && writer j c && aligned j c g && decide (c.op ≠ .register) &&
  decide (c.args.map (fun a => (input j g a).map kind) = (schema c.op).map some)

set_option maxHeartbeats 30000000
set_option maxRecDepth 32768

theorem complete :
    (projected.all fun c => jobs.any fun j =>
      (modes j).all fun m => (goals j m).any (checked j c)) = true := by
  decide +kernel

variable {files : List Loaded} {x : Loaded} {c : Card} {j : Job} {g : Goal}
    {found : Nat → Bool} {s : Bank}

structure Site (x : Loaded) (c : Card) (j : Job) (found : Nat → Bool) (g : Goal) : Prop where
  bound : CodeC10Origin.Selected x.file c
  job : j ∈ jobs
  method : writer j c = true
  links : aligned j c g = true
  abi : CodeC10Recipes.signatures j = true
  publicRoot : (privateRead j) = false
  location : c.owner = j.owner ∧ CodeC10Origin.start c = g.start ∧ CodeDelivery.residual c = g.slots
  ordinary : c.op ≠ .register
  types : c.args.map (fun a => (input j g a).map kind) = (schema c.op).map some
  header : CodeC10Track.header x j = true
  proof : CodeC10Track.Checked x.file j (profile j found)
  goal : g ∈ goals j (profile j found)
  ranks : ∃ plan, CodeC10Ranks.Valid (CodeImage.text x.file) j plan
  reads : ∀ a ∈ CodeC10Data.fields j.owner, CodeC10Data.valid x.file a
  zeros : ∀ i, CodeC10Data.zero j.owner = some i → CodeC10Data.zeroPayload x.file i
  path : (∀ pc ∈ j.required, found pc = true) → ∃ t, Run x.file (profile j found) (entry j) g.start t

theorem resolve (track : CodeC10Track.All files) (walk : CodeC10Walk.All files) (data : CodeC10Data.All files)
    (ranks : CodeC10Ranks.All files) (mem : x ∈ files) (bound : CodeC10Origin.Selected x.file c)
    (card : c ∈ projected) :
    ∃ j, ∀ found, ∃ g, Site x c j found g := by
  obtain ⟨plan,job,modesOk⟩ := List.any_eq_true.mp (List.all_eq_true.mp complete c card)
  refine ⟨plan,fun present => ?_⟩
  obtain ⟨goal,listed,hit⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp modesOk _ (CodeRecipes.classified plan present))
  simp only [checked,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hit
  obtain ⟨⟨⟨⟨⟨whereAt,pub⟩,write⟩,links⟩,op⟩,types⟩ := hit
  have owner := whereAt.1.symm.trans bound.owner.symm
  obtain ⟨head,verified⟩ := CodeC10Track.instanceOf track mem job owner present
  have abi := List.all_eq_true.mp CodeC10Recipes.census.2.2.2.1 _ job
  refine ⟨goal,bound,job,write,links,abi,pub,whereAt,op,types,head,verified,listed,
    CodeC10Ranks.instanceOf ranks mem job owner,?_,?_,?_⟩
  · rw [owner]; exact data.typed x mem
  · rw [owner]; exact data.defaulted x mem
  intro required
  have ok : profile plan present ∈ scenarios plan := by
    have all : plan.required.find? (fun i => !present i) = none :=
      List.find?_eq_none.mpr (by simpa using required)
    simp only [profile,all]
    exact List.mem_map.mpr ⟨_,CodeRecipes.covered _ _,rfl⟩
  exact CodeC10Walk.atImage walk mem plan (List.mem_filter.mpr ⟨job,beq_iff_eq.mpr owner⟩)
    _ ok _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨goal,listed,rfl⟩)))

theorem Site.reached (site : Site x c j found g)
    (run : Run x.file (profile j found) (entry j) (CodeC10Origin.start c) s) :
    (∀ pc ∈ j.required, found pc = true) ∧ CodeC10Track.Holds g s := by
  rw [site.location.2.1] at run
  obtain ⟨ok,words⟩ := site.proof.words _ site.goal _ run
  exact ⟨CodeC10Track.required ok,words⟩

theorem Site.iff_required (site : Site x c j found g) :
    (∃ t, Run x.file (profile j found) (entry j) (CodeC10Origin.start c) t) ↔
    ∀ pc ∈ j.required, found pc = true := by
  refine ⟨fun ⟨_,run⟩ => (site.reached run).1,fun ok => ?_⟩
  rw [site.location.2.1]
  exact site.path ok

theorem Site.typed (site : Site x c j found g) {a : Arg} (mem : a ∈ c.args) :
    ∃ d, input j g a = some d := by
  cases h : input j g a with
  | some d => exact ⟨_,rfl⟩
  | none =>
    have member := List.mem_map_of_mem (f := fun b => (input j g b).map kind) mem
    rw [site.types,h] at member
    simp at member

end SoraSwap.CodeC10Resolved
