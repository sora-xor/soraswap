/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeData
import SoraSwap.AssetOperands
import SoraSwap.CodeWalk
import SoraSwap.CodeRanks

/-!
Resolve each outstanding selection to an ABI root and typed inputs.
Use a closed vocabulary for the observed data. In particular a frame
address, an undecoded record or an arbitrary call cannot be a source.
-/
namespace SoraSwap.CodeResolved
open CodeRecipes (Job Goal jobs modes scenarios missing profile goals accepts projected)
open CodeFacts (Word Bank)
open CodeCatalog (Card Place)
open CodePolicy (Loaded)
open CodeValues (Run)
open AssetABI (Kind Param)

inductive Dependency where
  | param (p : Param)
  | authority
  | subject
  | scalar (field : String) (ty : Kind)
  | indexed (field : String) (ty : Kind) (key : Dependency)
  | quantityZero
  | routeAsset (route : Param)
  | redemptionMarket (id : Param)
  | minted (usdt usdc kusd : Param)
  | redeemed (slot : Nat) (amount : Param)
  | scope
  deriving DecidableEq, Repr

def kind : Dependency → Kind
  | .param p => p.kind
  | .authority | .subject => .account
  | .scalar _ t | .indexed _ t _ => t
  | .routeAsset _ => .asset
  | .redemptionMarket _ => .name
  | .scope => .integer
  | .quantityZero | .minted .. | .redeemed .. => .quantity

def field (j : Job) (i s : Nat) (k : Option Nat) :=
  (CodeData.fields j.owner).find? fun a =>
    a.index == i && a.schema == s && a.key == k

def decode (j : Job) : Word → Option Dependency
  | .param i => j.params[i]?.map Dependency.param
  | .authority => some .authority
  | .lit i => if CodeData.zero j.owner = some i then some .quantityZero else none
  | .value s (.lit i) => (field j i s none).map fun a => .scalar a.name a.ty
  | .value s (.path i (.encode k key)) => do
      let a ← field j i s (some k)
      let arg ← decode j key
      if kind arg = .name then some (.indexed a.name a.ty arg) else none
  | .result target size slot args => do
      let p ← j.params[0]?
      if args = .pair (.param 0) (.num 0) then
        if j.owner = CodeRecipes.bridge ∧ target = 4087 ∧ size = 1 ∧ slot = 0 ∧ p.kind = .name then
          some (.routeAsset p)
        else if j.owner = CodeRecipes.market ∧ target = 681 ∧ size = 1 ∧ slot = 0 ∧ p.kind = .name then
          some (.redemptionMarket p)
        else if j.owner = CodeRecipes.hub ∧ target = 2821 ∧ size = 6 ∧ slot < 3 ∧ p.kind = .quantity then
          some (.redeemed slot p)
        else none
      else if j.owner = CodeRecipes.hub ∧ Word.result target size slot args = CodeRecipes.minted then
        let q ← j.params[1]?
        let r ← j.params[2]?
        if [p.kind,q.kind,r.kind] = [.quantity,.quantity,.quantity] then some (.minted p q r)
        else none
      else none
  | _ => none

abbrev Arg := String × Place

def find (g : Goal) (a : Arg) :=
  g.terms.find? fun t => decide ((t.1,t.2.1) = a)

def input (j : Job) (g : Goal) (a : Arg) : Option Dependency :=
  match a.2 with
  | .authority => some .authority
  | .subject => some .subject
  | .state _ _ => (AssetBindings.scalars.lookup (j.owner,a.1)).map (.scalar a.1)
  | _ => if CodeUser.aliasName a.1 then some .authority
         else (find g a).bind fun t => decode j t.2.2

def schema : AssetAccess.Op → List Kind
  | .transfer => [.account,.account,.asset,.quantity]
  | .burn | .mint => [.account,.asset,.quantity]
  | .register => []

def writer (j : Job) (c : Card) :=
  (AssetBinding.get AssetBindings.all (j.owner ++ "." ++ j.method)).any fun f =>
    decide (f.params = (j.params ++ CodeRecipes.added j).map Param.key) &&
    (f.name == c.name || (j.owner == CodeRecipes.bridge && f.calls.any fun edge =>
      edge.target == c.name && edge.args.all fun pair => pair.1 == pair.2))

def dependencies (j : Job) (g : Goal) (c : Card) : Option (List Dependency) := do
  let args ← c.args.mapM (input j g)
  return args ++ if c.op = .transfer then [.scope] else []

/-- The current source signature. `added` accounts for later parameters. -/
def signature (j : Job) : AssetABI.Signature :=
  ⟨j.owner ++ "." ++ j.method,j.params ++ CodeRecipes.added j⟩

def localSite (j : Job) (c : Card) : AssetPath.Site :=
  let root := (signature j).root
  let stack := if c.name = root then [root] else [c.name ++ "#0",root]
  ⟨stack,c.ordinal,c.op⟩

def binding (j : Job) (c : Card) := AssetBinding.bind AssetBindings.all (localSite j c)

def fallback (j : Job) (slot : String) :=
  j.owner == CodeRecipes.market && j.root == 129 && slot == "destination"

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
  decide (c.owner = j.owner ∧ CodeOrigin.start c = g.start ∧ CodeInputs.remaining c = g.slots) &&
  !j.privateRead && writer j c && aligned j c g && decide (c.op ≠ .register) &&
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
  bound : CodeOrigins.Bound x c
  job : j ∈ jobs
  method : writer j c = true
  links : aligned j c g = true
  abi : CodeRecipes.signatures j = true
  publicRoot : j.privateRead = false
  location : accepts j c g
  ordinary : c.op ≠ .register
  types : c.args.map (fun a => (input j g a).map kind) = (schema c.op).map some
  header : CodeTrack.header x j = true
  proof : CodeTrack.Checked x.file j (profile j found)
  goal : g ∈ goals j (profile j found)
  ranks : ∃ plan, CodeRanks.Valid (CodeImage.text x.file) j plan
  reads : ∀ a ∈ CodeData.fields j.owner, CodeData.valid x.file a
  zeros : ∀ i, CodeData.zero j.owner = some i → CodeData.zeroPayload x.file i
  path : (∀ pc ∈ j.required, found pc = true) → ∃ t, Run x.file (profile j found) j.entry g.start t

theorem resolve (track : CodeTrack.All files) (walk : CodeWalk.All files) (data : CodeData.All files)
    (ranks : CodeRanks.All files) (mem : x ∈ files) (bound : CodeOrigins.Bound x c)
    (card : c ∈ projected) :
    ∃ j, ∀ found, ∃ g, Site x c j found g := by
  obtain ⟨plan,job,modesOk⟩ := List.any_eq_true.mp (List.all_eq_true.mp complete c card)
  refine ⟨plan,fun present => ?_⟩
  obtain ⟨goal,listed,hit⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp modesOk _ (CodeRecipes.classified plan present))
  simp only [checked,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hit
  obtain ⟨⟨⟨⟨⟨whereAt,pub⟩,write⟩,links⟩,op⟩,types⟩ := hit
  have owner := whereAt.1.symm.trans bound.delivery.selection.owner.symm
  obtain ⟨head,verified⟩ := CodeTrack.instanceOf track mem job owner present
  have abi := List.all_eq_true.mp CodeRecipes.census.2.2.2.1 _ job
  refine ⟨goal,bound,job,write,links,abi,pub,whereAt,op,types,head,verified,listed,
    CodeRanks.instanceOf ranks mem job owner,?_,?_,?_⟩
  · rw [owner]; exact data.typed x mem
  · rw [owner]; exact data.defaulted x mem
  intro required
  have ok : profile plan present ∈ scenarios plan := by
    have all : plan.required.find? (fun i => !present i) = none :=
      List.find?_eq_none.mpr (by simpa using required)
    simp only [profile,all]
    exact List.mem_map.mpr ⟨_,CodeRecipes.covered _ _,rfl⟩
  exact CodeWalk.atImage walk mem plan (List.mem_filter.mpr ⟨job,beq_iff_eq.mpr owner⟩)
    _ ok _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨goal,listed,rfl⟩)))

theorem Site.reached (site : Site x c j found g)
    (run : Run x.file (profile j found) j.entry (CodeOrigin.start c) s) :
    (∀ pc ∈ j.required, found pc = true) ∧ CodeTrack.Holds g s := by
  rw [site.location.2.1] at run
  obtain ⟨ok,words⟩ := site.proof.words _ site.goal _ run
  exact ⟨CodeTrack.required ok,words⟩

theorem Site.iff_required (site : Site x c j found g) :
    (∃ t, Run x.file (profile j found) j.entry (CodeOrigin.start c) t) ↔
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

end SoraSwap.CodeResolved
