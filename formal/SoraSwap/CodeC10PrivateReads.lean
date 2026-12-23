/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Activation

/-!
Connect the C10 single-argument lookup helpers to the bridge mint and burn
and the RWA redemption payment. The caller and child are symbolic runs in
the same image. Each has its own frame and presence profile. The symbolic
certificate covers every normal child return and every caller selection.
The interpretation below states the additional ABI and storage assumptions
needed to read the resulting asset in a published service frame.
-/
namespace SoraSwap.CodeC10PrivateReads
open CodeC10Policy (Loaded)
open CodeC10Image (text)
open CodeC10Recipes (jobs goals returned entry)
open CodeC10Values (Run)
open CodeC10Track (inspect)
open CodeC10Origin (start)
open CodeC10Control (instruction)
open CodeC10Resolved (decode)
open CodeResolved (Dependency)
open CodeRecipes (Job indexed one route redemption profile)
open CodeCatalog (Card Place)
open CodeFacts (Word Bank)
open CodeSelection (Algebra eval)
open CodePublish (Primitives)
open CodePolicy (number)

inductive Site where
  | inbound
  | outbound
  | nav

namespace Site
open CodeC10Catalog (book)

def card : Site → Card
  | .inbound => book[2]
  | .outbound => book[3]
  | .nav => book[36]

def caller : Site → Job
  | .inbound => jobs[0]
  | .outbound => jobs[1]
  | .nav => jobs[8]

def helper : Site → Job
  | .nav => jobs[9]
  | _ => jobs[2]

def exit : Site → Nat
  | .nav => 740
  | _ => 3938

def loc : Site → Place
  | .inbound => .reg 6
  | .outbound => .reg 4
  | .nav => .stack 56

def index : Site → Nat
  | .nav => 2
  | _ => 1

def name : Site → String
  | .nav => "nav_asset"
  | _ => "local_asset"

def output : Site → Bool → Word
  | .nav, true => indexed 1 1 24 (.param 0)
  | .nav, false => .param 0
  | _, true => indexed 23 1 45 (.param 0)
  | _, false => .value 23 (.lit 34)

def operand (s : Site) :=
  let call := one s.helper.root 1 0
  match s with
  | .nav => indexed 10 1 19 call
  | _ => call

def asset : Site → Bool → Dependency
  | .nav, found => .indexed "MarketNavAsset" .asset
      (if found then .indexed "RedemptionMarket" .name (.param redemption)
       else .param redemption)
  | _, true => .indexed "RouteLocalAsset" .asset (.param route)
  | _, false => .scalar "ListingFeeAsset" .asset

set_option maxRecDepth 8192

theorem listed (s : Site) :
    s.card ∈ book ∧ s.caller ∈ jobs ∧ s.helper ∈ jobs ∧
    s.caller.owner = s.card.owner ∧ s.helper.owner = s.card.owner ∧
    s.caller.params[0]? = s.helper.params[0]? ∧
    s.card.args[s.index]? = some (s.name,s.loc) := by
  cases s <;> decide +kernel

theorem recipe (s : Site) (m : CodeValues.Presence) :
    ∃ g ∈ goals s.caller m, g.start = start s.card ∧ (s.name,s.loc,s.operand) ∈ g.terms := by
  cases s
  · exact ⟨_,List.mem_cons_self,rfl,List.mem_cons_of_mem _ List.mem_cons_self⟩
  · exact ⟨_,List.mem_cons_self,rfl,List.mem_cons_of_mem _ List.mem_cons_self⟩
  · exact ⟨_,List.mem_cons_self,rfl,List.mem_cons_of_mem _ List.mem_cons_self⟩

end Site

variable {files : List Loaded} {x : Loaded} {s : Site} {found : Nat → Bool}
  {b : Bool} {u v : Bank} {i : Nat}

def Selection (x : Loaded) (s : Site) (found : Nat → Bool) (u : Bank) :=
  Run x.file (profile s.caller found) (entry s.caller) (start s.card) u

/-- The single optional read is in the child. Both outcomes have symbolic
paths. A failed assertion need not produce any normal return. -/
def Normal (x : Loaded) (s : Site) (b : Bool) (i : Nat) (v : Bank) :=
  Run x.file (profile s.helper (fun _ => b)) (entry s.helper) i v ∧
    instruction (text x.file) i = .ret

structure Verified (x : Loaded) (s : Site) : Prop where
  selection : CodeC10Origin.Selected x.file s.card
  packet : CodeC10Publish.Verified x.file s.card.pc (number s.card.op)
  caller : CodeC10Track.header x s.caller = true
  helper : CodeC10Track.header x s.helper = true
  fields : ∀ a ∈ CodeC10Data.fields s.card.owner, CodeC10Data.valid x.file a
  reaches : ∀ f, (∃ t, Selection x s f t) ↔ ∀ pc ∈ s.caller.required, f pc = true
  words : ∀ f t, Selection x s f t → (inspect s.loc).run t = some s.operand
  returns : ∀ h, ∃ t, Normal x s h s.exit t
  unique : ∀ h pc t, Normal x s h pc t → pc = s.exit ∧ t (.out 0) = some (s.output h)

theorem atImage (ok : CodeC10Activation.Verified files) (mem : x ∈ files)
    (owner : s.card.owner = x.file.owner) : Verified x s := by
  obtain ⟨card,caller,helper,publicName,privateName,_⟩ := s.listed
  obtain ⟨_,entryProof⟩ := CodeC10Entry.find ok.selection.checked mem
  obtain ⟨selection,packet,_⟩ :=
    entryProof.operands s.card (CodeC10Entry.member.mpr ⟨card,owner⟩)
  have publicOwner := publicName.trans owner
  have privateOwner := privateName.trans owner
  have outer := CodeC10Track.instanceOf ok.facts mem caller publicOwner
  have inner := CodeC10Track.instanceOf ok.facts mem helper privateOwner
  have reach := CodeC10Walk.atImage ok.reachable mem
  obtain ⟨p,ranks⟩ := CodeC10Ranks.instanceOf ok.ranks mem helper privateOwner
  have result (h : Bool) :
      returned s.helper (profile s.helper (fun _ => h)) = some (s.exit,s.output h) := by
    cases s <;> cases h <;> rfl
  have endpoint : s.exit = p.exit :=
    ranks.expected _ (CodeRecipes.classified _ _) _ _ (result true)
  have operand (f t) (run : Selection x s f t) :
      (∀ pc ∈ s.caller.required, f pc = true) ∧ (inspect s.loc).run t = some s.operand := by
    obtain ⟨g,listed,pc,word⟩ := s.recipe (profile s.caller f)
    unfold Selection at run
    rw [← pc] at run
    obtain ⟨present,holds⟩ := (outer f).2.words _ listed _ run
    exact ⟨CodeC10Track.required present,holds _ word⟩
  refine ⟨selection,packet,(outer (fun _ => true)).1,(inner (fun _ => true)).1,?_,?_,
    fun f t run => (operand f t run).2,?_,?_⟩
  · rw [owner]
    exact ok.lookups.typed _ mem
  · intro f
    refine ⟨fun ⟨t,run⟩ => (operand f t run).1,fun required => ?_⟩
    have valid : profile s.caller f ∈ CodeRecipes.scenarios s.caller := by
      have all : s.caller.required.find? (fun pc => !f pc) = none :=
        List.find?_eq_none.mpr (by simpa using required)
      simp only [profile,all]
      exact List.mem_map.mpr ⟨_,CodeRecipes.covered _ _,rfl⟩
    obtain ⟨g,listed,pc,_⟩ := s.recipe (profile s.caller f)
    exact reach _ (List.mem_filter.mpr ⟨caller,beq_iff_eq.mpr publicOwner⟩) _ valid _
      (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨g,listed,pc⟩)))
  · intro h
    have valid : profile s.helper (fun _ => h) ∈ CodeRecipes.scenarios s.helper := by
      cases s <;> cases h <;> decide
    have stop : s.exit ∈ CodeC10Walk.stops s.helper (profile s.helper (fun _ => h)) := by
      apply List.mem_append.mpr
      exact .inr (by rw [result]; exact List.mem_cons_self)
    obtain ⟨t,run⟩ := reach _ (List.mem_filter.mpr ⟨helper,beq_iff_eq.mpr privateOwner⟩) _ valid _ stop
    exact ⟨t,run,by rw [endpoint]; exact ranks.exit.2⟩
  · rintro h pc t ⟨run,ret⟩
    have eq := ((ranks.run run).2.1 ret).trans endpoint.symm
    subst pc
    exact ⟨rfl,((inner _).2.result _ _ (result h)).2 _ run⟩

def Covered (files : List Loaded) :=
  ∀ s : Site, ∃ x ∈ files, Verified x s

theorem covered (ok : CodeC10Activation.Verified files) : Covered files := by
  intro s
  obtain ⟨x,mem,owner⟩ := ok.selection.total s.card s.listed.1
  exact ⟨x,mem,atImage ok mem owner⟩

/-- Substitute only the specified unary call with input parameter zero and
one output in slot zero. Keep any surrounding typed map reads intact. -/
def splice (target : Nat) (v : Bank) : Word → Option Word
  | .result dst 1 0 (.pair (.param 0) (.num 0)) =>
      if dst = target then v (.out 0) else none
  | .value schema (.path field (.encode key arg)) =>
      (splice target v arg).map (indexed schema key field)
  | _ => none

theorem symbolic (ok : Verified x s) (path : Selection x s found u)
    (ret : Normal x s b i v) :
    i = s.exit ∧ v (.out 0) = some (s.output b) ∧
    (inspect s.loc).run u = some s.operand ∧
    (((inspect s.loc).run u).bind (splice s.helper.root v)).bind (decode s.caller) =
      some (s.asset b) := by
  obtain ⟨pc,out⟩ := ok.unique _ _ _ ret
  have arg := ok.words _ _ path
  refine ⟨pc,out,arg,?_⟩
  rw [arg]
  cases s <;> cases b <;>
    simp only [Site.operand,one,indexed,Option.bind_some,splice,ite_true,out,Option.map_some] <;>
    rfl

/-! Concrete interpretation of the named reads. The only shared store is
the snapshot used for these lookups. No consistency is required at other
times. The key is the caller's parameter zero. -/

structure Snapshot (β : Type) where
  scalar : String → AssetABI.Kind → β
  indexed : String → AssetABI.Kind → β → Option β

variable {α β : Type}

def lookup (s : Site) (db : Snapshot β) (key : β) : Option β :=
  match s with
  | .nav => db.indexed "RedemptionMarket" .name key
  | _ => db.indexed "RouteLocalAsset" .asset key

def fallback (s : Site) (db : Snapshot β) (key : β) :=
  match s with
  | .nav => key
  | _ => db.scalar "ListingFeeAsset" .asset

def expected (s : Site) (db : Snapshot β) (key : β) : Option β :=
  let result := (lookup s db key).getD (fallback s db key)
  match s with
  | .nav => db.indexed "MarketNavAsset" .asset result
  | _ => some result

/-- The two valuations interpret words in their respective frames. The
caller uses the actual child's slot zero. Interpret primitive reads only
for typed fields and words present in those banks. The caller's asset
and the result of the optional lookup are not supplied as source facts. -/
structure Coupled (x : Loaded) (s : Site) (u v : Bank) (db : Snapshot β)
    (outer inner : Word → β) (a : Algebra α) (view : α → β) : Prop where
  argument : inner (.param 0) = outer (.param 0)
  slot : ∀ w, v (.out 0) = some w → outer (one s.helper.root 1 0) = inner w
  scalar : ∀ i name schema ty,
    CodeC10Data.valid x.file ⟨i,name,none,schema,ty⟩ →
    v (.out 0) = some (.value schema (.lit i)) →
    inner (.value schema (.lit i)) = db.scalar name ty
  childMap : ∀ i name k schema ty w,
    CodeC10Data.valid x.file ⟨i,name,some k,schema,ty⟩ →
    v (.out 0) = some (indexed schema k i w) →
    db.indexed name ty (inner w) = some (inner (indexed schema k i w))
  callerMap : ∀ loc i name k schema ty w,
    CodeC10Data.valid x.file ⟨i,name,some k,schema,ty⟩ →
    (inspect loc).run u = some (indexed schema k i w) →
    db.indexed name ty (outer w) = some (outer (indexed schema k i w))
  memory : ∀ loc w, (inspect loc).run u = some w →
    view (eval a (CodeOrigin.term loc)) = outer w

variable {db : Snapshot β} {outer inner : Word → β} {a : Algebra α} {view : α → β}
  {p : Primitives α}

theorem handoff (ok : Verified x s)
    (ret : Normal x s (lookup s db (outer (.param 0))).isSome i v)
    (host : Coupled x s u v db outer inner a view) :
    outer (one s.helper.root 1 0) =
      (lookup s db (outer (.param 0))).getD (fallback s db (outer (.param 0))) := by
  generalize present : lookup s db (outer (.param 0)) = row at ret ⊢
  have out := (ok.unique _ _ _ ret).2
  rw [host.slot _ out]
  cases row with
  | none =>
    cases s with
    | nav => exact host.argument
    | inbound | outbound =>
      exact host.scalar 34 "ListingFeeAsset" 23 .asset (ok.fields _ (by decide)) out
  | some value =>
    cases s with
    | inbound | outbound =>
      have field := host.childMap 45 "RouteLocalAsset" 1 23 .asset (.param 0)
        (ok.fields _ (by decide)) out
      rw [host.argument] at field
      exact Option.some.inj (field.symm.trans present)
    | nav =>
      have field := host.childMap 24 "RedemptionMarket" 1 1 .name (.param 0)
        (ok.fields _ (by decide)) out
      rw [host.argument] at field
      exact Option.some.inj (field.symm.trans present)

theorem selected (ok : Verified x s) (path : Selection x s found u)
    (ret : Normal x s (lookup s db (outer (.param 0))).isSome i v)
    (host : Coupled x s u v db outer inner a view) :
    expected s db (outer (.param 0)) = some (view (eval a (CodeOrigin.term s.loc))) := by
  have word := ok.words _ _ path
  unfold expected
  rw [host.memory _ _ word,← handoff ok ret host]
  cases s with
  | inbound | outbound => rfl
  | nav =>
    exact host.callerMap _ 19 "MarketNavAsset" 1 10 .asset (one 657 1 0)
      (ok.fields _ (by decide)) word

/-- The published arguments and service registers agree at every position.
At the asset position both contain the source lookup with its exact
fallback, including the additional map read for the redemption payment. -/
theorem delivered (ok : Verified x s) (path : Selection x s found u)
    (ret : Normal x s (lookup s db (outer (.param 0))).isSome i v)
    (host : Coupled x s u v db outer inner a view)
    (keep : CodeDelivery.Preserves s.card a p view) :
    ∃ asset packet, expected s db (outer (.param 0)) = some asset ∧
      CodeC10Visible.observe x.file s.card a p view = some (packet,packet) ∧
      packet[s.index]? = some asset := by
  obtain ⟨r,t,setup,_,ran,log,del⟩ := CodeC10Origin.delivered ok.selection ok.packet a p
  have standard : CodeC10Publish.original (number s.card.op) p r =
      CodePublish.inputs (number s.card.op) r := by cases s <;> rfl
  have eq := del.preserves β view (by rw [log]; exact keep)
  rw [standard,← del.order,log] at eq
  refine ⟨_,(CodeDelivery.values s.card a).map view,selected ok path ret host,?_,?_⟩
  · simp only [CodeC10Visible.observe,setup,ran,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def,log,eq,CodeDelivery.values]
  · cases s <;> rfl

end SoraSwap.CodeC10PrivateReads
