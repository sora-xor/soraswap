/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeScoped
import SoraSwap.CodeReturns

/-!
A local call through the private router helper keeps the root authority.
An imported router call has a different boundary. For each of the
reviewed local routes, tie the alias operand in the final frame to the
signed authority and its account in the ledger operation.
-/
namespace SoraSwap.CodeSigner
open AssetBinding (Binding schema)
open AssetPath (Site)
open AssetOperands (fields slots Operand)
open AssetIntent (Ticket)
open CodeCatalog (Card book)
open CodePolicy (Loaded)
open CodePassage (History)
open CodeImage (text Root)
open CodeUser (aliases aliasName normalized)
open CodeDelivery (Preserves observe Reads Sale)
open CodeSelection (Algebra eval)

def localSites (c : Card) : List Site :=
  if c.owner = "dlmm.dlmm_router" then
    ["route_swap","route_exact_in_base","route_exact_in_quote"].map fun method =>
      ⟨[c.name ++ "#0",c.owner ++ "." ++ method],c.ordinal,c.op⟩
  else [⟨[c.name],c.ordinal,c.op⟩]

def slot (c : Card) :=
  if c.op = .transfer then
    if c.args.head?.any (fun arg => aliasName arg.1) then "source" else "destination"
  else "account"

def actors := book.filter fun c => !(aliases c).isEmpty

def check (c : Card) :=
  decide ((slot c,.account) ∈ slots c.op) &&
    c.write.args.any (fun pair => pair.1 == slot c && aliasName pair.2) &&
    (localSites c).all fun s => (AssetBinding.bind AssetBindings.all s).any fun b =>
      decide (b.write = c.write) && AssetOperands.rootAuthority b (slot c)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem inventory :
    actors.length = 12 ∧ (actors.flatMap localSites).length = 20 ∧ actors.all check = true := by
  decide +kernel

def hookSites (c : Card) : List Site :=
  if c.owner = "dlmm.dlmm_router" then
    ["dlmm.dlmm_router.route_exact_in_base#0","dlmm.dlmm_router.route_exact_in_quote#1"].map
      fun label => ⟨[c.name ++ "#0",label,"dlmm_hooks.hook_manager.settle_twamm_slice"],c.ordinal,c.op⟩
  else []

/- An imported router's authority is not classified as the signer
    of the enclosing TWAMM request. These are static combinations. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem imported :
    (actors.flatMap hookSites).length = 8 ∧
    (actors.all fun c => (hookSites c).all fun s =>
      (AssetBinding.bind AssetBindings.all s).any fun b =>
        decide (b.write = c.write) && !AssetOperands.rootAuthority b (slot c)) = true := by
  decide +kernel

variable {n i : Nat} {x : Loaded} {c : Card} {b : Binding} {s : Site}
  {o : Ledger.Op n} {t : Ticket} {env : SourceBatch.Inputs n}

theorem signer (w : CodeJournal.Witness env t i x c s b o)
    (uses : aliases c ≠ []) (route : s ∈ localSites c)
    (call : AssetBinding.bind AssetBindings.all s = some b) (live : i < (env.model.word t).length) :
    ∃ id name, (slot c,name) ∈ c.write.args ∧ aliasName name = true ∧
      (slot c,Operand.account id) ∈ fields o ∧
      (t.fields "authority").bind env.resolve.account = some id ∧
      ∀ f, CodeJournal.read (CodeScoped.isolate env t f) t i b (slot c) = some (.account id) := by
  have mem : c ∈ actors :=
    List.mem_filter.mpr ⟨(CodeEntry.member.mp w.selected.site.member).1,by simp [uses]⟩
  have checked := List.all_eq_true.mp inventory.2.2 c mem
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq] at checked
  obtain ⟨⟨decl,⟨⟨key,name⟩,present,eq,alias⟩⟩,review⟩ := checked
  change key = slot c at eq
  subst key
  have localOK := List.all_eq_true.mp review s route
  simp [call,AssetOperands.rootAuthority_iff] at localOK
  rw [w.selected.ledger,← AssetOperands.schema] at decl
  obtain ⟨⟨k,v⟩,field,equal⟩ := List.mem_map.mp decl
  have eq : k = slot c := (Prod.mk.inj equal).1
  subst k
  obtain ⟨id,rfl,account⟩ :=
    w.selected.matched.matched.authority _ _ field localOK.2
  refine ⟨id,name,present,alias,field,account,?_⟩
  intro f
  exact (CodeScoped.same f live b (slot c)).symm.trans (CodeJournal.values w field)

variable {files : List Loaded} {root : Root} {stack xs : List Nat}

/-- The machine authority appears in the same host slot whose ledger
    account is fixed by the request. Interpreting that authority as the
    signed identity on the live host remains a separate obligation. -/
theorem delivery (returns : CodeReturns.All files) (users : CodeUser.All files)
    (member : x ∈ files) (w : CodeJournal.Witness env t i x c s b o)
    (uses : aliases c ≠ []) (route : s ∈ localSites c)
    (call : AssetBinding.bind AssetBindings.all s = some b) (live : i < (env.model.word t).length)
    (entry : root ∈ x.directory)
    (path : History (text x.file) (root.address / 4) ⟨c.pc,stack⟩ xs) :
    ∃ id p before saved, (slot c,Operand.account id) ∈ fields o ∧
      (t.fields "authority").bind env.resolve.account = some id ∧
      (∀ f, CodeJournal.read (CodeScoped.isolate env t f) t i b (slot c) = some (.account id)) ∧
      CodeUser.Matches x c p ∧
      xs = CodePassage.previous c.pc (CodePublish.width (CodePolicy.number c.op)) ++
        (CodePassage.previous (CodeOrigin.stop c) c.count ++ before) ∧
      History (text x.file) (root.address / 4) ⟨CodeOrigin.start c,saved⟩ before ∧
      ∀ (α β : Type) (m : CodeAlias.Machine α) (a : Algebra α) (pub : CodePublish.Primitives α)
        (view : α → β) (source : String → β),
        CodeReturns.Isolated x p m before →
        a.reg = CodeAlias.bank (text x.file) m before → a.authority = m.authority →
        Reads x.file a view (normalized source) →
        (∀ arg ∈ CodeUser.pending c, view (eval a (CodeOrigin.term arg.2)) = source arg.1) →
        Sale c pub view (normalized source) → Preserves c a pub view →
        ∃ frame, observe x.file c a pub view = some frame ∧
          (slot c,view m.authority) ∈ (schema (AssetTrace.kind o.action)).zip frame := by
  obtain ⟨id,name,argument,alias,field,account,privateRead⟩ := signer w uses route call live
  obtain ⟨p,before,saved,hit,split,history,result⟩ :=
    CodeReturns.site returns users member w.selected.site uses entry path
  refine ⟨id,p,before,saved,field,account,privateRead,hit,split,history,?_⟩
  intro α β m a pub view source cells registers host reads other sale keep
  refine ⟨_,result α β m a pub view source cells registers host reads other sale keep,?_⟩
  have size := List.all_eq_true.mp CodeCatalog.sizes.2.2 c
    (CodeEntry.member.mp w.selected.site.member).1
  rw [← w.selected.ledger,CodeDelivery.expected,
    CodeApproval.zipped _ _ _ _ (eq_of_beq size).symm]
  have same : normalized source name = view m.authority := by
    rw [← host,reads.authority]
    simp [normalized,alias,show aliasName "context::authority()" = false by decide]
  exact List.mem_map.mpr ⟨(slot c,name),argument,Prod.ext rfl same⟩

end SoraSwap.CodeSigner
