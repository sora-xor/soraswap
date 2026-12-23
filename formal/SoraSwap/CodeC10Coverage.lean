/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Computed
import SoraSwap.CodeC10Launch
import SoraSwap.CodeC10RouteLink
import SoraSwap.CodeC10Delivery

/-!
Each direct service in a particular execution history has one source write,
a complete setup and a proof for the inputs of its own frame. These proofs
have distinct host assumptions.
-/
namespace SoraSwap.CodeC10Coverage
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open CodeC10Image (Root text)
open CodeC10Catalog (book)
open CodeCatalog (Card Place)
open CodeC10Helper (helper)
open CodeC10Recipes (projected)
open CodeC10Issue (registration issuance)
open CodeC10RouteTable (owner debit credit)
open CodeC10TargetFlow (History Sequential)
open CodePolicy (number)
open AssetAccess (Entry)

def route (base incoming : Bool) : Card :=
  let i := if base then 0 else 2
  let asset := if base = incoming then ("BaseAsset",Place.state 14 13)
               else ("QuoteAsset",Place.state 15 13)
  let trader := ("trader",Place.reg 8)
  let router := ("RouterContractAccount",Place.state 16 1)
  if incoming then
    ⟨owner,"route_swap_impl",i,debit base,.transfer,18,
      [trader,router,asset,("amount_in",.reg 24)]⟩
  else
    ⟨owner,"route_swap_impl",i+1,credit base,.transfer,18,
      [router,trader,asset,("amount_out",.reg 5)]⟩

def routes := [route true true,route true false,route false true,route false false]
def supply := [registration,issuance]
def groups := [projected,book.filter helper,routes,supply]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32768 in
theorem partition :
    groups.map List.length = [21,15,4,2] ∧
    groups.flatten.Nodup ∧
    (book.all fun c => decide (c ∈ groups.flatten)) = true ∧
    (groups.flatten.all fun c => decide (c ∈ book)) = true ∧
    (groups.map fun g => (g.flatMap CodeDelivery.residual).length) = [48,58,8,4] := by
  decide +kernel

structure Verified (files : List Loaded) (bundle : List Entry) (table : Table) : Prop where
  delivery : CodeC10Delivery.Verified files bundle table
  facts : CodeC10Activation.Verified files
  helpers : CodeC10Helper.Verified files
  computed : CodeC10Computed.All files
  router : CodeC10RouteLink.All files table
  issue : ∃ x ∈ files, CodeC10Issue.Verified x
  names : (files.map fun x => x.file.owner).Nodup

def Covered (files : List Loaded) (table : Table) (x : Loaded) (c : Card) :=
  (c ∈ projected ∧ ∃ j, ∀ found, ∃ g, CodeC10Activation.Activation x c j found g) ∨
  (helper c = true ∧ (∃ p, CodeC10Helper.Matches x c p) ∧
    (CodeC10Helper.pending c ≠ [] → ∃ k, c = CodeC10Computed.card k ∧ CodeC10Computed.Verified x k)) ∨
  (c ∈ routes ∧ CodeC10RouteLink.Connected files table x) ∨
  (c ∈ supply ∧ CodeC10Issue.Verified x)

variable {files : List Loaded} {bundle : List Entry} {table : Table}
  {x : Loaded} {c : Card} {r : Root} {s : CodeFlow.State} {prior : List Nat} {id : Nat}

theorem inputs (ok : Verified files bundle table) (mem : x ∈ files)
    (card : c ∈ book) (owns : c.owner = x.file.owner) : Covered files table x c := by
  have any := of_decide_eq_true (List.all_eq_true.mp partition.2.2.1 c card)
  simp only [groups,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_append] at any
  rcases any with goal | formal | routed | sale
  · exact .inl ⟨goal,CodeC10Activation.atImage ok.facts mem owns goal⟩
  · have kind := (List.mem_filter.mp formal).2
    refine .inr (.inl ⟨kind,CodeC10Helper.matched ok.helpers.helpers mem
      (CodeC10Entry.member.mpr ⟨card,owns⟩) kind,?_⟩)
    intro remaining
    have computed : c ∈ ((book.filter helper).filter fun a => !(CodeC10Helper.pending a).isEmpty) :=
      List.mem_filter.mpr ⟨formal,by simp [remaining]⟩
    rw [CodeC10Computed.catalog.1,List.mem_cons,List.mem_singleton] at computed
    rcases computed with rfl | rfl
    · exact ⟨.margin,rfl,ok.computed x mem .margin owns.symm⟩
    · exact ⟨.perps,rfl,ok.computed x mem .perps owns.symm⟩
  · refine .inr (.inr (.inl ⟨routed,ok.router x mem ?_⟩))
    rw [← owns]
    simp only [routes,List.mem_cons,List.not_mem_nil,or_false] at routed
    rcases routed with rfl | rfl | rfl | rfl <;> rfl
  · obtain ⟨y,found,proof⟩ := ok.issue
    have name : x.file.owner = y.file.owner := by
      rw [← owns,proof.owned]
      simp only [supply,List.mem_cons,List.not_mem_nil,or_false] at sale
      rcases sale with rfl | rfl <;> rfl
    have same := ImageCatalog.unique ok.names mem found name
    exact .inr (.inr (.inr ⟨sale,same.symm ▸ proof⟩))

theorem reached (ok : Verified files bundle table) (mem : x ∈ files)
    (entry : r ∈ x.directory) (ran : History (text x.file) (r.address / 4) s prior)
    (direct : CodePublish.Direct id)
    (seen : CodeC10Control.instruction (text x.file) s.pc = .host id) :
    ∃ c ∈ book, c.owner = x.file.owner ∧ c.pc = s.pc ∧ number c.op = id ∧
      (∃ f ∈ AssetBindings.all, f.name = c.name ∧ f.writes[c.ordinal]? = some c.write) ∧
      Sequential (text x.file) (r.address / 4) c.pc (CodeC10Entry.span c) prior ∧
      CodeC10Delivery.Delivered x c ∧ Covered files table x c ∧
      ∀ d ∈ book, d.owner = x.file.owner → d.pc = s.pc → d = c := by
  obtain ⟨a,card,owns,pc,op,binding,_,straight,selection,packet,unique⟩ :=
    CodeC10Entry.reached ok.delivery.writers mem entry ran direct seen
  subst id
  exact ⟨a,card,owns,pc,rfl,binding,straight,fun _ => CodeC10Origin.delivered selection packet,
    inputs ok mem card owns,unique⟩

end SoraSwap.CodeC10Coverage
