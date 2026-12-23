/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeQuotePlan
import SoraSwap.CodeQuoteLiterals
import SoraSwap.CodeVisible

/-!
Tie the three redemption uses and the mint use to the four physical
writes. An image witness is obtained from the compiled source inventory.
The selected word denotes a result of the checked private call, with
the actual argument ordinal and the table width retained.
-/
namespace SoraSwap.CodeQuoteBinding
open CodePolicy (Loaded)
open CodeQuoteCalls (Slot Order Trace Issued)
open CodeResolved (Dependency)
open CodeQuotePlan (Request results plan)
open N3xExecution.Projection

def card : Slot → CodeCatalog.Card
  | .usdt => CodeCatalog.book[20]
  | .usdc => CodeCatalog.book[21]
  | .kusd => CodeCatalog.book[22]
  | .minted => CodeCatalog.book[29]

def goal (slot : Slot) : CodeRecipes.Goal := ⟨slot.pc,[(slot.label,slot.location,slot.word)]⟩

def dep : Slot → Dependency
  | .minted => .minted ⟨"usdt_in",.quantity⟩ ⟨"usdc_in",.quantity⟩ ⟨"kusd_in",.quantity⟩
  | s => .redeemed s.index ⟨"n3x_amount",.quantity⟩

def token : Slot → String
  | .usdt => "UsdtAsset"
  | .usdc => "UsdcAsset"
  | .kusd => "KusdAsset"
  | .minted => "N3xAsset"

def frame (slot : Slot) : List Dependency :=
  let asset := Dependency.scalar (token slot) .asset
  match slot with
  | .minted => [.authority,asset,dep slot]
  | _ => [.scalar "VaultAccount" .account,.authority,asset,dep slot,.scope]

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem layout (slot : Slot) :
    card slot ∈ CodeCatalog.book ∧ (card slot).owner = CodeRecipes.hub ∧
    CodeOrigin.start (card slot) = slot.pc ∧
    CodeResolved.decode slot.order.job slot.word = some (dep slot) ∧
    CodeResolved.dependencies slot.order.job (goal slot) (card slot) = some (frame slot) ∧
    CodeResolved.checked slot.order.job (card slot) (goal slot) = true := by
  cases slot <;> decide +kernel

variable {files : List Loaded} {x : Loaded} {slot : Slot}

structure Certified (x : Loaded) (slot : Slot) : Prop where
  physical : CodeOrigins.Bound x (card slot)
  programs : CodeQuoteTable.Verified x.file
  literals : CodeQuoteLiterals.Checked x
  caller : CodeQuoteCalls.Checked x slot

theorem located (source : CodeOrigins.Source files) (programs : CodeQuoteTable.All files)
    (literals : CodeQuoteLiterals.All files) (calls : CodeQuoteCalls.All files) (slot : Slot) :
    ∃ x ∈ files, Certified x slot := by
  obtain ⟨listed,owner,_⟩ := layout slot
  obtain ⟨f,present,name,hit⟩ := CodeCatalog.source listed
  obtain ⟨y,mem,site,bound,eqName,ordinal,_⟩ := source f present _ _ hit
  obtain ⟨siteMem,siteOwner⟩ := CodeEntry.member.mp bound.member
  have eq := CodeOrigins.ordinal siteMem listed (eqName.trans name) ordinal
  subst site
  have hub := siteOwner.symm.trans owner
  exact ⟨y,mem,bound,programs y mem hub,literals y mem hub,calls y mem hub slot⟩

variable {n : Nat} {c : Config n} {ctx : Context n} {s : Book} {sc : Nat → Option Nat}
  {t : CodeQuoteEval.Table} {d : Nat} {r : Request} {p : Plan n}

def ticket (c : Config n) (s : Book) : Request → List Nat
  | .deposit a b z => CodeQuoteViews.deposit c a b z (minted c a b z)
  | .burn q => CodeQuoteViews.burn c s q (amounts c s q)

theorem width (c : Config n) (s : Book) (r : Request) :
    r.args.length = r.order.count ∧ (ticket c s r).length = r.order.size := by
  cases r <;> exact ⟨rfl,rfl⟩

theorem returned (ok : CodeQuoteTable.Verified x.file) (precision : CodeQuoteEval.Scales c sc)
    (accepted : plan x.file c ctx s sc t d r = some p) :
    results x.file c ctx s sc t d r = some (ticket c s r) ∧
    CodeQuotePlan.consume c s ctx.actor r (ticket c s r) = some p := by
  unfold plan at accepted
  split at accepted
  · obtain ⟨out,got,used⟩ := Option.bind_eq_some_iff.mp accepted
    have eq : ticket c s r = out := by
      unfold results at got
      cases r with
      | deposit a b z =>
        simp only [Request.order,Request.args,Order.target,CodeQuoteViews.mintTerms ok precision] at got
        unfold quoteMint at got
        simp [apply_ite (Option.map _)] at got
        exact got.2
      | burn q =>
        simp only [Request.order,Request.args,Order.target,CodeQuoteViews.burnTerms ok precision] at got
        unfold quoteAssets at got
        simp [apply_ite (Option.map _)] at got
        exact got.2
    rw [eq]
    exact ⟨got,used⟩
  · contradiction

theorem site (ok : Certified x slot) (mem : x ∈ files) (track : CodeTrack.All files)
    (data : CodeData.All files) (ranks : CodeRanks.All files) :
    CodeResolved.Site x (card slot) slot.order.job (fun _ => true) (goal slot) := by
  have hit := (layout slot).2.2.2.2.2
  simp only [CodeResolved.checked,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hit
  obtain ⟨⟨⟨⟨⟨whereAt,pub⟩,write⟩,links⟩,op⟩,types⟩ := hit
  have owner := whereAt.1.symm.trans ok.physical.delivery.selection.owner.symm
  have listed : slot.order.job ∈ CodeRecipes.jobs := by cases slot <;> decide +kernel
  have abi := List.all_eq_true.mp CodeRecipes.census.2.2.2.1 _ listed
  have profile : CodeRecipes.profile slot.order.job (fun _ => true) = [] := by cases slot <;> rfl
  refine ⟨ok.physical,listed,write,links,abi,pub,whereAt,op,types,ok.caller.header,
    (CodeTrack.instanceOf track mem listed owner _).2,?_,CodeRanks.instanceOf ranks mem listed owner,
    ?_,?_,?_⟩
  · rw [profile]
    obtain ⟨⟨i,terms⟩,used,rfl,rfl⟩ := ok.caller.selected
    exact used
  · rw [owner]; exact data.typed x mem
  · rw [owner]; exact data.defaulted x mem
  · intro _
    rw [profile]
    exact ok.caller.reachable

def Bundle (files : List Loaded) :=
  ∃ x ∈ files, x.file.owner = CodeRecipes.hub ∧ ∀ slot,
    Certified x slot ∧ CodeResolved.Site x (card slot) slot.order.job (fun _ => true) (goal slot)

theorem bundle (source : CodeOrigins.Source files) (programs : CodeQuoteTable.All files)
    (literals : CodeQuoteLiterals.All files) (calls : CodeQuoteCalls.All files)
    (track : CodeTrack.All files) (data : CodeData.All files) (ranks : CodeRanks.All files)
    (unique : (files.map (fun y => y.file.owner)).Nodup) : Bundle files := by
  have owner {y : Loaded} {i : Slot} (h : Certified y i) : y.file.owner = CodeRecipes.hub :=
    (CodeEntry.member.mp h.physical.member).2.symm.trans (layout i).2.1
  obtain ⟨image,mem,cert⟩ := located source programs literals calls .minted
  refine ⟨image,mem,owner cert,?_⟩
  intro slot
  obtain ⟨y,used,ok⟩ := located source programs literals calls slot
  have eq := ImageCatalog.unique unique used mem ((owner ok).trans (owner cert).symm)
  subst y
  exact ⟨ok,site ok mem track data ranks⟩

end SoraSwap.CodeQuoteBinding
