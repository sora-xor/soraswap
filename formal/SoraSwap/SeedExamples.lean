/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetPermitExamples
import SoraSwap.PostedHistory

/-! Four-party synthetic approvals for the factory, owner, executor and vault. -/
namespace SoraSwap.SeedExamples
open AssetPermitExamples (network users request fields body)
open AssetPermit (Approval matchesRequest)
open PostedHistory (Policy lookup lookup_iff batch)
open AssetInstruction (Instruction Resolution)
open AssetPayload (Fields)
open AssetABI (Param)

def resolve : Resolution 4 where
  account s := match s with
    | "alice" => some 0
    | "factory" => some 1
    | "treasury" => some 2
    | "vault" => some 3
    | _ => none
  asset := AssetPermitExamples.resolve.asset
  storage :=
    { imported := fun _ _ => none
      accountAt := fun addr key =>
        if addr = "launchpad.sale_factory" ∧ key = "FactoryAccount" then some 1 else none
      assetAt := fun _ _ => none
      subject := fun _ => none
      mapAt := fun _ _ _ => none
      observed := fun _ _ _ _ => none
      scale := fun _ => 28
      amountAt := fun _ _ _ _ _ => none }

def approve (address method : String) (params : List Param) (args : Fields)
    (lines : List (Instruction 4)) : Approval 4 :=
  ⟨⟨0,request address method (AssetPayload.encode args),address,address,method,
    ⟨address ++ "." ++ method,params⟩,args⟩,lines⟩

theorem instantiate (address method : String) (params : List Param) (args : Fields)
    (lines : List (Instruction 4))
    (mem : (⟨address ++ "." ++ method,params⟩ : AssetABI.Signature) ∈ AssetSignatures.all)
    (keys : (params.map Param.key).all (fun k => decide (':' ∉ BodyCodec.quote k)) = true)
    (shape : (args.map Prod.fst).isPerm (params.map Param.key) = true) :
    AssetPermit.compile network users AssetSignatures.all resolve (approve address method params args lines) =
      (AssetValues.decode args params).bind fun vs =>
        lines.mapM (AssetInstruction.issue resolve "alice" vs) := by
  let a := approve address method params args lines
  have outer : a.ticket.fields = fields address method (AssetPayload.encode args) :=
    body _ _ _ (fun _ => AssetPayload.framed)
  have valid : a.ticket.check network users AssetSignatures.all = true := by
    apply AssetIntent.check_iff.mpr
    refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_,?_,rfl,rfl,mem,?_⟩
    all_goals rw [outer]
    all_goals try rfl
    apply (AssetPayload.read_iff ?_).mpr
    · exact ⟨List.isPerm_iff.mp shape,rfl⟩
    · exact fun k h => of_decide_eq_true (List.all_eq_true.mp keys k h)
  change AssetPermit.compile network users AssetSignatures.all resolve a = _
  rw [AssetPermit.compile,valid]
  rfl

structure Item where
  approval : Approval 4
  ops : List (Ledger.Op 4)
  accepted : CanonicalRequest.Valid approval.ticket.request
  compiled : AssetPermit.compile network users AssetSignatures.all resolve approval = some ops

def policy (items : List Item) : Policy 4 :=
  ⟨network,users,resolve,items.map Item.approval⟩

def allow : Ledger.Admit 4 := fun _ _ => true

def call (i : Item) (auth : Ledger.Admit 4 := allow) : MultiSigner.Call 4 :=
  ⟨⟨⟨i.approval.ticket.signature.root,true,.assetOps,.write .transfer⟩,auth,i.ops⟩,
    some (i.approval.ticket.key,⟨i.approval.ticket.request,i.accepted⟩)⟩

def method (a : Approval 4) := a.ticket.method

private theorem valid (i : Item) :
    AssetIntent.Valid network users AssetSignatures.all i.approval.ticket := by
  have yes := i.compiled
  exact (AssetPermit.compile_iff.mp yes).1

theorem selected {items : List Item} {i : Item}
    (distinct : ((policy items).approvals.map method).Nodup) (mem : i ∈ items)
    (auth : Ledger.Admit 4 := allow) :
    lookup (policy items) (batch (call i auth)) = some i.approval := by
  have compiled := i.compiled
  obtain ⟨typed,issued⟩ := AssetPermit.compile_iff.mp compiled
  refine lookup_iff.mpr ⟨_,_,rfl,rfl,?_,typed,issued⟩
  let matchI : Approval 4 → Bool := matchesRequest i.approval.ticket.key i.approval.ticket.request
  let ys := (policy items).approvals.filter matchI
  have present : i.approval ∈ (policy items).approvals := List.mem_map_of_mem mem
  have found : i.approval ∈ ys := List.mem_filter.mpr ⟨present,decide_eq_true ⟨rfl,rfl⟩⟩
  have unique (b : Approval 4) (hb : b ∈ ys) : b = i.approval := by
    obtain ⟨inside,eq⟩ := List.mem_filter.mp hb
    apply AssetABI.unique distinct inside present
    have req := (of_decide_eq_true eq).2
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp inside
    have same : j.approval.ticket.fields = i.approval.ticket.fields := by
      rw [AssetIntent.Ticket.fields,req]; rfl
    exact Option.some.inj ((valid j).entry.symm.trans (same.symm ▸ typed.entry))
  have nd : (ys.map method).Nodup := (List.filter_sublist.map method).nodup distinct
  change ys = [i.approval]
  cases h : ys with
  | nil => rw [h] at found; contradiction
  | cons b bs =>
    have head := unique b (by rw [h]; exact .head _)
    subst b
    cases bs with
    | nil => rfl
    | cons a as =>
      have rest := unique a (by rw [h]; exact .tail _ (.head _))
      subst a
      simp [h] at nd

end SoraSwap.SeedExamples
