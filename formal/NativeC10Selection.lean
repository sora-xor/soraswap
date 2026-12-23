/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Authority

/-!
Bind the live snapshot to the compiled C10 directory and reviewed source
plan. The typed grant must refer to the selected deployed address even
when several instances use the same image.
-/
namespace SoraSwap.NativeC10Selection
open Iroha (AccountId)
open NativeC10Identity (Catalog Snapshot World Live)
open NativeC10Grants (Granted)
open CodeC10Policy (Loaded)
open CodeC10Selectors (Verified Row Linked)
open AssetAccess (Entry Role)
open CodeC10Image (header)
open CodeC10HostFrame (Word)

def endpoint (w : World) (x : Snapshot) :=
  (w.manifest x.address x.code).map fun name => name ++ "." ++ x.entry

def Selected (catalog : Catalog) (files : List Loaded) (bundle : List Entry)
    (w : World) (x : Snapshot) (e : Entry) :=
  e ∈ bundle ∧ endpoint w x = some e.name ∧ x.auth = CodeC10Selectors.expected e.role ∧
    ∃ row ∈ catalog, ∃ file ∈ files, ∃ u ∈ file.directory, Linked catalog row file u e ∧
      w.manifest x.address x.code = some row.contract ∧ x.entry = row.selector ∧
      (∀ name, x.auth = .permission name →
        CodeC10Selectors.InstanceScope (header file.file) name ∧
        Granted w.grants x.caller (.instanceGrant x.address name))

variable {files : List Loaded} {bundle : List Entry} {catalog : Catalog} {w : World}
  {x : Snapshot} {nested : Bool} {subject : AccountId} {e : Entry}

theorem selected (ok : Verified files bundle catalog) (live : Live catalog w nested x subject) :
    ∃ e, Selected catalog files bundle w x e := by
  obtain ⟨c,row,seen,mem,contract,selector,auth,_⟩ := live.declared
  obtain ⟨file,inside,u,root,entry,source,link⟩ := ok.forRow mem
  refine ⟨entry,source,?_,auth.symm.trans link.authorization,row,mem,file,inside,u,root,link,
    by rw [contract]; exact seen,selector.symm,?_⟩
  · simp [endpoint,seen,link.name,CodeC10Selectors.Row.name,contract,selector]
  · intro name named
    exact ⟨link.instanceBytes (auth.trans named),live.named named⟩

theorem atName (ok : Verified files bundle catalog) (live : Live catalog w nested x subject)
    (source : e ∈ bundle) (found : endpoint w x = some e.name) :
    Selected catalog files bundle w x e := by
  obtain ⟨e',claim⟩ := selected ok live
  have eq := CodeC10Selectors.unique ok.names claim.1 source
    (Option.some.inj (claim.2.1.symm.trans found))
  exact eq ▸ claim

theorem Selected.assetOps (sel : Selected catalog files bundle w x e)
    (role : e.role = .assetOps) :
    x.auth = .permission "AssetOps" ∧
    Granted w.grants x.caller (.instanceGrant x.address "AssetOps") ∧
    ∃ file ∈ files, CodeC10Selectors.InstanceScope (header file.file) "AssetOps" := by
  obtain ⟨_,_,same,_,_,file,inside,_,_,_,_,_,grant⟩ := sel
  have name : x.auth = .permission "AssetOps" := by rw [same,role]; rfl
  have evidence := grant _ name
  exact ⟨name,evidence.2,file,inside,evidence.1⟩

def method (event : CodeC10Events.Event Word String) :=
  event.image.file.owner ++ "." ++ event.entry.method

variable {event : CodeC10Events.Event Word String}

theorem writer (ok : Verified files bundle catalog)
    (valid : CodeC10Events.Valid files event)
    (live : Live catalog w nested x subject) (name : endpoint w x = some (method event)) :
    ∃ entry, Selected catalog files bundle w x entry ∧
      CodeC10Policy.Match event.image.file event.entry entry ∧
      entry.mutable = true ∧ AssetAccess.admit entry event.card.op = true ∧
      (event.card.op ≠ .transfer →
       entry.role = .assetOps ∧ entry.name ∈ AssetAccess.issuers event.card.op) := by
  have hit : (event.image.file,event.entry) ∈ CodeC10Policy.inventory files :=
    List.mem_flatMap.mpr ⟨event.image,valid.file,List.mem_map.mpr ⟨_,valid.root,rfl⟩⟩
  obtain ⟨entry,inside,policy⟩ := ok.control.methods _ _ hit
  have found : endpoint w x = some entry.name := by rw [policy.named]; exact name
  have word := CodeC10Control.syscalls.mp valid.fetched
  rw [CodeImage.fetch_eq] at word
  have proof := policy.execution _ (CodeC10TargetFlow.run valid.path) _ word
  exact ⟨entry,atName ok live inside found,policy,(proof.2.2.1 event.card.op rfl).2⟩

theorem issuance (ok : Verified files bundle catalog)
    (valid : CodeC10Events.Valid files event)
    (live : Live catalog w nested x subject) (name : endpoint w x = some (method event))
    (issue : event.card.op ≠ .transfer) :
    x.auth = .permission "AssetOps" ∧
    Granted w.grants x.caller (.instanceGrant x.address "AssetOps") ∧
    method event ∈ AssetAccess.issuers event.card.op := by
  obtain ⟨entry,selected,policy,_,_,rule⟩ := writer ok valid live name
  have required := selected.assetOps (rule issue).1
  exact ⟨required.1,required.2.1,by rw [method,← policy.named]; exact (rule issue).2⟩

end SoraSwap.NativeC10Selection
