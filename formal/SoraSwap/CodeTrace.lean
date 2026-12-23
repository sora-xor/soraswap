/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeDispatch
import SoraSwap.ImageCatalog

/-!
Start with a name and entry PC decoded from the raw artifact, and the
host instruction fetched on a run. No source mask, matching plan or
precomputed path is supplied by the caller. An external hop requires
the actual child's name to be among the parent's direct imports.
-/
namespace SoraSwap.CodeTrace
open AssetAccess (Entry Op Plan)
open CodeImage (header text)
open CodePolicy (Loaded number)
open CodeDispatch (Site children Chain Coverage)
open CodeFlow (State Run instruction)

structure Fetch (files : List Loaded) (name : String) (id : Nat) : Prop where
  seen : ∃ x ∈ files, ∃ method pc,
    (method,pc) ∈ CodeHeader.entries (header x.file) ∧
    name = x.file.owner ++ "." ++ method ∧
    ∃ s : State, Run (text x.file) (pc / 4) s ∧
      CodeFlow.decode s.pc (CodeHeader.part x.file.raw (x.file.offset + s.pc * 4) 4) = .host id

inductive Invoked (files : List Loaded) (bundle : List Entry) (id : Nat) : Entry → Prop
  | localCall {e} : Fetch files e.name id → Invoked files bundle id e
  | nested {e b} : Fetch files e.name 0xa9 → b ∈ bundle →
      b.name ∈ (children e.plan).map Prod.fst →
      Invoked files bundle id b → Invoked files bundle id e

variable {files : List Loaded} {bundle : List Entry} {e : Entry} {id : Nat} {op : Op}

structure Review (files : List Loaded) (bundle : List Entry) : Prop where
  coverage : Coverage files bundle
  names : (bundle.map Entry.name).Nodup
  links : CodeDispatch.links bundle = true
  policy : AssetAccess.approved bundle = true

theorem fetch (ok : Review files bundle) (member : e ∈ bundle) (call : Fetch files e.name id) :
    Site files e id ∧ id ∈ CodeFlow.services ∧ id ∉ CodeDispatch.excluded := by
  obtain ⟨x,loaded,method,pc,entry,who,s,run,word⟩ := call.seen
  rw [← CodeImage.fetch_eq] at word
  have listed := (CodeHeader.checked (h := header x.file) (by
    have good := x.proof.valid
    simp only [CodeImage.layout,Bool.and_eq_true] at good
    exact good.2)).1
  rw [Option.some.inj (listed.symm.trans x.proof.directory)] at entry
  obtain ⟨r,inside,h⟩ := List.mem_map.mp entry
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  have atFile : (x.file,r) ∈ CodePolicy.inventory files :=
    List.mem_flatMap.mpr ⟨x,loaded,List.mem_map.mpr ⟨r,inside,rfl⟩⟩
  obtain ⟨b,inBundle,matchB⟩ := ok.coverage.direct.methods _ _ atFile
  have equal := ImageCatalog.unique ok.names inBundle member (matchB.named.trans who.symm)
  subst b
  have live := (matchB.embedded.2.2.2.2 s run).1
  exact ⟨⟨_,_,atFile,matchB,_,(CodeFlow.stack run).1,word⟩,
    (matchB.execution s run id word).1,ok.coverage.restricted x loaded _ live id word⟩

theorem host (ok : Review files bundle) (member : e ∈ bundle) (trace : Invoked files bundle id e) :
    id ∈ CodeFlow.services ∧ id ∉ CodeDispatch.excluded := by
  induction trace with
  | localCall h => exact (fetch ok member h).2
  | nested _ b _ _ ih => exact ih b

theorem chain (ok : Review files bundle) (member : e ∈ bundle)
    (trace : Invoked files bundle (number op) e) : Chain files bundle op e := by
  induction trace with
  | localCall h => exact .localSite (fetch ok member h).1
  | @nested a b call mem found _ ih =>
    obtain ⟨⟨name,plan⟩,edge,same⟩ := List.mem_map.mp found
    have link := List.all_eq_true.mp (List.all_eq_true.mp ok.links a member) _ edge
    simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at link
    obtain ⟨c,here,root,body⟩ := link
    have equal := ImageCatalog.unique ok.names here mem (root.trans same)
    subst c
    exact .remote mem (by rw [body,root]; exact edge) (fetch ok member call).1 (ih mem)

structure Permission (bundle : List Entry) (e : Entry) (op : Op) : Prop where
  listed : e.name ∈ AssetAccess.origins bundle op
  mutable : e.mutable = true
  admitted : AssetAccess.admit e op = true
  supply : op ≠ .transfer → e.role = .assetOps ∧ e.name ∈ AssetAccess.issuers op
  exception : e.role ≠ .assetOps → op = .transfer ∧
    ((e.role = .anyone ∧ e.name = AssetAccess.stale) ∨ (e.role = .admin ∧ e.name = AssetAccess.sync))

theorem permission (ok : Review files bundle) (member : e ∈ bundle)
    (trace : Invoked files bundle (number op) e) : Permission bundle e op := by
  have route := (ok.coverage.exact e member op).mp (chain ok member trace)
  exact ⟨(AssetAccess.origins_iff _).mpr ⟨e,member,rfl,route⟩,
    AssetAccess.mutating ok.policy member route,AssetAccess.approved_iff.mp ok.policy e member op route,
    AssetAccess.supply ok.policy member route,AssetAccess.exception ok.policy member route⟩

structure Result (files : List Loaded) (bundle : List Entry) : Prop where
  reviewed : Review files bundle
  restricted : ∀ e ∈ bundle, ∀ id, Invoked files bundle id e →
    id ∈ CodeFlow.services ∧ id ∉ CodeDispatch.excluded
  permitted : ∀ e ∈ bundle, ∀ op, Invoked files bundle (number op) e → Permission bundle e op
  readOnly : ∀ e ∈ bundle, e.mutable = false → ∀ op, ¬ Invoked files bundle (number op) e
  exact : ∀ name op, name ∈ AssetAccess.origins bundle op ↔
    ∃ e ∈ bundle, e.name = name ∧ Chain files bundle op e

theorem verified (checked : Coverage files bundle) (names : (bundle.map Entry.name).Nodup)
    (links : CodeDispatch.links bundle = true) (policy : AssetAccess.approved bundle = true) :
    Result files bundle := by
  have ok : Review files bundle := ⟨checked,names,links,policy⟩
  refine ⟨ok,fun _ mem _ => host ok mem,fun _ mem _ => permission ok mem,?_,?_⟩
  · intro a mem ro o call
    exact Bool.false_ne_true (ro.symm.trans (permission ok mem call).mutable)
  · intro name o
    rw [AssetAccess.origins_iff]
    exact exists_congr fun a => and_congr_right fun mem =>
      and_congr_right fun _ => (checked.exact a mem o).symm

end SoraSwap.CodeTrace
