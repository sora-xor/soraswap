/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Policy
import SoraSwap.CodeTrace

/-! Relate an instruction in the original C10 bytes to the operation policy
of its calling entry, including applications through declared imports.
A nested trace requires the host to dispatch to the indicated child. -/
namespace SoraSwap.CodeC10Trace
open AssetAccess (Entry Op Plan Reach Imported)
open CodeC10Policy (Loaded Match Verified inventory)
open CodePolicy (number localWrite)
open CodeC10Image (header text raw)
open CodeC10Flow (Run Possible)
open CodeDispatch (children links child)
open CodeTrace (Permission)
open CodeFlow (State)

variable {bundle : List Entry} {files : List Loaded} {p sub : Plan} {op : Op}
  {e : Entry} {k : String} {id : Nat}

def Site (files : List Loaded) (e : Entry) (id : Nat) :=
  ∃ f r, (f,r) ∈ inventory files ∧ Match f r e ∧ Possible (text f) (r.address / 4) id

inductive Chain (files : List Loaded) (bundle : List Entry) (op : Op) : Entry → Prop
  | localSite {a} : Site files a (number op) → Chain files bundle op a
  | remote {a b} : b ∈ bundle → (b.name,b.plan) ∈ children a.plan →
      Site files a 0xa9 → Chain files bundle op b → Chain files bundle op a

theorem sound (path : Chain files bundle op e) : Reach e.plan op := by
  induction path with
  | localSite site =>
    obtain ⟨_,_,_,ok,call⟩ := site
    exact CodePolicy.reaches ((ok.writes op).mp call)
  | remote _ hop _ _ ih => exact (child hop).2 ih

theorem route (checked : Verified files bundle) (bound : links bundle = true)
    (path : Reach p op) (mem : e ∈ bundle)
    (localOk : localWrite op p = true → localWrite op e.plan = true)
    (edges : children p ⊆ children e.plan) : Chain files bundle op e := by
  induction path generalizing e with
  | here o =>
    obtain ⟨f,r,hit,ok⟩ := checked.entries e mem
    exact .localSite ⟨f,r,hit,ok,(ok.writes o).mpr (localOk (by simp [localWrite]))⟩
  | left _ ih =>
    exact ih mem (fun h => localOk (by simp [localWrite,h]))
      (fun _ hit => edges (List.mem_append_left _ hit))
  | right _ ih =>
    exact ih mem (fun h => localOk (by simp [localWrite,h]))
      (fun _ hit => edges (List.mem_append_right _ hit))
  | @via name q o _ ih =>
    have edge : (name,q) ∈ children e.plan := edges List.mem_cons_self
    have target := List.all_eq_true.mp (List.all_eq_true.mp bound e mem) _ edge
    simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at target
    obtain ⟨b,inb,rfl,rfl⟩ := target
    obtain ⟨f,r,hit,ok⟩ := checked.entries e mem
    exact .remote inb edge ⟨f,r,hit,ok,ok.imports.mpr ⟨_,(child (op := o) edge).1⟩⟩
      (ih inb id (fun _ h => h))

structure Coverage (files : List Loaded) (bundle : List Entry) : Prop where
  direct : Verified files bundle
  exact : ∀ e ∈ bundle, ∀ op, Chain files bundle op e ↔ Reach e.plan op
  restricted : ∀ x ∈ files, ∀ i, i < (text x.file).size → ∀ id,
    CodeC10Word.decode (raw x.file i) = some (.syscall id) → id ∉ CodeDispatch.excluded

theorem coverage (checked : Verified files bundle) (bound : links bundle = true) :
    Coverage files bundle := by
  refine ⟨checked,?_,fun x _ _ live _ got =>
    (CodeC10Image.restricted x.proof live got).2.1⟩
  intro a mem o
  exact ⟨sound,fun path => route checked bound path mem (fun h => h) (fun _ h => h)⟩

structure Fetch (files : List Loaded) (name : String) (id : Nat) : Prop where
  seen : ∃ x ∈ files, ∃ method pc,
    (method,pc) ∈ CodeC10Header.entries (header x.file) ∧
    name = x.file.owner ++ "." ++ method ∧
    ∃ s : State, Run (text x.file) (pc / 4) s ∧
      CodeC10Word.decode (raw x.file s.pc) = some (.syscall id)

inductive Invoked (files : List Loaded) (bundle : List Entry) (id : Nat) : Entry → Prop
  | localCall {source} : Fetch files source.name id → Invoked files bundle id source
  | nested {source b} : Fetch files source.name 0xa9 → b ∈ bundle →
      b.name ∈ (children source.plan).map Prod.fst →
      Invoked files bundle id b → Invoked files bundle id source

structure Review (files : List Loaded) (bundle : List Entry) : Prop where
  coverage : Coverage files bundle
  names : (bundle.map Entry.name).Nodup
  links : CodeDispatch.links bundle = true
  policy : AssetAccess.approved bundle = true

theorem fetch (ok : Review files bundle) (member : e ∈ bundle) (call : Fetch files e.name id) :
    Site files e id ∧ id ∈ CodeFlow.services ∧ id ∉ CodeDispatch.excluded := by
  obtain ⟨x,loaded,method,pc,entry,who,s,run,word⟩ := call.seen
  have listed := (CodeC10Header.checked (h := header x.file) (by
    have good := x.proof.valid
    simp only [CodeC10Image.layout,Bool.and_eq_true] at good
    exact (CodeC10Header.extent good.1.2).1)).1
  rw [Option.some.inj (listed.symm.trans x.proof.directory)] at entry
  obtain ⟨r,inside,h⟩ := List.mem_map.mp entry
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  have atFile : (x.file,r) ∈ CodeC10Policy.inventory files :=
    List.mem_flatMap.mpr ⟨x,loaded,List.mem_map.mpr ⟨r,inside,rfl⟩⟩
  obtain ⟨b,inBundle,matchB⟩ := ok.coverage.direct.methods _ _ atFile
  have equal := ImageCatalog.unique ok.names inBundle member (matchB.named.trans who.symm)
  subst b
  have proof := matchB.execution s run id word
  rw [raw,← CodeImage.fetch_eq] at word
  exact ⟨⟨_,_,atFile,matchB,CodeC10Flow.reachable run (CodeC10Control.syscalls.mpr word)⟩,
    proof.1,proof.2.1⟩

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

end SoraSwap.CodeC10Trace
