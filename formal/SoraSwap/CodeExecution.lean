/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeTargets

/-!
At an observed CALL_CONTRACT the entire certified setup occurs in the
execution history. An invocation follows the target decoded from that
setup. Import membership is a conclusion, including at intermediate hops.
-/
namespace SoraSwap.CodeExecution
open AssetAccess (Entry Op)
open CodeImage (text header)
open CodePolicy (Loaded number)
open CodePassage (History Sequential distance)
open CodeTargets (Hash Directory All Located resolve)
open CodeTrace (Fetch Permission)
open CodeFlow (State)

structure Seen (files : List Loaded) (e : Entry) (x : Loaded) (method : String)
    (pc : Nat) (s : State) (prior : List Nat) : Prop where
  loaded : x ∈ files
  entry : (method,pc) ∈ CodeHeader.entries (header x.file)
  source : e.name = x.file.owner ++ "." ++ method
  steps : History (text x.file) (pc / 4) s prior
  word : CodeFlow.decode s.pc (CodeHeader.part x.file.raw (x.file.offset + s.pc * 4) 4) = .host 0xa9

def Setup (files : List Loaded) (bundle : List Entry) (hash : Hash) (dir : Directory)
    (e : Entry) (x : Loaded) (method : String) (pc : Nat) (s : State) (prior : List Nat) :=
  ∃ r ∈ x.directory, r.method = method ∧ r.address = pc ∧
    ∃ y c, Located files bundle hash dir x r e s.pc y c ∧
      Sequential (text x.file) (pc / 4) s.pc (distance y.group.marks s.pc) prior

inductive Invocation (files : List Loaded) (bundle : List Entry) (hash : Hash)
    (dir : Directory) (id : Nat) : Entry → Prop
  | localCall {e} : Fetch files e.name id → Invocation files bundle hash dir id e
  | nested {e b x method pc s prior} :
      Seen files e x method pc s prior → b ∈ bundle → resolve hash dir x.file s.pc = some b.name →
      Invocation files bundle hash dir id b → Invocation files bundle hash dir id e

variable {files : List Loaded} {bundle : List Entry} {hash : Hash} {dir : Directory}
  {x : Loaded} {e : Entry} {method : String} {pc id : Nat} {s : State} {prior : List Nat}

theorem setup (checked : CodeTrace.Result files bundle) (all : All files bundle hash dir files)
    (mem : e ∈ bundle) (seen : Seen files e x method pc s prior) :
    Setup files bundle hash dir e x method pc s prior := by
  have listed := (CodeHeader.checked (h := header x.file) (by
    have good := x.proof.valid
    simp only [CodeImage.layout,Bool.and_eq_true] at good
    exact good.2)).1
  have entry := seen.entry
  rw [Option.some.inj (listed.symm.trans x.proof.directory)] at entry
  obtain ⟨r,inside,h⟩ := List.mem_map.mp entry
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  have word := seen.word
  rw [← CodeImage.fetch_eq] at word
  obtain ⟨y,c,found⟩ := CodeTargets.locate (CodeTargets.review all seen.loaded)
    checked.reviewed.names inside mem seen.source (CodeFlow.stack (CodePassage.run seen.steps)).1 word
  have safe := CodePassage.bounded found.link.control (x.proof.all r inside).2.2.1
  exact ⟨r,inside,rfl,rfl,y,c,found,
    (CodePassage.straight found.link.control safe found.origin.start seen.steps).1⟩

theorem invoked (checked : CodeTrace.Result files bundle) (all : All files bundle hash dir files)
    (mem : e ∈ bundle) (steps : Invocation files bundle hash dir id e) :
    CodeTrace.Invoked files bundle id e := by
  induction steps with
  | localCall h => exact .localCall h
  | @nested a b z m i state xs seen member hit _ ih =>
    obtain ⟨_,_,_,_,_,_,found,_⟩ := setup checked all mem seen
    have target := Option.some.inj (found.target.symm.trans hit)
    exact .nested ⟨z,seen.loaded,m,i,seen.entry,seen.source,state,
      CodePassage.run seen.steps,seen.word⟩ member (target ▸ found.direct) (ih member)

structure Result (files : List Loaded) (bundle : List Entry) (hash : Hash) (dir : Directory) : Prop where
  reviewed : CodeTrace.Result files bundle
  covered : All files bundle hash dir files
  exact : ∀ x ∈ files, ∀ r ∈ x.directory, ∃ e ∈ bundle,
    CodePolicy.Match x.file r e ∧ ∀ name,
      CodeTargets.Possible hash dir x.file r name ↔ name ∈ CodeRows.names e
  prepared : ∀ e ∈ bundle, ∀ x m pc s xs, Seen files e x m pc s xs →
    Setup files bundle hash dir e x m pc s xs
  restricted : ∀ e ∈ bundle, ∀ id, Invocation files bundle hash dir id e →
    id ∈ CodeFlow.services ∧ id ∉ CodeDispatch.excluded
  permitted : ∀ e ∈ bundle, ∀ op, Invocation files bundle hash dir (number op) e →
    Permission bundle e op
  readOnly : ∀ e ∈ bundle, e.mutable = false → ∀ op,
    ¬ Invocation files bundle hash dir (number op) e

theorem verified (checked : CodeTrace.Result files bundle) (all : All files bundle hash dir files) :
    Result files bundle hash dir := by
  refine ⟨checked,all,?_,fun _ mem _ _ _ _ _ => setup checked all mem,
    fun _ mem _ hit => checked.restricted _ mem _ (invoked checked all mem hit),
    fun _ mem _ hit => checked.permitted _ mem _ (invoked checked all mem hit),
    fun _ mem ro _ hit => checked.readOnly _ mem ro _ (invoked checked all mem hit)⟩
  intro z loaded r root
  obtain ⟨a,mem,pair⟩ := checked.reviewed.coverage.direct.methods z.file r
    (List.mem_flatMap.mpr ⟨z,loaded,List.mem_map.mpr ⟨r,root,rfl⟩⟩)
  exact ⟨a,mem,pair,CodeTargets.exact pair (CodeTargets.review all loaded)
    checked.reviewed.names root mem pair.named⟩

end SoraSwap.CodeExecution
