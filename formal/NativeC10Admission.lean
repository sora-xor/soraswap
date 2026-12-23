/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Registry
import NativeC10Live

/-!
Validate the pending marker against the selected entrypoint at dispatch.
Hold and binding checks also apply around every subsequent effect.
Lifecycle completion writes remain a separate obligation.
-/
namespace SoraSwap.NativeC10Admission
open NativeC10Registry (Context State world Attested attested)
open NativeC10Lifecycle (permits)
open NativeC10Identity (Snapshot Live)
open NativeC10Authority (Invocation Authorized path)
open NativeOwnerRules (Encoding)
open CodeC10Policy (Loaded)
open CodeC10HostQueue (Stamp)
open Iroha (AccountId)

def pending (files : List Loaded) (codes : List Nat) (ctx : Context) (enc : Encoding)
    (i : Invocation) (s : State) (x : Snapshot) :=
  let w := world files codes ctx enc s
  (w.manifest x.address x.code).any fun owner =>
    (CodeC10Selectors.lookup i.catalog owner x.entry).any fun row =>
      permits (s.markers x.address) x.code row.kind

def launch (files : List Loaded) (codes : List Nat) (ctx : Context) (enc : Encoding)
    (i : Invocation) (s : State) (stamp : Stamp) :=
  (path i stamp).any fun trail => trail.all (pending files codes ctx enc i s)

variable {files : List Loaded} {codes : List Nat} {ctx : Context} {enc : Encoding}
  {i : Invocation} {s : State} {x : Snapshot} {stamp : Stamp}
  {bundle : List AssetAccess.Entry} {table : CodeC10Dispatch.Table}
  {nested : Bool} {id : AccountId} {pre post : List Snapshot}

structure Eligible (i : Invocation) (s : State) (x : Snapshot) (nested : Bool) : Prop where
  selection : ∃ row ∈ i.catalog, row.selector = x.entry ∧ row.authorization = x.auth ∧
    NativeC10Identity.callable nested row = true ∧
    ((s.markers x.address = .absent ∧ (row.kind = .kotoage ∨ row.kind = .view)) ∨
      (row.kind = .hajimari ∧ ∃ t, s.markers x.address = .hajimari t x.code) ∨
      (row.kind = .kaizen ∧ ∃ t prev, s.markers x.address = .kaizen t prev x.code))
  child : nested = true → s.markers x.address = .absent

theorem eligible (live : Live i.catalog (world files codes ctx enc s) nested x id)
    (allowed : pending files codes ctx enc i s x = true) : Eligible i s x nested := by
  obtain ⟨owner,row,manifest,lookup,auth,callable⟩ := live.selector
  simp only [pending,manifest,lookup,Option.any_some] at allowed
  have hit := List.find?_some lookup
  simp only [Bool.and_eq_true,beq_iff_eq] at hit
  refine ⟨⟨row,List.mem_of_find?_eq_some lookup,hit.2,auth,callable,
    NativeC10Lifecycle.dispatch.mp allowed⟩,?_⟩
  rintro rfl
  apply NativeC10Lifecycle.nested allowed
  cases kind : row.kind <;> simp [NativeC10Identity.callable,kind] at callable ⊢

theorem opened (allowed : launch files codes ctx enc i s stamp = true)
    (found : path i stamp = some (pre ++ x :: post)) :
    pending files codes ctx enc i s x = true := by
  simp only [launch,found,Option.any_some,List.all_eq_true] at allowed
  exact allowed x (by simp)

structure Frame (files : List Loaded) (ctx : Context) (enc : Encoding) (i : Invocation)
    (start prior next : State) (x : Snapshot) (nested : Bool) (id : AccountId) : Prop where
  dispatch : Eligible i start x nested
  queued : Attested files ctx enc start x nested id
  before : Attested files ctx enc prior x nested id
  after : Attested files ctx enc next x nested id

variable {prior next : State}

theorem frame (coverage : CodeC10Coverage.Verified files bundle table)
    (ok : CodeC10Registry.Verified files codes)
    (selectors : CodeC10Selectors.Verified files bundle i.catalog)
    (first : Authorized i (world files codes ctx enc s) stamp)
    (allowed : launch files codes ctx enc i s stamp = true)
    (before : Authorized i (world files codes ctx enc prior) stamp)
    (after : Authorized i (world files codes ctx enc next) stamp)
    (found : path i stamp = some (pre ++ x :: post)) :
    Frame files ctx enc i s prior next x (!pre.isEmpty) (NativeC10Address.subject enc x.address) := by
  obtain ⟨_,initial,_,_⟩ := first.rechecked before found
  obtain ⟨_,earlier,later,_⟩ := before.rechecked after found
  have queued := attested coverage ok selectors initial
  have a := attested coverage ok selectors earlier
  have b := attested coverage ok selectors later
  refine ⟨eligible initial (opened allowed found),?_,?_,?_⟩
  · rw [← queued.authority]; exact queued
  · rw [← a.authority]; exact a
  · rw [← b.authority]; exact b

/-- Each next caller is the derived parent subject. The terminal subject
is the queued instruction authority. -/
theorem chain (coverage : CodeC10Coverage.Verified files bundle table)
    (ok : CodeC10Registry.Verified files codes)
    (selectors : CodeC10Selectors.Verified files bundle i.catalog)
    (auth : Authorized i (world files codes ctx enc s) stamp)
    (found : path i stamp = some (pre ++ x :: post)) :
    (post.head?.map Snapshot.caller).getD ⟨stamp.authority⟩ =
      NativeC10Address.subject enc x.address := by
  have linked := auth.linked found
  cases post with
  | nil => exact (attested coverage ok selectors linked.final).authority
  | cons y ys => exact (attested coverage ok selectors linked.adjacent.1).authority

end SoraSwap.NativeC10Admission
