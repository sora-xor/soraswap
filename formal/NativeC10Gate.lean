/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Requests
import NativeC10Live

/-!
A public projection ties the selected root to the signer and each effect
to the entrypoint of the C10 event at the same journal index.
-/
namespace SoraSwap.NativeC10Gate
open NativeC10Authority (Invocation Authorized path)
open NativeC10Requests (Target target matchesRoot named)
open NativeC10Selection (method endpoint)
open NativeC10Identity (World Snapshot Live)
open NativeC10Live (Admitted Gate)
open NativeOwnerRules (Encoding)
open CodeC10HostQueue (Stamp)
open CodeC10HostFrame (Word)
open CodeC10Exposure (Run)
open CodeC10Events (Event)
open MultiSigner (Row journal)

structure Evidence where
  requests : List (Option Target)
  methods : List String

variable {n : Nat}

def project (enc : Encoding) (chain : UInt16) (r : Run n Word) : Evidence :=
  ⟨(journal r.s r.xs).map (target enc chain r.p.verification),r.calls.map method⟩

def gate (i : Invocation) (data : Evidence) : Gate := fun j w stamp =>
  data.requests[j]?.any (fun req => req.any (matchesRoot i w)) &&
  data.methods[j]?.any fun name =>
    (path i stamp).any fun trail =>
      trail.getLast?.any fun leaf => decide (endpoint w leaf = some name)

variable {i : Invocation} {data : Evidence} {s : Stamp} {w : World}
  {enc : Encoding} {chain : UInt16} {r : Run n Word} {j : Nat}
  {row : Row n} {event : Event Word String}

structure Identified (i : Invocation) (s : Stamp) (w : World) (event : Event Word String) : Prop where
  authorized : Authorized i w s
  final : ∀ pre leaf, path i s = some (pre ++ [leaf]) → endpoint w leaf = some (method event)

theorem atIndex (ok : Admitted i (gate i (project enc chain r)) j w s)
    (request : (journal r.s r.xs)[j]? = some row)
    (host : r.calls[j]? = some event) :
    named i w enc chain r.p.verification row = true ∧ Identified i s w event := by
  obtain ⟨auth,pass⟩ := ok
  simp only [gate,project,List.getElem?_map,request,host,Option.map_some,Option.any_some,
    Bool.and_eq_true] at pass
  refine ⟨pass.1,auth,?_⟩
  intro pre leaf found
  have last := pass.2
  simpa [found] using last

theorem Identified.leaf (h : Identified i s w event) :
    ∃ pre leaf, path i s = some (pre ++ [leaf]) ∧
      Live i.catalog w (!pre.isEmpty) leaf ⟨s.authority⟩ ∧
      endpoint w leaf = some (method event) := by
  obtain ⟨pre,leaf,f,g,active,grant,read,_,_,live⟩ := h.authorized.leaf
  obtain ⟨trail,found,_⟩ := h.authorized
  obtain ⟨_,g',_,grant',read',_⟩ := found.captured
  cases Option.some.inj (grant.symm.trans grant')
  cases Option.some.inj (read.symm.trans read')
  have selected := NativeC10Authority.resolved.mpr found
  exact ⟨pre,leaf,selected,live,h.final _ _ selected⟩

/-- Every actual registration, mint and burn requires a grant issued
to the immediate caller for the leaf's own address. -/
theorem Identified.issuance {files bundle}
    (h : Identified i s w event) (selectors : CodeC10Selectors.Verified files bundle i.catalog)
    (valid : CodeC10Events.Valid files event)
    (issue : event.card.op ≠ .transfer) {pre : List Snapshot} {leaf : Snapshot}
    (found : path i s = some (pre ++ [leaf])) :
    leaf.auth = .permission "AssetOps" ∧
    NativeC10Grants.Granted w.grants leaf.caller (.instanceGrant leaf.address "AssetOps") ∧
    method event ∈ AssetAccess.issuers event.card.op := by
  exact NativeC10Selection.issuance selectors valid (h.authorized.linked found).final
    (h.final pre leaf found) issue

theorem Identified.writer {files bundle}
    (h : Identified i s w event) (selectors : CodeC10Selectors.Verified files bundle i.catalog)
    (valid : CodeC10Events.Valid files event) {pre : List Snapshot} {leaf : Snapshot}
    (found : path i s = some (pre ++ [leaf])) :
    ∃ entry, NativeC10Selection.Selected i.catalog files bundle w leaf entry ∧
      CodeC10Policy.Match event.image.file event.entry entry ∧
      entry.mutable = true ∧ AssetAccess.admit entry event.card.op = true := by
  obtain ⟨entry,sel,checked,mutable,admitted,_⟩ := NativeC10Selection.writer
    selectors valid (h.authorized.linked found).final (h.final pre leaf found)
  exact ⟨entry,sel,checked,mutable,admitted⟩

end SoraSwap.NativeC10Gate
