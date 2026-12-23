/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Chain
import NativeC10Routing

/-!
Resolve both immutable references from the retained stamp. Only the
deployed, framed path is accepted by this verifier. Raw instructions
with no entrypoint context are outside this path.
-/
namespace SoraSwap.NativeC10Authority
open Iroha (AccountId)
open CodeC10HostQueue (Frame Stamp)
open NativeC10Identity (Catalog Snapshot World inspect Live)
open NativeC10Chain (Linked walk)

structure Context where
  address : String
  name : Option String
  entry : String
  subject : AccountId
  deriving DecidableEq

def context (leaf : Snapshot) (actor : AccountId) : Context :=
  ⟨leaf.address,leaf.name,leaf.entry,actor⟩

structure Directory where
  frame : Nat → Option Context
  grant : Nat → Option (List Snapshot)

structure Invocation where
  catalog : Catalog
  caller : AccountId
  root : Snapshot
  directory : Directory

def rootValid (i : Invocation) (w : World) :=
  decide (i.root.caller = i.caller) && (inspect i.catalog w false i.root).isSome

def path (i : Invocation) (s : Stamp) : Option (List Snapshot) := do
  let frame ← s.active
  let grant ← s.grant
  let trail ← i.directory.grant grant
  let leaf ← trail.getLast?
  guard (trail.head? = some i.root ∧ s.authority = frame.subject ∧
    i.directory.frame frame.context = some (context leaf ⟨s.authority⟩))
  return trail

def valid (i : Invocation) (w : World) (s : Stamp) :=
  (path i s).any fun trail =>
    decide (walk i.catalog w false i.caller trail = some ⟨s.authority⟩)

structure Resolved (i : Invocation) (s : Stamp) (trail : List Snapshot) : Prop where
  captured : ∃ f g, s.active = some f ∧ s.grant = some g ∧
    i.directory.grant g = some trail ∧ s.authority = f.subject ∧
    ∃ leaf, trail.getLast? = some leaf ∧
      i.directory.frame f.context = some (context leaf ⟨s.authority⟩)
  root : trail.head? = some i.root

def Authorized (i : Invocation) (w : World) (s : Stamp) :=
  ∃ trail, Resolved i s trail ∧ Linked i.catalog w false i.caller trail ⟨s.authority⟩

variable {i : Invocation} {w v : World} {s : Stamp} {trail : List Snapshot}

theorem root_iff :
    rootValid i w = true ↔
      i.root.caller = i.caller ∧ ∃ subject, Live i.catalog w false i.root subject := by
  simp only [rootValid,Bool.and_eq_true,decide_eq_true_eq,Option.isSome_iff_exists,
    NativeC10Identity.accepted]

theorem resolved : path i s = some trail ↔ Resolved i s trail := by
  simp only [path,Option.bind_eq_bind,Option.bind_eq_some_iff,guard,Option.pure_def]
  constructor
  · rintro ⟨f,active,g,grant,rows,read,leaf,last,other⟩
    split at other
    case isFalse => simp at other
    rename_i ok
    simp at other
    subst rows
    exact ⟨⟨f,g,active,grant,read,ok.2.1,leaf,last,ok.2.2⟩,ok.1⟩
  · rintro ⟨⟨f,g,active,grant,read,who,leaf,last,bound⟩,root⟩
    simp [active,grant,read,who,last,bound,root]

theorem authorized : valid i w s = true ↔ Authorized i w s := by
  simp only [valid,Option.any_eq_true,decide_eq_true_eq,resolved,
    NativeC10Chain.checked,Authorized]

theorem Authorized.root (ok : Authorized i w s) : rootValid i w = true := by
  obtain ⟨trail,found,chain⟩ := ok
  have head := found.root
  obtain ⟨rest,rfl⟩ := List.head?_eq_some_iff.mp head
  obtain ⟨caller,subject,live,_⟩ := chain.root
  exact root_iff.mpr ⟨caller,subject,live⟩

theorem Authorized.leaf (ok : Authorized i w s) :
    ∃ pre leaf f g, s.active = some f ∧ s.grant = some g ∧
      i.directory.grant g = some (pre ++ [leaf]) ∧
      i.directory.frame f.context = some (context leaf ⟨s.authority⟩) ∧
      s.authority = f.subject ∧
      Live i.catalog w (!pre.isEmpty) leaf ⟨s.authority⟩ := by
  obtain ⟨trail,found,chain⟩ := ok
  obtain ⟨f,g,active,grant,read,who,leaf,last,bound⟩ := found.captured
  obtain ⟨pre,rfl⟩ := List.getLast?_eq_some_iff.mp last
  exact ⟨pre,leaf,f,g,active,grant,read,bound,who,by simpa using chain.final⟩

theorem Authorized.linked (ok : Authorized i w s) (h : path i s = some trail) :
    Linked i.catalog w false i.caller trail ⟨s.authority⟩ := by
  obtain ⟨_,found,chain⟩ := ok
  cases Option.some.inj ((resolved.mpr found).symm.trans h)
  exact chain

theorem Authorized.rechecked (before : Authorized i w s) (after : Authorized i v s)
    {pre post : List Snapshot} {x : Snapshot}
    (h : path i s = some (pre ++ x :: post)) :
    ∃ subject, Live i.catalog w (!pre.isEmpty) x subject ∧
      Live i.catalog v (!pre.isEmpty) x subject ∧
      w.binding x.address = v.binding x.address ∧
      w.current x.address = v.current x.address ∧ w.reverse x.address = v.reverse x.address := by
  simpa using (before.linked h).rechecked (after.linked h)

end SoraSwap.NativeC10Authority
