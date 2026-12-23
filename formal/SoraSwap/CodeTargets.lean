/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRows

/-!
Resolution uses the symbolic value actually in r11, the decoded binding
and the requested ordinal in the child's embedded interface. It never
reads the source call graph. The directory chooses a proposed child and
setup lengths. The coverage proof checks these choices for every root.
-/
namespace SoraSwap.CodeTargets
open CodePolicy (Loaded)
open CodeImage (File Root text)
open CodeFlow (Reach instruction State)
open CodePassage (distance History Sequential)
open CodeLink (Group Call Bound)
open CodeRows (Compared names)
open AssetAccess (Entry)

structure Receiver where
  group : Group
  child : Loaded

abbrev Directory := File → Option Receiver
abbrev Hash := File → Nat

def resolve (hash : Hash) (dir : Directory) (f : File) (pc : Nat) : Option String := do
  let receiver ← dir f
  let child := receiver.child.file
  let count := distance receiver.group.marks pc
  let bank ← CodeRegisters.prepare f CodeRegisters.symbolic pc count
  let .literal i := bank.reg 11 | none
  let binding ← CodeBinding.decode f i
  guard (binding.hash = hash child)
  let sig ← CodeSignature.inspect child binding.index
  return child.owner ++ "." ++ sig.method

variable {files : List Loaded} {bundle : List Entry} {hash : Hash} {dir : Directory}
  {x : Loaded} {y : Receiver} {c : Call} {r : Root} {e : Entry} {pc : Nat}

structure Linked (files : List Loaded) (bundle : List Entry) (hash : Hash) (dir : Directory)
    (x : Loaded) (y : Receiver) : Prop where
  selected : dir x.file = some y
  included : files[y.group.child]? = some y.child
  control : CodePassage.Checked (text x.file) y.group.marks
  calls : ∀ c ∈ y.group.calls, Bound x.file y.child.file bundle (hash y.child.file) y.group c
  methods : ∀ r ∈ x.directory, ∃ e ∈ bundle, Compared x.file y.group r e

inductive Review (files : List Loaded) (bundle : List Entry) (hash : Hash) (dir : Directory)
    (x : Loaded) : Prop
  | leaf : (x.directory.all fun r => !CodeFlow.within (CodeFlow.need 0xa9) r.mask) = true →
      Review files bundle hash dir x
  | parent {y : Receiver} : Linked files bundle hash dir x y → Review files bundle hash dir x

def All (files : List Loaded) (bundle : List Entry) (hash : Hash) (dir : Directory) :
    List Loaded → Prop
  | [] => True
  | a :: xs => Review files bundle hash dir a ∧ All files bundle hash dir xs

theorem review {xs : List Loaded} (ok : All files bundle hash dir xs) (mem : x ∈ xs) :
    Review files bundle hash dir x := by
  induction xs with
  | nil => contradiction
  | cons a rest ih =>
    rw [All] at ok
    rcases List.mem_cons.mp mem with rfl | later
    · exact ok.1
    · exact ih ok.2 later

theorem parent (y : Receiver) (digest depth : Nat) (rows : List CodeRows.Row)
    (selected : dir x.file = some y) (included : files[y.group.child]? = some y.child)
    (computed : hash y.child.file = digest)
    (control : CodePassage.check (text x.file) y.group.marks depth = true)
    (calls : y.group.calls.all (CodeLink.accept x.file y.child.file bundle digest y.group) = true)
    (methods : CodeRows.check x.file y.group bundle x.directory rows = true) :
    Review files bundle hash dir x := by
  subst digest
  exact .parent ⟨selected,included,CodePassage.checked control,
    fun _ mem => CodeLink.bound (List.all_eq_true.mp calls _ mem),
    fun _ mem => CodeRows.checked methods mem⟩

theorem resolved (ok : Linked files bundle hash dir x y) (mem : c ∈ y.group.calls) :
    resolve hash dir x.file c.site.pc = some c.site.name := by
  have call := ok.calls c mem
  obtain ⟨bank,ready,values⟩ := call.ready.2.2 _ CodeRegisters.symbolic
  have literal : bank.reg 11 = .literal c.shape.binding := values.2.1
  unfold resolve
  simp only [ok.selected,Option.bind_eq_bind,Option.bind_some]
  unfold CodeRegisters.prepare
  rw [ready]
  simp [guard,literal,call.binding,call.signature,call.named]

def Possible (hash : Hash) (dir : Directory) (f : File) (r : Root) (name : String) :=
  ∃ pc, Reach (text f) (r.address / 4) pc ∧ instruction (text f) pc = .host 0xa9 ∧
    resolve hash dir f pc = some name

structure Located (files : List Loaded) (bundle : List Entry) (hash : Hash) (dir : Directory)
    (x : Loaded) (r : Root) (e : Entry) (pc : Nat) (y : Receiver) (c : Call) : Prop where
  link : Linked files bundle hash dir x y
  origin : Compared x.file y.group r e
  site : c ∈ y.group.calls
  position : c.site.pc = pc
  target : resolve hash dir x.file pc = some c.site.name
  direct : c.site.name ∈ names e
  child : y.child ∈ files
  call : Bound x.file y.child.file bundle (hash y.child.file) y.group c

theorem locate (ok : Review files bundle hash dir x) (nd : (bundle.map Entry.name).Nodup)
    (root : r ∈ x.directory) (member : e ∈ bundle)
    (same : e.name = x.file.owner ++ "." ++ r.method)
    (reach : Reach (text x.file) (r.address / 4) pc) (word : instruction (text x.file) pc = .host 0xa9) :
    ∃ y c, Located files bundle hash dir x r e pc y c := by
  have embedded := x.proof.all r root
  cases ok with
  | leaf none =>
    have hit := (embedded.2.2.2.1 0xa9 (by decide)).mp ⟨pc,reach,word⟩
    simpa [hit] using List.all_eq_true.mp none r root
  | @parent y link =>
    obtain ⟨b,inside,matched⟩ := link.methods r root
    have equal := ImageCatalog.unique nd inside member (matched.named.trans same.symm)
    subst b
    have safe := CodePassage.bounded link.control embedded.2.2.1
    obtain ⟨s,mem,pos,flag⟩ := CodePassage.located link.control safe reach word
    obtain ⟨d,here,rfl⟩ := List.mem_map.mp mem
    subst pc
    exact ⟨y,d,link,matched,here,rfl,resolved link here,(matched.agrees d here flag).1,
      List.mem_of_getElem? link.included,link.calls d here⟩

theorem exact (matchE : CodePolicy.Match x.file r e) (ok : Review files bundle hash dir x) (nd : (bundle.map Entry.name).Nodup)
    (root : r ∈ x.directory) (member : e ∈ bundle)
    (same : e.name = x.file.owner ++ "." ++ r.method) (name : String) :
    Possible hash dir x.file r name ↔ name ∈ names e := by
  constructor
  · rintro ⟨i,reach,word,target⟩
    obtain ⟨_,d,found⟩ := locate ok nd root member same reach word
    exact Option.some.inj (found.target.symm.trans target) ▸ found.direct
  · intro wanted
    cases ok with
    | leaf none =>
      obtain ⟨⟨key,sub⟩,edge,rfl⟩ := List.mem_map.mp wanted
      have existsCall := matchE.imports.mpr ⟨key,(CodeDispatch.child (op := .transfer) edge).1⟩
      have hit := (matchE.embedded.2.2.2.1 0xa9 (by decide)).mp existsCall
      simpa [hit] using List.all_eq_true.mp none r root
    | @parent y link =>
      obtain ⟨b,inside,matched⟩ := link.methods r root
      have equal := ImageCatalog.unique nd inside member (matched.named.trans same.symm)
      subst b
      obtain ⟨d,here,flag,rfl⟩ := matched.total name wanted
      exact ⟨_,(matched.agrees d here flag).2,(link.calls d here).word,resolved link here⟩

end SoraSwap.CodeTargets
