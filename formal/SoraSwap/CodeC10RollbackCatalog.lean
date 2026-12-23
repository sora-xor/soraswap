/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DeliveryTree

/-! Read the dispatch class and the OUTER return node from the public
descriptor. Only a Result at the root can cause a returned error. This
is separate from the schema and value validation required by the host. -/
namespace SoraSwap.CodeC10RollbackCatalog
open CodeC10Header (Header part next entry)
open CodeC10ArgumentCatalog (field directoryRows)
open CodeC10ChildSchema (publicPC)
open CodeC10Image (Root)
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open CodeC10Chain (qualified Location)
open CodeC10TargetRows (names)
open AssetAccess (Entry)

inductive Mode where
  | contract | view | initializer
  deriving DecidableEq, Repr

def Mode.code : Mode → Nat
  | .contract => 0
  | .view => 1
  | .initializer => 2

def mode (e : Entry) :=
  if e.mutable then Mode.contract else if e.role = .initializer then .initializer else .view

-- Some(schema), the sole vector field, then the first compact node.
def outer (s : Header) : Option Nat := do
  guard (1 ≤ s.size ∧ part s.raw 0 1 = 1)
  let (ty,endTy) ← next (CodeC10Schema.drop s 1)
  guard (endTy.size = 0)
  let (nodes,endNodes) ← next ty
  guard (endNodes.size = 0 ∧ 8 ≤ nodes.size ∧ 0 < part nodes.raw 0 8)
  let (first,_) ← next (CodeC10Schema.drop nodes 8)
  guard (4 ≤ first.size)
  return part first.raw 0 4

def agrees (e : Entry) (r : Root) (v : Header) :=
  entry v == some (r.method,r.address) &&
  ((field v 1).any fun a => a.size == 4 && a.raw == (mode e).code) &&
  ((field v 5).bind outer).any fun tag => tag != 3

def inFile (bundle : List Entry) (x : Loaded) :=
  (directoryRows x.file 8).any fun vs =>
    x.directory.all fun r =>
      (bundle.find? fun e => e.name == qualified (x,r)).any fun e =>
        (vs.find? (publicPC r)).any (agrees e r)

def interval (files : List Loaded) (bundle : List Entry) (first count : Nat) :=
  ((files.drop first).take count).all (inFile bundle)

def permit (parent child : Mode) :=
  child ≠ .initializer ∧ (parent = .view → child = .view)

instance (a b : Mode) : Decidable (permit a b) := by unfold permit; infer_instance

def permitted (bundle : List Entry) :=
  bundle.all fun e => (names e).all fun name =>
    (bundle.find? fun a => a.name == name).any fun a => decide (permit (mode e) (mode a))

structure Matches (x : Loaded) (r : Root) (e : Entry) : Prop where
  row : ∃ vs v a b tag, directoryRows x.file 8 = some vs ∧ vs.find? (publicPC r) = some v ∧
    entry v = some (r.method,r.address) ∧ field v 1 = some a ∧ a.size = 4 ∧
    a.raw = (mode e).code ∧ field v 5 = some b ∧ outer b = some tag ∧ tag ≠ 3

def From (files : List Loaded) (bundle : List Entry) (first : Nat) :=
  ∀ x ∈ files.drop first, inFile bundle x

def Verified (files : List Loaded) (bundle : List Entry) :=
  From files bundle 0 ∧ permitted bundle

variable {files : List Loaded} {bundle : List Entry} {table : Table} {x : Loaded}
  {r : Root} {e a : Entry} {first count : Nat}

theorem nextInterval (ok : interval files bundle first count)
    (later : From files bundle (first+count)) : From files bundle first := by
  intro y m
  rw [← List.take_append_drop count (files.drop first),List.mem_append,List.drop_drop] at m
  exact m.elim (List.all_eq_true.mp ok y) (later y)

theorem done (endOfList : files.drop first = []) : From files bundle first := by
  simp [From,endOfList]

theorem matched (verified : Verified files bundle)
    (chain : CodeC10Chain.Verified files bundle table)
    (member : e ∈ bundle) (loc : Location files e x r) : Matches x r e := by
  have ok := verified.1 x (by simpa using loc.loaded)
  simp only [inFile,Option.any_eq_true,List.all_eq_true] at ok
  obtain ⟨vs,get,rows⟩ := ok
  obtain ⟨y,hit,v,pos,good⟩ := rows r loc.root
  have name : y.name = qualified (x,r) := by simpa using List.find?_some hit
  have eq := ImageCatalog.unique chain.dispatch.policy.reviewed.names
    (List.mem_of_find?_eq_some hit) member (name.trans loc.name.symm)
  subst y
  simp only [agrees,Bool.and_eq_true,beq_iff_eq,Option.any_eq_true,Option.bind_eq_some_iff,bne_iff_ne] at good
  obtain ⟨⟨pair,a,h,n,k⟩,tag,⟨b,found,code⟩,no⟩ := good
  exact ⟨vs,v,a,b,tag,get,pos,pair,h,n,k,found,code,no⟩

theorem allowed (verified : Verified files bundle)
    (chain : CodeC10Chain.Verified files bundle table)
    (caller : e ∈ bundle) (child : a ∈ bundle) (declared : a.name ∈ names e) :
    permit (mode e) (mode a) := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp verified.2 e caller) a.name declared
  simp only [Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨y,hit,good⟩ := ok
  have eq := ImageCatalog.unique chain.dispatch.policy.reviewed.names
    (List.mem_of_find?_eq_some hit) child (by simpa using List.find?_some hit)
  rwa [eq] at good

end SoraSwap.CodeC10RollbackCatalog
