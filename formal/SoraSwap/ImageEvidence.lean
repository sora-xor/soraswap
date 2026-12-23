/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ImageCatalog
import SoraSwap.CallBudget

/-!
A trusted observation supplies the address bindings and import slots at
one state. The response to an artifact lookup must carry the same network,
dataspace and code hash. Check the entire decoded image against the file
itself, even when two inputs advertise the same hash.
-/
namespace SoraSwap.ImageEvidence
open ComparedImages (Image Report Reach)
open ImageCatalog (Spec Plan Catalog)
open CallBudget (Code)

structure Instance where
  address : String
  contract : String
  space : Nat
  code : Code
  deriving DecidableEq

structure Reply where
  network : List UInt8
  space : Nat
  hash : String
  hex : String
  deriving DecidableEq

abbrev Imports := String → String → Option String

structure Snapshot where
  network : List UInt8
  rows : List Instance
  bytes : Nat → String → Option Reply
  imported : Imports

def recorded (x : Snapshot) (a : Instance) (file : Image) :=
  x.bytes a.space a.code.codeHash =
    some ⟨x.network,a.space,a.code.codeHash,file.hex⟩

instance (x : Snapshot) (a : Instance) (file : Image) : Decidable (recorded x a file) := by
  unfold recorded; infer_instance

def linked (x : Snapshot) (a : Instance) (callee : String) :=
  x.rows.any fun b => decide (b.contract = callee ∧ x.imported a.address callee = some b.address)

def matchesFile (files : List Image) (x : Snapshot) (a : Instance) (s : Spec) :=
  decide (s.name = a.contract) &&
    files.any (fun file => decide (file.path = s.path ∧ recorded x a file)) &&
    s.targets.all (linked x a)

def check (plan : Plan) (files : List Image) (x : Snapshot) :=
  decide (x.rows.map Instance.address).Nodup &&
    x.rows.all (fun a => plan.any (matchesFile files x a)) &&
    plan.all (fun s => x.rows.any fun a => decide (a.contract = s.name))

variable {plan : Plan} {files : List Image} {reports : List Report} {x : Snapshot}
  {a b : Instance} {s t : Spec} {image other : Image}

structure Bound (plan : Plan) (files : List Image) (x : Snapshot)
    (a : Instance) (s : Spec) (image : Image) : Prop where
  row : a ∈ x.rows
  spec : s ∈ plan
  key : s.name = a.contract
  file : image ∈ files
  path : image.path = s.path
  bytes : recorded x a image

structure Accepted (plan : Plan) (files : List Image) (x : Snapshot) : Prop where
  unique : (x.rows.map Instance.address).Nodup
  each : ∀ a ∈ x.rows, ∃ s image, Bound plan files x a s image ∧
    ∀ key ∈ s.targets, ∃ b ∈ x.rows, b.contract = key ∧ x.imported a.address key = some b.address
  complete : ∀ s ∈ plan, ∃ a ∈ x.rows, a.contract = s.name

theorem check_iff : check plan files x = true ↔ Accepted plan files x := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true,
    matchesFile,linked]
  constructor
  · rintro ⟨⟨nd,checked⟩,covered⟩
    refine ⟨nd,?_,covered⟩
    intro a row
    obtain ⟨s,mem,⟨eq,file,loaded,path,bytes⟩,deps⟩ := checked _ row
    exact ⟨s,file,⟨row,mem,eq,loaded,path,bytes⟩,deps⟩
  intro h
  refine ⟨⟨h.unique,?_⟩,h.complete⟩
  intro a row
  obtain ⟨s,file,bound,deps⟩ := h.each _ row
  exact ⟨s,bound.spec,⟨bound.key,file,bound.file,bound.path,bound.bytes⟩,deps⟩

theorem Accepted.identifies (h : Accepted plan files x) (ha : a ∈ x.rows)
    (hb : b ∈ x.rows) (same : a.address = b.address) : a = b :=
  ImageCatalog.unique h.unique ha hb same

theorem Bound.unique (c : Catalog plan files reports) (h : Accepted plan files x)
    (left : Bound plan files x a s image) (right : Bound plan files x b t other)
    (same : a.address = b.address) : a = b ∧ s = t ∧ image = other := by
  have eq := h.identifies left.row right.row same
  subst b
  have label := c.byName left.spec right.spec (left.key.trans right.key.symm)
  subst t
  exact ⟨rfl,rfl,c.byPath left.file right.file (left.path.trans right.path.symm)⟩

theorem Bound.shared (left : Bound plan files x a s image)
    (right : Bound plan files x b t other)
    (space : a.space = b.space) (code : a.code.codeHash = b.code.codeHash) :
    image.hex = other.hex := by
  have yes := left.bytes
  rw [recorded,space,code,right.bytes] at yes
  exact (congrArg Reply.hex (Option.some.inj yes)).symm

theorem Accepted.imported (c : Catalog plan files reports) (h : Accepted plan files x)
    (parent : Bound plan files x a s image) {key : String} (edge : key ∈ s.targets) :
    ∃ b t child, Bound plan files x b t child ∧ b.contract = key ∧
      x.imported a.address key = some b.address ∧
      ∃ r ∈ reports, r.root = image ∧ child ∈ r.imports := by
  obtain ⟨u,_,another,deps⟩ := h.each _ parent.row
  obtain ⟨_,rfl,_⟩ := Bound.unique c h parent another rfl
  obtain ⟨b,seen,eq,got⟩ := deps _ edge
  obtain ⟨t,child,bound,_⟩ := h.each _ seen
  exact ⟨b,t,child,bound,eq,got,c.nested parent.spec parent.file parent.path
    (by rw [bound.key,eq]; exact edge) bound.spec bound.file bound.path⟩

end SoraSwap.ImageEvidence
