/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ImageFrames
import SoraSwap.SourceValidity

/-!
Resolve the root request by its network, address and deployment key.
Give every instruction a path from that exact file through the compared
images, using the very same storage resolver as the amount calculation.
-/
namespace SoraSwap.ImagePrediction
open ImageCatalog (Catalog Plan Spec)
open ImageEvidence (Instance Snapshot Bound Accepted)
open ImageFrames (Covers Here Linked Graph)
open ComparedImages (Image Report)
open SourceBatch (Inputs predict)
open AssetIntent (Ticket)
open AssetPath (Rule)
open AssetBinding (Function)
open CanonicalRequest (Request)

variable {n : Nat} {env : Inputs n} {plan : Plan} {files : List Image}
  {reports : List Report} {x : Snapshot} {k : Nat} {q : Request}
  {t : Ticket} {a : Instance} {s : Spec} {image : Image} {r : Rule}
  {ops : List (Ledger.Op n)}

def root (x : Snapshot) (t : Ticket) :=
  decide (t.request.network = x.network ∧
    AssetBindings.owners.lookup t.signature.root = some t.contract) &&
  x.rows.any fun a => decide (a.address = t.address ∧ a.contract = t.contract)

def check (x : Snapshot) (env : Inputs n) (k : Nat) (q : Request) :=
  (WriterBody.restore env.users k q).any (root x)

structure Origin (plan : Plan) (files : List Image) (x : Snapshot)
    (t : Ticket) (a : Instance) (s : Spec) (image : Image) : Prop where
  bound : Bound plan files x a s image
  network : t.request.network = x.network
  target : a.address = t.address
  owner : a.contract = t.contract
  label : AssetBindings.owners.lookup t.signature.root = some t.contract

theorem accepted (h : Accepted plan files x)
    (parsed : SourceValidity.Parsed env k q ops t r)
    (yes : check x env k q = true) :
    ∃ a s image, Origin plan files x t a s image := by
  simp only [check,parsed.restored,Option.any_some,root,Bool.and_eq_true,
    List.any_eq_true,decide_eq_true_eq] at yes
  obtain ⟨⟨net,owner⟩,a,seen,addr,key⟩ := yes
  obtain ⟨s,file,found,_⟩ := h.each _ seen
  exact ⟨a,s,file,found,net,addr,key,owner⟩

theorem Origin.unique {b : Instance} {other : Spec} {alt : Image}
    (c : Catalog plan files reports) (h : Accepted plan files x)
    (first : Origin plan files x t a s image)
    (second : Origin plan files x t b other alt) :
    a = b ∧ s = other ∧ image = alt :=
  Bound.unique c h first.bound second.bound (first.target.trans second.target.symm)

def Located (plan : Plan) (files : List Image) (reports : List Report)
    (x : Snapshot) (env : Inputs n) (image : Image) (t : Ticket)
    (i : Nat) (o : Ledger.Op n) :=
  ∃ site b, (env.model.word t)[i]? = some site ∧
    AssetBinding.bind env.model.functions site = some b ∧
    AssetOperands.Matched env.resolve t b o ∧
    AssetPrincipal.Bound env.resolve t b i o ∧ AmountBinding.Bound env.resolve t b i o ∧
    Covers plan files reports x env.resolve.storage image ⟨t.address,none⟩
      t.signature.root t.contract b.calls

theorem locate (world : Linked plan files reports x env.resolve.storage)
    (graph : Graph plan env.model.functions)
    (source : SourceValidity.Result env k q ops t r)
    (start : Origin plan files x t a s image)
    {first last : List (Ledger.Op n)} {o : Ledger.Op n} (cut : ops = first ++ o :: last) :
    Located plan files reports x env image t first.length o := by
  obtain ⟨_,_,_,_,l,site,_,b,f,_,split,index,_,read,member,named,_,_,chain,matched,principal,amount⟩ :=
    source.locations _ _ _ cut
  have here : Here plan files reports x image ⟨t.address,none⟩ f.name t.contract :=
    ⟨by rw [named]; exact start.label,a,s,image,start.bound,start.target,start.owner,.here⟩
  have covered := ImageFrames.chain world graph member here chain
  rw [named] at covered
  refine ⟨site,b,?_,read,matched,principal,amount,covered⟩
  rw [split,← index,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

structure Result (plan : Plan) (files : List Image) (reports : List Report)
    (x : Snapshot) (env : Inputs n) (k : Nat) (q : Request) (ops : List (Ledger.Op n))
    (t : Ticket) (r : Rule) (a : Instance) (s : Spec) (image : Image) : Prop where
  source : SourceValidity.Result env k q ops t r
  origin : Origin plan files x t a s image
  report : ∃ rep ∈ reports, rep.root = image ∧ rep.imports.map Image.path = s.edges
  positions : ∀ first o last, ops = first ++ o :: last →
    Located plan files reports x env image t first.length o

def Checked (plan : Plan) (files : List Image) (reports : List Report)
    (entries : List AssetAccess.Entry) (table : List Rule) (fs : List Function) :=
  ∀ {n : Nat} (x : Snapshot) (env : Inputs n), env.model.entries = entries →
    env.model.table = table → env.model.functions = fs →
    ImageEvidence.check plan files x = true → env.resolve.storage.imported = x.imported →
    ∀ k q ops, predict env k q = some ops → check x env k q = true →
      ∃ t r a s file, Result plan files reports x env k q ops t r a s file

theorem verified {entries : List AssetAccess.Entry} {table : List Rule} {fs : List Function}
    (catalog : Catalog plan files reports) (edges : Graph plan fs)
    (proof : SourceValidity.Checked entries table fs) :
    Checked plan files reports entries table fs := by
  intro n x env bundle routes functions loaded resolver k q ops computed pinned
  obtain ⟨t,r,valid⟩ := proof env bundle routes functions k q ops computed
  have acceptedSnapshot := ImageEvidence.check_iff.mp loaded
  obtain ⟨a,s,file,first⟩ := accepted acceptedSnapshot valid.parsed pinned
  have world : Linked plan files reports x env.resolve.storage := ⟨catalog,acceptedSnapshot,resolver⟩
  subst fs
  exact ⟨t,r,a,s,file,valid,first,catalog.report first.bound.spec first.bound.file first.bound.path,
    fun _ _ _ => locate world edges valid first⟩

end SoraSwap.ImagePrediction
