/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ImageSummary

/-!
Keep request decoding and release selection with the signer auditor.
The independent file and deployment comparison needs just the network,
contract address, contract key, public method and one set of image fields.
The result depends on faithful extraction, including all failures.
-/
namespace SoraSwap.ImageDisclosure
open ImageCatalog (Plan)
open ImageEvidence (Snapshot)
open ComparedImages (Image)
open ImageReview (Row)
open ImageSummary (Single)
open AssetIntent (Ticket)
open SignerTimeline (Population)
open MultiSigner (Directory Step events)
open SourceBatch (Inputs)

structure Notice where
  network : List UInt8
  address : String
  contract : String
  method : String
  image : Row
  deriving DecidableEq

def view (t : Ticket) (r : Row) : Notice :=
  ⟨t.request.network,t.address,t.contract,t.signature.root,r⟩

def project (input : Option Single) : Option Notice := do
  let a ← input
  let t ← WriterBody.restore a.expand.directory a.request.1 a.request.2
  return view t a.row

def read (store : WriterArtifact.Snapshot) (a : Notice) :
    Option (DeploymentIntent.Choice × CanonicalRequest.Bytes) := do
  let choice ← DeploymentIntent.select store.deployments store.contracts
    ⟨a.image.target.environment,a.address,a.image.target.code⟩
  if choice.record.key = a.contract then
    let bytes ← store.read choice.contract.artifact
    if CallArtifact.literal bytes = a.image.target.code.codeHash then some (choice,bytes) else none
  else none

def compare (plan : Plan) (files : List Image) (x : Snapshot)
    (store : WriterArtifact.Snapshot) (a : Notice) :=
  ImageReview.localFile store a.image &&
    x.rows.any fun b => decide (b.address = a.address ∧ b.code = a.image.target.code) &&
      plan.any fun s => decide (s.name = a.contract) &&
        files.any fun file => decide (file.path = s.path) &&
          (read store a).any fun (choice,bytes) =>
            decide (choice.contract.artifact = store.root ++ "/" ++ file.path ∧
              ArgumentHash.hex bytes = file.hex)

def verify (plan : Plan) (files : List Image) (x : Snapshot)
    (store : WriterArtifact.Snapshot) (a : Notice) :=
  (decide (a.network = x.network ∧ AssetBindings.owners.lookup a.method = some a.contract) &&
    x.rows.any fun b => decide (b.address = a.address ∧ b.contract = a.contract)) &&
  (store.deployments.all fun r =>
    decide (r.address = a.address → some a.contract = some r.key)) &&
  compare plan files x store a

def check (plan : Plan) (files : List Image) (x : Snapshot)
    (store : WriterArtifact.Snapshot) (input : Option Notice) :=
  input.any (verify plan files x store)

def notices {p : Population} {n : Nat} (users : Directory) (s : Ledger.State n)
    (xs : List (Step p n)) :=
  (ImageSummary.summarize users s xs).map project

variable {plan : Plan} {files : List Image} {x : Snapshot} {store : WriterArtifact.Snapshot}
  {p : Population} {n : Nat} {env : Inputs n} {t : Ticket} {a b : Single}

theorem selected (row : Row) :
    read store (view t row) =
      WriterArtifact.pick store row.target.environment t row.target.code := by
  rfl

theorem target (restored : WriterBody.restore a.expand.directory a.request.1 a.request.2 = some t) :
    (a.expand.directory t.key).resolve t.address = some t.contract := by
  obtain ⟨f,_,r⟩ := Option.bind_eq_some_iff.mp restored
  obtain ⟨_,resolved,r⟩ := Option.bind_eq_some_iff.mp r
  obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp r
  cases last
  exact resolved

theorem exact (input : Option Single) :
    check plan files x store (project input) = ImageSummary.check plan files x store input := by
  cases input with
  | none => rfl
  | some one =>
    simp only [check,project,Option.bind_eq_bind,Option.bind_some,ImageSummary.check,
      Option.any_some,ImageReview.check,ImageReview.review,
      show one.expand.request = one.request from rfl]
    cases h : WriterBody.restore one.expand.directory one.request.1 one.request.2 with
    | none => rfl
    | some t =>
      simp only [Option.bind_some,Option.any_some,ImageInspection.aligned,target h,
        show one.expand.rows = [one.row] from rfl,List.isEmpty_cons,List.all_cons,List.all_nil,
        Bool.not_false,Bool.and_true]
      rfl

theorem identical {u v : Ticket}
    (first : WriterBody.restore a.expand.directory a.request.1 a.request.2 = some u)
    (second : WriterBody.restore b.expand.directory b.request.1 b.request.2 = some v) :
    project (some a) = project (some b) ↔
      u.request.network = v.request.network ∧ u.address = v.address ∧
      u.contract = v.contract ∧ u.signature.root = v.signature.root ∧ a.row = b.row := by
  simp only [project,Option.bind_eq_bind,Option.bind_some,first,second,view]
  exact Option.some.injEq .. |>.to_iff.trans (Notice.mk.injEq ..).to_iff

def batch {p : Population} {n : Nat} (users : Directory) (s : Ledger.State n)
    (xs : List (Step p n)) :=
  (notices users s xs).eraseDups

theorem distinct (rows : List (Option Notice)) : rows.eraseDups.Nodup := by
  cases rows with
  | nil => simp
  | cons r rest =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,distinct _⟩
termination_by rows.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem sameSet {rows other : List (Option Notice)}
    (same : ∀ a, a ∈ rows ↔ a ∈ other) :
    rows.all (check plan files x store) = other.all (check plan files x store) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,same]

theorem total (users : Directory) (s : Ledger.State n) (xs : List (Step p n)) :
    (batch users s xs).all (check plan files x store) =
      (ImageSummary.summarize users s xs).all (ImageSummary.check plan files x store) := by
  rw [batch,sameSet (fun _ => List.mem_eraseDups)]
  simp only [notices,List.all_map,Function.comp_def,exact]

theorem equivalent (env : Inputs n) (s : Ledger.State n) (xs : List (Step p n))
    (codec : ∀ j, p.fields j = BodyCodec.decode) :
    (batch env.users s xs).all (check plan files x store) =
      ImageInspection.check plan files x store env s xs :=
  (total env.users s xs).trans (ImageSummary.all env s xs codec)

theorem verified {s : Ledger.State n} {xs : List (Step p n)}
    (codec : ∀ j, p.fields j = BodyCodec.decode)
    (ok : (batch env.users s xs).all (check plan files x store) = true) :
    ImageJournal.inspected plan files x store env s xs :=
  ImageInspection.verified ((equivalent env s xs codec).symm.trans ok)

open ImageSummary (collapse)
open ImageReview (packet)
open SourceReplay (requests)
open SignerTimeline (Event)

def Issued (plan : Plan) (files : List Image) (x : Snapshot) (store : WriterArtifact.Snapshot)
    (users : Directory) (log : List (Event p)) (key : RequestBook.Ticket) (notice : Notice) :=
  ∃ one t, ImageSummary.Consistent plan files x store users log key one ∧
    WriterBody.restore users key.1 key.2 = some t ∧ notice = view t one.row ∧
    project (collapse (packet users log key)) = some notice ∧
    verify plan files x store notice = true

theorem issue {key : RequestBook.Ticket} {users : Directory} {log : List (Event p)}
    (codec : ∀ j, p.fields j = BodyCodec.decode)
    (h : check plan files x store (project (collapse (packet users log key))) = true) :
    ∃ notice, Issued plan files x store users log key notice := by
  obtain ⟨one,signed⟩ := ImageSummary.consistent codec ((exact _).symm.trans h)
  have dir : one.expand.directory = (packet users log key).directory := by
    obtain ⟨req,acct,dep,_⟩ := ImageSummary.reduced.mp signed.selected
    simp only [Single.expand,req,acct,dep]
    rfl
  have restore : WriterBody.restore one.expand.directory one.request.1 one.request.2 =
      WriterBody.restore users key.1 key.2 := by
    rw [dir,signed.request]
    exact (SourceDirectory.same (ImageReview.lookup users)).symm
  simp only [signed.selected,project,Option.bind_eq_bind,Option.bind_some,restore] at h
  cases read : WriterBody.restore users key.1 key.2 with
  | none =>
    rw [read] at h
    contradiction
  | some t =>
    rw [read] at h
    exact ⟨view t one.row,one,t,signed,read,rfl,
      by simp only [signed.selected,project,Option.bind_eq_bind,Option.bind_some,restore,read]; rfl,h⟩

structure Complete (plan : Plan) (files : List Image) (x : Snapshot) (store : WriterArtifact.Snapshot)
    (users : Directory) (s : Ledger.State n) (xs : List (Step p n)) : Prop where
  distinct : (batch users s xs).Nodup
  valid : none ∉ batch users s xs
  each : ∀ key ∈ requests s xs, ∃ a, some a ∈ batch users s xs ∧
    Issued plan files x store users (events xs) key a
  only : ∀ a, some a ∈ batch users s xs → ∃ key ∈ requests s xs,
    Issued plan files x store users (events xs) key a

theorem complete {s : Ledger.State n} {xs : List (Step p n)} {users : Directory}
    (codec : ∀ j, p.fields j = BodyCodec.decode)
    (ok : (batch users s xs).all (check plan files x store) = true) :
    Complete plan files x store users s xs := by
  have mem (a : Option Notice) : a ∈ batch users s xs ↔
      ∃ key ∈ requests s xs, project (collapse (packet users (events xs) key)) = a := by
    simp only [batch,notices,ImageSummary.summarize,ImageReview.packets,List.mem_eraseDups,
      List.map_map,Function.comp_def,List.mem_map]
  refine ⟨distinct _,?_,?_,?_⟩
  · intro bad
    have impossible := List.all_eq_true.mp ok _ bad
    contradiction
  · intro key hit
    have seen := (mem _).mpr ⟨key,hit,rfl⟩
    obtain ⟨a,claim⟩ := issue codec (List.all_eq_true.mp ok _ seen)
    refine ⟨a,?_,claim⟩
    obtain ⟨_,_,_,_,_,eq,_⟩ := claim
    rwa [eq] at seen
  intro a hit
  obtain ⟨key,used,eq⟩ := (mem _).mp hit
  obtain ⟨b,claim⟩ := issue codec (List.all_eq_true.mp ok _ ((mem _).mpr ⟨key,used,rfl⟩))
  refine ⟨key,used,?_⟩
  have same : b = a := by
    obtain ⟨_,_,_,_,_,projected,_⟩ := claim
    exact Option.some.inj (projected.symm.trans eq)
  rwa [← same]

end SoraSwap.ImageDisclosure
