/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ImageReview

/-!
A successful local review identifies exactly one distinct image row.
Only disclose that row. No match and conflicting matches both give none.
The observer selecting rows still needs the complete original history.
-/
namespace SoraSwap.ImageSummary
open ImageReview (Packet Row packet extract compare localFile)
open ImageCatalog (Plan)
open ImageEvidence (Snapshot)
open ComparedImages (Image)
open MultiSigner (Directory Step events)
open SignerTimeline (Population Event)
open SourceBatch (Inputs)

deriving instance DecidableEq for DeploymentIntent.Query
deriving instance DecidableEq for Row

structure Single where
  request : RequestBook.Ticket
  account : String
  deployment : Option String
  row : Row

def Single.expand (a : Single) : Packet :=
  ⟨a.request,a.account,a.deployment,[a.row]⟩

def collapse (a : Packet) : Option Single :=
  match a.rows with
  | [] => none
  | r :: rs =>
    if rs.all fun s => decide (s = r) then
      some ⟨a.request,a.account,a.deployment,r⟩
    else none

def check (plan : Plan) (files : List Image) (x : Snapshot)
    (store : WriterArtifact.Snapshot) (a : Option Single) :=
  a.any fun s => ImageReview.check plan files x store s.expand

def summarize {p : Population} {n : Nat} (users : Directory) (s : Ledger.State n)
    (xs : List (Step p n)) :=
  (ImageReview.packets users s xs).map collapse

variable {plan : Plan} {files : List Image} {x : Snapshot} {store : WriterArtifact.Snapshot}
  {n : Nat} {p : Population} {env : Inputs n} {users : Directory}
  {key : RequestBook.Ticket} {log : List (Event p)} {a : Packet} {b : Single}

theorem reduced :
    collapse a = some b ↔
      b.request = a.request ∧ b.account = a.account ∧ b.deployment = a.deployment ∧
        a.rows ≠ [] ∧ ∀ r ∈ a.rows, r = b.row := by
  unfold collapse
  cases a.rows with
  | nil => simp
  | cons r rs =>
    simp only [List.all_eq_true,decide_eq_true_eq,List.forall_mem_cons]
    constructor
    · split
      · rename_i agrees
        intro eq
        cases eq
        exact ⟨rfl,rfl,rfl,List.cons_ne_nil _ _,rfl,agrees⟩
      · simp
    rintro ⟨req,acct,dep,_,rfl,all⟩
    rw [ite_eq_left all,← req,← acct,← dep]

theorem target (codec : ∀ k, p.fields k = BodyCodec.decode)
    {row : Row} (hit : row ∈ log.filterMap (extract key)) :
    SourceDirectory.address key.2 = some row.target.address := by
  obtain ⟨e,member,read⟩ := List.mem_filterMap.mp hit
  unfold extract at read
  split at read <;> try contradiction
  split at read <;> try contradiction
  rename_i j d same
  cases read
  obtain ⟨_,bound⟩ := BrowserSubmission.submitted d
  rw [SourceDirectory.address,← same.2,← codec j]
  exact bound.address.trans (congrArg some (congrArg CallBudget.Target.address bound.budget.1))

theorem unique {r u : Row} (one : localFile store r = true)
    (two : localFile store u = true) (addr : r.target.address = u.target.address) : r = u := by
  simp only [localFile,Option.any_eq_true,decide_eq_true_eq] at one two
  obtain ⟨first,chosen,bs,read,code,image⟩ := one
  obtain ⟨second,other,cs,read',code',image'⟩ := two
  obtain ⟨scope,hash,rfl⟩ := DeploymentIntent.pinned
    (DeploymentIntent.selected.mp chosen) (DeploymentIntent.selected.mp other) addr
  have bytes := Option.some.inj (read.symm.trans read')
  have query : r.target = u.target := by
    exact (congrArg (fun env => DeploymentIntent.Query.mk env r.target.address r.target.code) scope).trans
      ((congrArg (fun v => DeploymentIntent.Query.mk u.target.environment v r.target.code) addr).trans
        (congrArg (DeploymentIntent.Query.mk u.target.environment u.target.address) hash))
  have c := code.trans ((congrArg CallBudget.Code.codeHash hash).trans code'.symm)
  have literal := image.trans ((congrArg CallArtifact.literal bytes).trans image'.symm)
  cases r
  cases u
  congr

theorem existsSingle (codec : ∀ k, p.fields k = BodyCodec.decode)
    (ok : ImageReview.check plan files x store (packet users log key) = true) :
    ∃ one, collapse (packet users log key) = some one := by
  obtain ⟨t,_,_,_,nonempty,each⟩ := ImageReview.accepted ok
  obtain ⟨r,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
  have fixed := (Bool.and_eq_true_iff.mp (each _ mem)).1
  let pkt := packet users log key
  refine ⟨⟨pkt.request,pkt.account,pkt.deployment,r⟩,reduced.mpr
    ⟨rfl,rfl,rfl,nonempty,?_⟩⟩
  intro u hit
  exact unique (Bool.and_eq_true_iff.mp (each _ hit)).1 fixed
    (Option.some.inj ((target codec hit).symm.trans (target codec mem)))

theorem agree (h : collapse a = some b) :
    ImageReview.check plan files x store b.expand = ImageReview.check plan files x store a := by
  obtain ⟨req,acct,dep,someRow,only⟩ := reduced.mp h
  have dir : b.expand.directory = a.directory := by
    simp only [Single.expand,req,acct,dep]
    rfl
  have same (t : AssetIntent.Ticket) :
      a.rows.all (compare plan files x store t) = compare plan files x store t b.row := by
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true]
    constructor
    · obtain ⟨r,mem⟩ := List.exists_mem_of_ne_nil _ someRow
      intro all
      rw [← only r mem]
      exact all r mem
    intro pass r mem
    rw [only r mem]
    exact pass
  have used : a.rows.isEmpty = false := List.isEmpty_eq_false_iff.mpr someRow
  simp only [ImageReview.check,ImageReview.review,dir]
  simp only [Single.expand,req,same,used,
    List.isEmpty_cons,List.all_cons,List.all_nil,Bool.and_true]

theorem equivalent (codec : ∀ k, p.fields k = BodyCodec.decode) :
    check plan files x store (collapse (packet users log key)) =
      ImageReview.check plan files x store (packet users log key) := by
  cases h : collapse (packet users log key) with
  | some b => exact agree h
  | none =>
    symm
    apply Bool.eq_false_iff.mpr
    intro pass
    obtain ⟨_,good⟩ := existsSingle codec pass
    rw [h] at good
    contradiction

theorem all (env : Inputs n) (s : Ledger.State n) (xs : List (Step p n))
    (codec : ∀ k, p.fields k = BodyCodec.decode) :
    (summarize env.users s xs).all (check plan files x store) =
      ImageInspection.check plan files x store env s xs := by
  rw [← ImageReview.all]
  simp only [summarize,ImageReview.packets,List.all_map,Function.comp_def,equivalent codec]

theorem verified {s : Ledger.State n} {xs : List (Step p n)}
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (ok : (summarize env.users s xs).all (check plan files x store) = true) :
    ImageJournal.inspected plan files x store env s xs :=
  ImageInspection.verified ((all env s xs codec).symm.trans ok)

theorem unchanged {other : Population} {u v : Directory} {ys : List (Event other)}
    (dir : SourceDirectory.Agree u v key.1 key.2)
    (rows : ∀ r, r ∈ log.filterMap (extract key) ↔ r ∈ ys.filterMap (extract key)) :
    collapse (packet u log key) = collapse (packet v ys key) := by
  have dep : (packet u log key).deployment = (packet v ys key).deployment := by
    simp only [packet]
    cases read : SourceDirectory.address key.2 with
    | none => rfl
    | some addr => simp only [Option.bind_some,dir.2 addr read]
  have used : (packet u log key).rows ≠ [] ↔ (packet v ys key).rows ≠ [] := by
    constructor
    · intro nonempty
      obtain ⟨r,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
      exact List.ne_nil_of_mem ((rows r).mp mem)
    · intro nonempty
      obtain ⟨r,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
      exact List.ne_nil_of_mem ((rows r).mpr mem)
  have same (b : Single) :
      collapse (packet u log key) = some b ↔ collapse (packet v ys key) = some b := by
    have acct : (packet u log key).account = (packet v ys key).account := dir.1
    rw [reduced,reduced,acct,dep,used]
    simp only [packet,rows]
  cases lhs : collapse (packet u log key) with
  | some b => exact ((same b).mp lhs).symm
  | none =>
    cases rhs : collapse (packet v ys key) with
    | none => rfl
    | some b => exact lhs.symm.trans ((same b).mpr rhs)

structure Consistent (plan : Plan) (files : List Image) (x : Snapshot)
    (store : WriterArtifact.Snapshot) (users : Directory) (log : List (Event p))
    (key : RequestBook.Ticket) (b : Single) : Prop where
  request : b.request = key
  account : b.account = (users key.1).account
  address : SourceDirectory.address key.2 = some b.row.target.address
  deployment : b.deployment = (users key.1).resolve b.row.target.address
  selected : collapse (packet users log key) = some b
  passed : check plan files x store (some b) = true
  localImage : localFile store b.row = true
  seen : ∃ j d, Event.send j (.browser d) ∈ log ∧ p.verification j = p.verification key.1 ∧
    d.sent.req = key.2 ∧ ImageInspection.observed store d = true
  every : ∀ j d, Event.send j (.browser d) ∈ log → p.verification j = p.verification key.1 →
    d.sent.req = key.2 → ImageReview.disclose d = b.row

theorem consistent (codec : ∀ k, p.fields k = BodyCodec.decode)
    (ok : check plan files x store (collapse (packet users log key)) = true) :
    ∃ value, Consistent plan files x store users log key value := by
  have full := (equivalent codec).symm.trans ok
  obtain ⟨one,summary⟩ := existsSingle codec full
  obtain ⟨name,acct,dep,_,only⟩ := reduced.mp summary
  have each : ∀ j d, Event.send j (.browser d) ∈ log → p.verification j = p.verification key.1 →
      d.sent.req = key.2 → ImageReview.disclose d ∈ log.filterMap (extract key) := by
    intro j d hit eq same
    exact List.mem_filterMap.mpr ⟨_,hit,by simp [extract,eq,same]⟩
  obtain ⟨j,d,hit,eq,same,passed⟩ := ImageReview.present full
  have row := each j d hit eq same
  have addr : SourceDirectory.address key.2 = some one.row.target.address := by
    rw [← only _ row]
    exact target codec row
  rw [summary] at ok
  refine ⟨one,name,acct,addr,?_,summary,ok,?_,ImageReview.present full,?_⟩
  · simp only [dep,packet,addr,Option.bind_some]
  · rw [← only _ row,← ImageReview.file]
    exact passed
  exact fun i delivery mem alias request => only _ (each i delivery mem alias request)

end SoraSwap.ImageSummary
