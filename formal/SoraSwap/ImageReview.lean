/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ImageInspection

/-!
A per-request image check needs only the submitted request, its directory
lookup, the public images and the target and digest fields of matching
sends. The trusted observer selects these rows. A row is not a signature
or proof of the completeness of the log.
-/
namespace SoraSwap.ImageReview
open ImageCatalog (Plan)
open ComparedImages (Image)
open ImageEvidence (Snapshot)
open ImageInspection (observed aligned inspect ticket)
open MultiSigner (Directory Step events)
open RequestBook (Ticket)
open SignerTimeline (Event Population)
open BrowserSubmission (Delivery)
open DeploymentIntent (Query query select)
open SourceBatch (Inputs)
open SignedCalls (Context)

structure Row where
  target : Query
  code : String
  artifact : String

def disclose {c : Context} (d : Delivery c) : Row :=
  ⟨query d.prep,d.exchange.code,d.exchange.artifact⟩

def extract {p : Population} (key : Ticket) : Event p → Option Row
  | .send j (.browser d) =>
    if p.verification j = p.verification key.1 ∧ d.sent.req = key.2 then
      some (disclose d)
    else none
  | _ => none

def localFile (store : WriterArtifact.Snapshot) (row : Row) :=
  (select store.deployments store.contracts row.target).any fun choice =>
    (store.read choice.contract.artifact).any fun image =>
      decide (row.code = row.target.code.codeHash ∧ row.artifact = CallArtifact.literal image)

def compare (plan : Plan) (files : List Image) (x : Snapshot)
    (store : WriterArtifact.Snapshot) (t : AssetIntent.Ticket) (row : Row) :=
  localFile store row &&
    x.rows.any fun a => decide (a.address = t.address ∧ a.code = row.target.code) &&
      plan.any fun s => decide (s.name = t.contract) &&
        files.any fun file => decide (file.path = s.path) &&
          WriterArtifact.compare store row.target.environment t row.target.code file

def review (plan : Plan) (files : List Image) (x : Snapshot)
    (store : WriterArtifact.Snapshot) (users : Directory) (key : Ticket) (rows : List Row) :=
  (WriterBody.restore users key.1 key.2).any fun t =>
    ImagePrediction.root x t && aligned store users t &&
      !rows.isEmpty && rows.all (compare plan files x store t)

variable {p : Population} {plan : Plan} {files : List Image} {x : Snapshot}
  {store : WriterArtifact.Snapshot} {key : Ticket} {log : List (Event p)}
  {n : Nat} {env : Inputs n}

theorem file {c : Context} (d : Delivery c) :
    observed store d = localFile store (disclose d) := by
  have sign := (Privacy.reaches_submission ..).mp d.gates |>.1
  have intent : d.prep.raw.localIntentVerified = true := (CallBudget.signing sign).2.2.2.1
  have prior : Privacy.reaches
      (Privacy.passed (DetachedSigning.Projection.digest c.blake) d.prep.draft)
      .verify Privacy.Source.stages := by
    simp only [BrowserSubmission.Delivery.prep]
    simp [Privacy.Source.stages,Privacy.reaches] at sign ⊢
    grind
  simp only [observed,DeploymentIntent.invoke,prior,ite_true,intent,true_and]
  rfl

theorem projection (t : AssetIntent.Ticket) :
    log.filterMap (inspect plan files x store key t) =
      (log.filterMap (extract key)).map (compare plan files x store t) := by
  rw [List.map_filterMap]
  congr 1
  funext event
  cases event with
  | send j ev =>
    cases ev with
    | browser d =>
      simp only [inspect,extract]
      split
      · rw [file]
        rfl
      · rfl
    | other => rfl
  | _ => rfl

theorem exact (env : Inputs n) (key : Ticket) (log : List (Event p)) :
    ticket plan files x store env log key =
      review plan files x store env.users key (log.filterMap (extract key)) := by
  simp only [ticket,review,projection,List.isEmpty_map,List.all_map,Function.comp_def,id]

structure Packet where
  request : Ticket
  account : String
  deployment : Option String
  rows : List Row

def packet {p : Population} (users : Directory) (log : List (Event p)) (k : Ticket) : Packet :=
  ⟨k,(users k.1).account,(SourceDirectory.address k.2).bind (users k.1).resolve,
    log.filterMap (extract k)⟩

def Packet.directory (a : Packet) : Directory := fun i =>
  ⟨if i = a.request.1 then a.account else "",fun addr =>
    if i = a.request.1 ∧ SourceDirectory.address a.request.2 = some addr then
      a.deployment else none⟩

def check (plan : Plan) (files : List Image) (x : Snapshot) (store : WriterArtifact.Snapshot)
    (a : Packet) := review plan files x store a.directory a.request a.rows

def packets {p : Population} {n : Nat} (users : Directory) (s : Ledger.State n)
    (xs : List (Step p n)) :=
  (SourceReplay.requests s xs).map (packet users (events xs))

theorem stable {other : Population} {a b : Directory} {ys : List (Event other)}
    (same : SourceDirectory.Agree a b key.1 key.2)
    (rows : log.filterMap (extract key) = ys.filterMap (extract key)) :
    packet a log key = packet b ys key := by
  simp only [packet,rows,same.1]
  cases read : SourceDirectory.address key.2 with
  | none => rfl
  | some addr => simp only [Option.bind_some,same.2 addr read]

theorem lookup (users : Directory) :
    SourceDirectory.Agree users (packet users log key).directory key.1 key.2 := by
  constructor
  · simp [Packet.directory,packet]
  intro addr same
  simp [Packet.directory,packet,same]

theorem equal {users other : Directory} (rows : List Row)
    (same : SourceDirectory.Agree users other key.1 key.2) :
    review plan files x store users key rows = review plan files x store other key rows := by
  rw [review,review,← SourceDirectory.same same]
  cases restored : WriterBody.restore users key.1 key.2 with
  | none => rfl
  | some t =>
    obtain ⟨who,_,addr⟩ := SourceDirectory.recovered restored
    simp only [Option.any_some,aligned,who,same.2 _ addr]

theorem privateCheck (env : Inputs n) (key : Ticket) (log : List (Event p)) :
    check plan files x store (packet env.users log key) =
      ticket plan files x store env log key := by
  rw [exact]
  exact (equal _ (lookup env.users)).symm

theorem all (env : Inputs n) (s : Ledger.State n) (xs : List (Step p n)) :
    (packets env.users s xs).all (check plan files x store) =
      ImageInspection.check plan files x store env s xs := by
  simp only [packets,ImageInspection.check,List.all_map,Function.comp_def,privateCheck]

theorem verified {s : Ledger.State n} {xs : List (Step p n)}
    (ok : (packets env.users s xs).all (check plan files x store) = true) :
    ImageJournal.inspected plan files x store env s xs :=
  ImageInspection.verified ((all env s xs).symm.trans ok)

theorem accepted {a : Packet} (ok : check plan files x store a = true) :
    ∃ t, WriterBody.restore a.directory a.request.1 a.request.2 = some t ∧
      ImagePrediction.root x t = true ∧ WriterArtifact.aligned store a.directory t ∧
      a.rows ≠ [] ∧ ∀ row ∈ a.rows, compare plan files x store t row = true := by
  simp only [check,review,Option.any_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    List.isEmpty_eq_false_iff,List.all_eq_true] at ok
  obtain ⟨t,h,⟨⟨root,matchDir⟩,present⟩,each⟩ := ok
  exact ⟨t,h,root,fun r mem => of_decide_eq_true (List.all_eq_true.mp matchDir r mem),present,each⟩

theorem present {users : Directory}
    (ok : check plan files x store (packet users log key) = true) :
    ∃ j d, Event.send j (.browser d) ∈ log ∧ p.verification j = p.verification key.1 ∧
      d.sent.req = key.2 ∧ observed store d = true := by
  obtain ⟨t,_,_,_,nonempty,each⟩ := accepted ok
  obtain ⟨row,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
  have good := (Bool.and_eq_true_iff.mp (each _ mem)).1
  obtain ⟨e,hit,same⟩ := List.mem_filterMap.mp mem
  unfold extract at same
  split at same <;> try contradiction
  split at same <;> try contradiction
  rename_i j d linked
  cases same
  exact ⟨j,d,hit,linked.1,linked.2,(file d).trans good⟩

end SoraSwap.ImageReview
