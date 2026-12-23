/- SPDX-License-Identifier: Apache-2.0 -/
import NativeImageRelease
import NativeImageDelivery
import NativeImageSigningExample
import SoraSwap.WriterArtifactExamples

/-!
Exercise the joint gate on a signed transfer with real digest calculations.
The tiny file is a synthetic byte sequence. The singleton catalog checks
file identity only and makes no claim about executing that file.
-/
namespace SoraSwap.NativeImageReserve

open WriterArtifactExamples (image code)
open NativeImageDelivery (delivery block log)
open NativeIntent.Reserve (ticket approval request resolver valid compiled)
open NativeOwnerPayment (users accepted history)
open NativeSeriesExample (settings)
open NativePortfolioExample (main idle)
open NativePrivateExample (inspection)
open NativePolicyExample (opening)
open NativeSeries (Runs)
open NativePortfolioProof (events)
open NativeFunding (transfer)
open NativeImageRelease (release)
open SignedFunding (start root)
open PermitFunding (people payment)
open AssetAccess (Entry)
open AssetPath (Rule)
open AssetIntent (Ticket)
open DeploymentIntent (Deployment Contract Choice)
open ImageEvidence (Instance Reply)
open ImageInspection (observed inspect)
open WriterArtifact (Snapshot)
open SignerTimeline (Event)
open PostedHistory (posted batch)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}
  {e : Entry} {k : CoverExecution.Controls 2} {v : Ticket → SwapIntent.Venue 2}
  {h : Ticket → N3xIntent.Snapshot 2} {z : NativeProgram.Store}

def file : ComparedImages.Image := ⟨"artifacts/compiled/cover/policy_manager.to","49564d01"⟩
def spec : ImageCatalog.Spec := ⟨⟨"cover","policy_manager"⟩,[]⟩
def reports : List ComparedImages.Report := [⟨file,[]⟩]
def row : Instance := ⟨SignedExample.address,"cover.policy_manager",1,code⟩
def reply : Reply := ⟨SignedExample.network.bytes,1,code.codeHash,file.hex⟩
def observation : ImageData.Capture := ⟨SignedExample.network.bytes,[⟨row,[]⟩],[reply]⟩
def world := ImageData.snapshot observation
def record : Deployment :=
  ⟨"cover.policy_manager.deploy.json","testnet",SignedExample.address,
    "cover.policy_manager","cover",code⟩
def contract : Contract := ⟨"cover.policy_manager","cover","/project/" ++ file.path,true,".ko",true,".to"⟩
def chosen : Choice := ⟨record,contract⟩
def store : Snapshot :=
  ⟨"/project",[record],[contract],fun path => if path = contract.artifact then some image else none⟩
def changed : Snapshot := {store with read := fun _ => some [73,86,77,2]}
def ticks : NativeImageSeries.Ticks people 2 := fun _ _ _ => none
def key : RequestBook.Ticket := (0,request)
def sent : Event people := .send 0 (.browser delivery)

theorem catalog : ImageCatalog.Catalog [spec] [file] reports :=
  ImageCatalog.certify (by decide +kernel) rfl
    (ComparedImages.closed [] (by decide +kernel) rfl rfl rfl)

theorem verifiedObservation : ImageData.Verified [spec] [file] observation :=
  ImageData.verify_iff.mp (by decide +kernel)

theorem imports : NativeImageSeries.Imports world [block e k v h z] := by
  intro b mem
  obtain rfl := List.mem_singleton.mp mem
  funext addr name
  change none = (ImageData.snapshot observation).imported addr name
  simp only [ImageData.snapshot,observation,List.find?_cons,List.find?_nil]
  split <;> rfl

theorem restored (name : e.name = root) :
    WriterBody.restore users key.1 key.2 = some ticket := by
  let d : PostedHistory.Policy 2 := ⟨request.network,users,resolver,[approval]⟩
  let call := NativeOwnerPayment.request e (accepted delivery)
  have tag : call.tag = some (approval.ticket.key,accepted delivery) := rfl
  have ok : PostedHistory.Approved d (batch call) approval := by
    refine ⟨0,request,rfl,name.symm,?_,valid,(AssetPermit.compile_iff.mp compiled).2⟩
    change [approval].filter (AssetPermit.matchesRequest 0 request) = [approval]
    have hit : AssetPermit.matchesRequest 0 request approval = true := decide_eq_true ⟨rfl,rfl⟩
    rw [List.filter_cons_of_pos hit]
    rfl
  exact WriterBody.restored ok tag

theorem observedFile : observed store delivery = true := by
  have reached := ((Privacy.reaches_submission ..).mp delivery.gates).1
  simp only [observed,Option.any_eq_true,decide_eq_true_eq]
  have prior := DeploymentIntent.before_key (p := delivery.prep)
    (ds := store.deployments) (cs := store.contracts) (helper := fun _ => true) rfl reached
  obtain ⟨x,called,_⟩ := prior
  have same : x = chosen :=
    Option.some.inj ((DeploymentIntent.selected.mpr (DeploymentIntent.launch.mp called).2).symm.trans rfl)
  subst x
  exact ⟨chosen,called,image,rfl,rfl,rfl,NativeImageDelivery.literal⟩

theorem selection : WriterArtifact.Selection store "testnet" ticket code chosen image :=
  ⟨DeploymentIntent.selected.mp rfl,rfl,rfl,WriterArtifactExamples.hash⟩

theorem matching (s : Snapshot) :
    inspect [spec] [file] world s key ticket sent =
      some (observed s delivery && ImageReceipt.verify [spec] [file] world s delivery ticket) :=
  ite_eq_left (show people.verification 0 = people.verification key.1 ∧ delivery.sent.req = key.2 from
    ⟨rfl,NativeImageDelivery.same⟩)

theorem correct : inspect [spec] [file] world store key ticket sent = some true := by
  have pass : ImageReceipt.verify [spec] [file] world store delivery ticket = true := by
    exact List.any_eq_true.mpr ⟨row,List.mem_cons_self,Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true ⟨rfl,rfl⟩,List.any_eq_true.mpr ⟨spec,List.mem_cons_self,Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true rfl,List.any_eq_true.mpr ⟨file,List.mem_cons_self,
          Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,selection.comparison.mpr ⟨rfl,rfl⟩⟩⟩⟩⟩⟩⟩
  rw [matching,observedFile,pass,Bool.and_true]

theorem wrong : inspect [spec] [file] world changed key ticket sent = some false := by
  have fail : WriterArtifact.compare changed "testnet" ticket code file = false := by
    decide +kernel
  have no : ImageReceipt.verify [spec] [file] world changed delivery ticket = false := by
    simp only [ImageReceipt.verify,world,ImageData.snapshot,observation,List.map_cons,List.map_nil,
      List.any_cons,List.any_nil,Bool.or_false]
    change (_ && (_ && (_ && WriterArtifact.compare changed "testnet" ticket code file))) = false
    simp [fail]
  rw [matching,no,Bool.and_false]

theorem gates (name : e.name = root) (s : Snapshot) {ok : Bool}
    (aligned : ImageInspection.aligned s users ticket = true)
    (seen : inspect [spec] [file] world s key ticket sent = some ok) :
    NativeImageRelease.check [spec] [file] entries table fs world s ticks start [block e k v h z] = ok := by
  let b := block e k v h z
  let env := NativeImageSeries.environment entries table fs ticks start b
  let call := NativeOwnerPayment.request e (accepted delivery)
  have hooks : (posted start b.steps).all
      (HookEvidence.check (NativeImageSeries.policy start b) (ticks start b)) = true := by
    have bs : posted start b.steps = [batch call] := rfl
    have eq : (batch call).name = root := name
    rw [bs,List.all_cons,HookEvidence.check,eq]
    rfl
  have inspected : ImageInspection.check [spec] [file] world s env start b.steps = ok := by
    have req : SourceReplay.requests start b.steps = [key] := rfl
    have logEq : MultiSigner.events b.steps = [sent] := rfl
    have read : WriterBody.restore env.users key.1 key.2 = some ticket := restored name
    have origin : ImagePrediction.root world ticket = true := by decide +kernel
    rw [ImageInspection.check,req,List.all_cons,ImageInspection.ticket,read,Option.any_some,logEq]
    simp only [List.filterMap_cons_some seen,List.filterMap_nil,origin,Bool.true_and]
    have directory : ImageInspection.aligned s env.users ticket = true := aligned
    simp [directory]
  have shown := (ImageDisclosure.equivalent (plan := [spec]) (files := [file]) (store := s)
    (x := world) env start b.steps (fun _ => rfl)).trans inspected
  change NativeImageRelease.check [spec] [file] entries table fs world s ticks start [b] = ok
  rw [NativeImageRelease.check,NativeImageSeries.check,hooks,NativeImageSeries.check,
    NativeImagePosition.inspect,NativeImagePosition.inspect]
  change (true && (ImageDisclosure.batch env.users start b.steps).all
      (ImageDisclosure.check [spec] [file] world s) && true &&
      (ImageInspection.check [spec] [file] world s env start b.steps && true)) = ok
  simp [shown,inspected]

theorem suppressed {d : NativeSeries.Settings 2} {bs : List (NativeSeries.Block people 2)}
    (lf : Bool) (cut : Nat) :
    release [spec] [file] entries table fs world store ticks d [main,idle] start opening
      bs (log lf) (NativeEdFileExample.echo cut) = none := by
  have deny : NativeEdRelease.release table fs d [main,idle] start opening bs
      (log lf) (NativeEdFileExample.echo cut) = none := by
    apply NativeEdFileExample.hidden (i := 0)
    · exact .inl (.inl ⟨.browser delivery,List.mem_singleton_self _⟩)
    intro safe
    exact safe.1.1.1 ⟨[],[],by simp [NativePrivateRelease.stream,NativeEdFileExample.echo,people]⟩
  simp [release,NativeRequest.release,deny]

def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ImageCatalog.Catalog [spec] [file] reports ∧ ImageData.Verified [spec] [file] observation ∧
  ∃ e ∈ entries, e.name = root ∧ ∃ out, ∀ k v h, ∃ z, ∀ v' h' pad,
    let d := settings v' h' pad
    let bs := [block e k v h z]
    Runs d start opening bs z ∧ NativeImageSeries.Imports world bs ∧
    events [out] = [transfer] ∧ ∀ lf,
    let publish := fun reader =>
      release [spec] [file] entries table fs world reader ticks d [main,idle] start opening bs (log lf)
    NativeSignerSource.Protected d [main,idle] start bs (log lf) (inspection true) [] transfer
      [.observe sent] [] 0 (accepted delivery) 0 delivery ∧
    publish store (inspection true) = some [out] ∧
    publish changed (inspection true) = none ∧
    ∀ cut, publish store (NativeEdFileExample.echo cut) = none

theorem verified (prior : NativeImageDelivery.Example entries table fs) :
    Example entries table fs := by
  obtain ⟨e,mem,name,out,each⟩ := prior
  refine ⟨catalog,verifiedObservation,e,mem,name,out,?_⟩
  intro k v h
  obtain ⟨z,full⟩ := each k v h
  refine ⟨z,?_⟩
  intro v' h' pad
  obtain ⟨ran,moved,accepted⟩ := full v' h' pad
  refine ⟨ran,imports,moved,?_⟩
  intro lf
  have report := accepted lf
  refine ⟨NativeImageSigningExample.single (entry := e) (input := delivery) rfl moved report,
    NativeImageRelease.release_iff.mpr ⟨gates name store rfl correct,report.released⟩,?_,
    suppressed lf⟩
  exact ite_eq_right (Bool.eq_false_iff.mp (gates name changed rfl wrong))

end SoraSwap.NativeImageReserve
