/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SourceValidity
import SoraSwap.WriterKey
import SoraSwap.ComparedImages
import SoraSwap.PayloadBinding
import SoraSwap.CallDisclosure

/-!
Bind the local artifact selected during a browser call to the same
ticket as an independently predicted batch. The deployment record pins
both hashes used during simulation. Only the code digest is computed
from the supplied file. Checking a compared image additionally tests
the project-relative path and every byte, including the header.

Assume a faithful snapshot of the directory, resolved project paths
and the bytes read by the helper. This is local evidence. It does not
authenticate a remote installation or derive an ABI hash from the code.
-/
namespace SoraSwap.WriterArtifact

open DeploymentIntent (Deployment Contract Choice Local select query)
open BrowserSubmission (Delivery)
open CanonicalRequest (Bytes Accepted)
open AssetIntent (Ticket Valid)
open SignedCalls (Context)
open SignerTimeline (Population)
open MultiSigner (Directory)
open CallBudget (Code)
open CallArtifact (literal)
open ComparedImages (Image)
open SourceBatch (Inputs)

structure Snapshot where
  root : String
  deployments : List Deployment
  contracts : List Contract
  read : String → Option Bytes

def pick (s : Snapshot) (env : String) (t : Ticket) (code : Code) : Option (Choice × Bytes) := do
  let x ← select s.deployments s.contracts ⟨env,t.address,code⟩
  if x.record.key = t.contract then
    let image ← s.read x.contract.artifact
    if literal image = code.codeHash then some (x,image) else none
  else none

def review (s : Snapshot) (env : String) (t : Ticket) (code : Code) (expected : Bytes) :
    Option Choice := do
  let (x,image) ← pick s env t code
  if image = expected then some x else none

def compared (s : Snapshot) (x : Choice) (image : Bytes) (file : Image) :=
  x.contract.artifact = s.root ++ "/" ++ file.path ∧ ArgumentHash.hex image = file.hex

def compare (s : Snapshot) (env : String) (t : Ticket) (code : Code) (file : Image) :=
  (pick s env t code).any fun (x,image) => decide
    (x.contract.artifact = s.root ++ "/" ++ file.path ∧ ArgumentHash.hex image = file.hex)

variable {s : Snapshot} {env : String} {t : Ticket} {code : Code} {x : Choice}
  {image expected : Bytes} {file : Image} {c : Context} {d : Delivery c}

structure Selection (s : Snapshot) (env : String) (t : Ticket) (code : Code)
    (x : Choice) (image : Bytes) : Prop where
  chosen : Local s.deployments s.contracts ⟨env,t.address,code⟩ x
  contract : x.record.key = t.contract
  loaded : s.read x.contract.artifact = some image
  digest : literal image = code.codeHash

theorem picked : pick s env t code = some (x,image) ↔ Selection s env t code x image := by
  constructor
  · intro ok
    obtain ⟨y,found,rest⟩ := Option.bind_eq_some_iff.mp ok
    split at rest
    · rename_i same
      obtain ⟨bs,read,checked⟩ := Option.bind_eq_some_iff.mp rest
      split at checked
      · rename_i hash
        cases checked
        exact ⟨DeploymentIntent.selected.mp found,same,read,hash⟩
      cases checked
    cases rest
  · intro h
    simp only [pick,DeploymentIntent.selected.mpr h.chosen,h.contract,h.loaded,h.digest,
      Option.bind_eq_bind,Option.bind_some,ite_true]

theorem reviewed : review s env t code expected = some x ↔ Selection s env t code x expected := by
  constructor
  · intro ok
    obtain ⟨⟨y,bs⟩,found,yes⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at yes
    split at yes
    · rename_i same
      cases yes
      subst expected
      exact picked.mp found
    contradiction
  · intro ok
    simp [review,picked.mpr ok]

theorem Selection.unique {y : Choice} {u : Ticket} {other : Code} {name : String}
    (one : Selection s env t code x image) (two : Selection s name u other y expected)
    (atAddress : t.address = u.address) :
    env = name ∧ code = other ∧ t.contract = u.contract ∧ x = y ∧ image = expected := by
  obtain ⟨a,b,rfl⟩ := DeploymentIntent.pinned one.chosen two.chosen atAddress
  exact ⟨a,b,one.contract.symm.trans two.contract,rfl,Option.some.inj (one.loaded.symm.trans two.loaded)⟩

theorem Selection.comparison (ok : Selection s env t code x image) :
    compare s env t code file = true ↔ compared s x image file := by
  simp only [compare,picked.mpr ok,Option.any_some,decide_eq_true_eq,compared]

theorem Selection.exact (ok : Selection s env t code x image) :
    review s env t code expected = some x ↔ image = expected := by
  rw [reviewed]
  exact ⟨fun h => (ok.unique h rfl).2.2.2.2,fun h => h ▸ ok⟩

theorem sameBytes {s' : Snapshot} {y : Choice}
    (one : compared s x image file) (two : compared s' y expected file) : image = expected :=
  ArgumentHash.hex_injective (one.2.trans two.2.symm)

/-- The caller supplies the observed verdict and the file read for
    successful verifications. No agreement with the record is assumed. -/
def capture (s : Snapshot) (d : Delivery c) : Prop :=
  ∃ helper fileCode, DeploymentIntent.Source s.deployments s.contracts d helper fileCode ∧
    ∀ path, helper path = true → ∃ bs, s.read path = some bs ∧ fileCode path = literal bs

def aligned (s : Snapshot) (users : Directory) (t : Ticket) : Prop :=
  ∀ r ∈ s.deployments, r.address = t.address → (users t.key).resolve t.address = some r.key

structure Match (s : Snapshot) (d : Delivery c) (t : Ticket) (x : Choice) (image : Bytes) : Prop where
  picked : pick s d.prep.raw.scope.requestedEnv t d.prep.stable.code = some (x,image)
  request : t.request = d.sent.req
  address : t.address = d.prep.stable.target.address
  method : t.method = d.prep.stable.target.entrypoint
  target : x.record.address = t.address
  name : x.contract.name = t.contract
  code : x.record.code.codeHash = literal image
  abi : x.record.code.abiHash = d.prep.stable.code.abiHash
  native : d.exchange.artifact = literal image
  simulation : ∀ r ∈ d.prep.replies, r.target = d.prep.target ∧ r.code = x.record.code

variable {p : Population} {j k n : Nat} {req : Accepted} {users : Directory} {network : Bytes}

theorem matched {d : Delivery (p.context j)}
    (valid : Valid network users AssetSignatures.all t) (same : t.request = req.val)
    (sig : WriterKey.Signed (p := p) users t.key req (WriterBody.input t) j d)
    (codec : p.fields j = BodyCodec.decode) (source : capture s d) (directory : aligned s users t) :
    ∃ x image, Match s d t x image := by
  obtain ⟨helper,fileCode,src,read⟩ := source
  obtain ⟨x,chosen,yes,hash,_,_,sims,_⟩ := DeploymentIntent.delivered src
  obtain ⟨bs,loaded,fileEq⟩ := read _ yes
  obtain ⟨_,bound,_⟩ := sig.messages
  have submitted := same.trans sig.request
  have fields : t.fields = (p.context j).fields d.sent.req.body := by
    rw [AssetIntent.Ticket.fields,submitted,← codec]; rfl
  have addr := Option.some.inj (valid.address.symm.trans
    ((congrFun fields "contract_address").trans bound.address))
  have method := Option.some.inj (valid.entry.symm.trans
    ((congrFun fields "entrypoint").trans bound.entry))
  have target : d.prep.target.address = t.address :=
    (congrArg CallBudget.Target.address bound.budget.1).symm.trans addr.symm
  have record : x.record.address = t.address := chosen.address.2.trans target
  have contract := Option.some.inj ((directory _ chosen.address.1 record).symm.trans valid.resolver)
  have code : x.record.code = d.prep.stable.code := chosen.code
  have dig : x.record.code.codeHash = literal bs := hash.symm.trans fileEq
  have localTicket : Local s.deployments s.contracts
      ⟨d.prep.raw.scope.requestedEnv,t.address,d.prep.stable.code⟩ x := by
    rw [← target]; exact chosen
  have input : Selection s d.prep.raw.scope.requestedEnv t d.prep.stable.code x bs :=
    ⟨localTicket,contract,loaded,dig.symm.trans (congrArg CallBudget.Code.codeHash code)⟩
  exact ⟨x,bs,picked.mpr input,submitted,addr,method,record,chosen.name.trans contract,dig,
    congrArg CallBudget.Code.abiHash code,
    bound.evidence.intent.1.symm.trans (src.copied.trans input.digest.symm),sims⟩

theorem Match.selection (ok : Match s d t x image) :
    Selection s d.prep.raw.scope.requestedEnv t d.prep.stable.code x image :=
  WriterArtifact.picked.mp ok.picked

variable {input : Inputs n} {ops : List (Ledger.Op n)} {r : AssetPath.Rule}

theorem approval {book : List (AssetPermit.Approval n)} {a : AssetPermit.Approval n}
    {q : CanonicalRequest.Request}
    (proof : SourceValidity.Result input k q ops t r)
    (issued : AssetPermit.Issued input.network input.users AssetSignatures.all
      input.resolve book k q ops a) :
    a.ticket = t ∧ ∀ b ∈ book, b.ticket.key = k → b.ticket.request = q → b = a :=
  ⟨proof.unique _ issued.valid issued.record.2.1 issued.record.2.2,fun _ => issued.unique⟩

theorem released {d : Delivery (p.context j)}
    (proof : SourceValidity.Parsed input k req.val ops t r)
    (release : SharedSafety.Released p k req j d) (codec : p.fields j = BodyCodec.decode)
    (source : capture s d) (directory : aligned s input.users t) :
    WriterKey.Signed (p := p) input.users k req (WriterBody.input t) j d ∧
      ∃ x image, Match s d t x image := by
  have eq := proof.restored
  obtain ⟨key,request,_⟩ := SourceDirectory.recovered eq
  obtain ⟨f,read,rest⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp rest
  have fields : WriterBody.decode input.users k req.val.body = some (WriterBody.input t) := by
    cases result
    exact read
  have sign := WriterKey.signedBy fields release codec
  exact ⟨sign,matched proof.valid request (by rw [key]; exact sign) codec source directory⟩

/-- With typed argument evidence, the transaction comparison covers
    the very same file, arguments, target and both transaction payloads. -/
theorem Match.transaction {chain : UInt16} {profile : IdSyntax.Profile}
    {ρ : AssetInstruction.Resolution n} {b : AssetBinding.Binding} {op : Ledger.Op n}
    {vs : AssetValues.Values}
    (ok : Match s d t x image) (valid : Valid network users AssetSignatures.all t)
    (bound : ArgumentOperands.Bound d ρ t vs b op)
    (yes : PayloadBinding.inspect profile chain d t image = true) :
    ∃ args fee, PayloadBinding.Linked profile chain d t vs image args fee ∧
      CallBinding.inspect profile chain d t image
        (CallFrame.executable (CallBinding.make t image args)) = true ∧
      CallDisclosure.payload profile chain t.signature.params
        (CallFrame.executable (CallBinding.make t image args)) = some (ArgumentObject.bytes t.args) := by
  have cert := CallBinding.establish valid bound.verified
    (MixedBinding.establish chain valid.declared bound) ok.address ok.method
  obtain ⟨args,fee,link⟩ := (PayloadBinding.exact cert).mp yes
  exact ⟨args,fee,link,(CallBinding.exact cert).mpr ⟨_,link.approved⟩,
    CallDisclosure.recovered bound link.approved⟩

/-- A bare executable comparison cannot distinguish two in-range files
    with the same marked digest. The extra literal test in review can. -/
theorem digestOnly {chain : UInt16} {profile : IdSyntax.Profile} {raw : Bytes}
    (fit : image.length ≤ CallBinding.maximum) (other : expected.length ≤ CallBinding.maximum)
    (hash : literal image = literal expected) :
    CallBinding.inspect profile chain d t image raw =
      CallBinding.inspect profile chain d t expected raw := by
  apply Bool.eq_iff_iff.mpr
  simp only [CallBinding.inspect,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq,fit,other,hash]
  apply and_congr_right
  intro _
  apply exists_congr
  intro args
  apply and_congr_right
  intro _
  have same : CallBinding.make t image args = CallBinding.make t expected args := by
    rw [CallBinding.make,CallBinding.make,CallArtifact.same.mp hash]
  rw [same]

theorem Selection.different (ok : Selection s env t code x image) (ne : image ≠ expected) :
    review s env t code expected = none := by
  simp [review,picked.mpr ok,ne]

end SoraSwap.WriterArtifact
