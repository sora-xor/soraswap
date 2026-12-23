/- SPDX-License-Identifier: Apache-2.0 -/
import C10BridgeControl
import SoraSwap.BridgeDisclosure
import SoraSwap.IdentifierSamples
import SoraSwap.BridgeReview

/-! Use the paid item, signed recipient, route registry, guest comparison
inputs and disclosure policy for one and the same selected delivery.
This is a conditional offline result. A governed native binding, authentic
storage observations and a complete capture remain external requirements. -/
namespace BridgeComparisonPath
open SoraSwap
open BridgePath (bridge root region)
open BridgeRetirement (Book Permit Item Trace)
open BridgePosted (Manager Route)
open CodeC10ArgumentBrowser (Seed Bound prepare)
open CodeC10GuestCalls (Invocation Origin)
open BridgeDisclosure (ProtectedDelivery)
open BridgeExecution (Supplied)
open BridgeIsolation (Independent)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open NoritoChecksum (Bytes)
open SignerTimeline (Population Event)

set_option Elab.async false
set_option maxRecDepth 32768

set_option maxHeartbeats 30000000 in
theorem image : BridgeExecution.Image raw12 region :=
  ⟨BridgePath.closed,by decide +kernel,by decide +kernel⟩

variable {n : Nat} {users : MultiSigner.Directory} {k : Nat} {j : Invocation}
  {m : Manager n} {r : Resolution n} {t : Ticket} {p : Permit n} {x : Item n}
  {s u : Book n} {ps : List (Permit n)} {xs : List (Item n)}
  {xor : Ledger.Asset} {network : Bytes} {a : IdSyntax.Profile}
  {out : CodeC10Region.Store} {encode : Fin n → Bytes}

/-- Read the domain and the vault at the registry key of the actual
call. The recipient comes from the third signed argument. -/
def review (a : IdSyntax.Profile) (m : Manager n) (x : Item n)
    (encode : Fin n → Bytes) (j : Invocation) :=
  let key := m.registry.key x.call.route
  BridgeReview.review a j (m.registry.homeDomain key) (encode (m.registry.vault key))

theorem sameInputs {ctx : SignedCalls.Context} {chain : UInt16}
    {d : BrowserSubmission.Delivery ctx} {seed : Seed} {vs : AssetValues.Values}
    (fields : BridgeAdmission.Fields m r users k t p)
    (assigned : BridgeRetirement.assigned m.registry xor p x = true)
    (bound : Bound a chain d t vs seed j)
    (directory : BridgeRecipient.Directory a chain r encode) (linked : review a m x encode j = some out) :
    BridgeRecipient.Signed a chain t r p.vault j ∧
    j.done = some out ∧ Supplied j a 0 (encode p.vault) (encode p.vault) := by
  obtain ⟨_,_,_,_,key,_,home,vault,_⟩ := BridgeRetirement.assigned_iff.mp assigned
  have signed := BridgeRecipient.signed fields.signature fields.recipient bound
  unfold review at linked
  dsimp only at linked
  rw [← key,home,← vault] at linked
  obtain ⟨done,kept⟩ := BridgeReview.accepted.mp linked
  exact ⟨signed,done,BridgeRecipient.supplied directory signed kept⟩

theorem execution {bs : Bytes}
    (origin : Origin compiled bundle j) (name : j.source.name = Route.finalize.name)
    (args : Supplied j a 0 bs bs) (done : j.done = some out) :
    Independent j out := by
  obtain ⟨file,entry⟩ := BridgePath.located origin.location name
  have valid : BridgeExecution.Image j.image.file region := by rw [file]; exact image
  have pc : j.root.address / 4 = 1616 := by rw [entry]; rfl
  exact BridgeIsolation.independent valid origin.location.root pc args done

/-- The selected browser event determines both the request used for
initialization and the position of the guest result in the disclosure
screen. The private result includes both attestations and all prefixes. -/
theorem retirement {pop : Population} {chain : UInt16} {d : BrowserSubmission.Delivery (pop.context k)}
    {seed : Seed} {vs : AssetValues.Values} {payload : Bytes} {policy : SettlementPrivacy.Policy}
    {ins : PrincipalAudit.Inputs pop} {before after : List (Event pop)}
    (h : Trace m.registry xor s ps xs u) (member : (p,x) ∈ ps.zip xs)
    (input : BridgeAdmission.read m r users k t x.paid x.auth = some x)
    (entry : seed.source ∈ bundle)
    (site : CodeC10Chain.Location compiled seed.source seed.ctx.image seed.root)
    (fresh : seed.cursor = CodeC10ArgumentHeap.fresh)
    (valid : AssetIntent.Valid network users AssetSignatures.all t)
    (typed : AssetValues.decode t.args t.signature.params = some vs)
    (restored : WriterBody.restore users k d.sent.req = some t)
    (approved : CodeC10ArgumentSelection.authorize a chain users k seed d = some payload)
    (prepared : prepare a chain users k d seed = some j)
    (directory : BridgeRecipient.Directory a chain r encode)
    (linked : review a m x encode j = some out)
    (screen : BridgeDisclosure.check policy ins before k d out after = true) :
    BridgeAdmission.Fields m r users k t p ∧ p.authority = m.controls.proofAuthority ∧
    Settlement.operation m.registry x.call = none ∧ Origin compiled bundle j ∧
    Bound a chain d t vs seed j ∧ BridgeRecipient.Signed a chain t r p.vault j ∧ Independent j out ∧
    ProtectedDelivery policy ins before k d out after := by
  obtain ⟨fields,authorized,idle,j',start,origin,bound,name,_⟩ :=
    BridgeAdmission.admitted h member input entry site fresh valid typed restored approved
  cases Option.some.inj (prepared.symm.trans start)
  obtain ⟨signed,done,args⟩ := sameInputs fields (h.authorities _ member).1 bound directory linked
  exact ⟨fields,authorized,idle,origin,bound,signed,execution origin name args done,
    BridgeDisclosure.checked screen⟩

-- These are local executions of the comparison sequences in the real
-- image, with synthetic memory and a reference host. No credentials.
open CodeC10ArgumentHeap (copy)
open CodeC10WordMemory (store applyStore)
open CodeC10ByteTrace (position)
open IdentifierSamples (profile)

def exampleHost : CodeC10Guest.Context :=
  ⟨bridge,16384,fun _ => BridgeOperands.reference profile⟩

def account (octet : UInt8) :=
  IdentifierFrame.envelope (.account ([4,1] ++ List.replicate 48 octet))

def exampleState (pc : Nat) (domain : Int) (vault : UInt8) : CodeC10Guest.State :=
  let stack := store 0x30ffa0 0x110000
  let frame : CodeC10FrameAccess.Frame :=
    ⟨⟨0x30ff00,0x310000⟩,⟨0x100000,0x100020⟩,⟨0x200000,0x200008⟩,1⟩
  let m := copy (fun _ => 0) (BridgeOperands.zeroWord raw12).toNat (BridgeOperands.literal raw12)
  let m := copy m 0x110000 (NumericFrame.envelope ⟨.integer,domain,0⟩)
  let m := copy (copy m 0x120000 (account 17)) 0x130000 (account vault)
  let m := applyStore m (store 0x100010 0x120000)
  let regs : CodeC10ControlStep.Bank := fun
    | 31 => 0x30ff00
    | 10 => 0x100000
    | 9 => 0x120000
    | 5 => 0x130000
    | _ => 0
  ⟨⟨⟨CodeC10BytePC.address raw12 pc,[]⟩,[],none⟩,regs,
    ⟨[⟨frame,[stack]⟩],applyStore m stack⟩,0⟩

def decision (pc count : Nat) (domain : Int) (vault : UInt8) :=
  (CodeC10Guest.run exampleHost count (exampleState pc domain vault)).map
    fun s => (position raw12 s.trail.frame.pc,s.ordinal)

set_option maxHeartbeats 30000000 in
theorem examples :
    decision 1768 5 0 17 = some (1773,1) ∧
    decision 1768 5 1 17 = some (1890,1) ∧
    decision 1814 9 0 17 = some (1832,3) ∧
    decision 1814 9 0 18 = some (1823,3) := by decide +kernel

-- Use the guest's original replies except for the deliberate test
-- mutations. The two corruptions still return the correct Boolean.
def probe (pc count : Nat) (domain : Int) (vault : UInt8)
    (overrideReply : Option CodeC10GuestISA.Reply) :=
  let s := exampleState pc domain vault
  let c := {exampleHost with host := fun n id b port =>
    if id = 0x5f ∧ overrideReply.isSome then overrideReply else exampleHost.host n id b port}
  let j : Invocation := ⟨⟨Route.finalize.name,true,.assetOps,.none⟩,c,root,s.regs,s.space.mem,count⟩
  (BridgeReview.scan profile j 0 (account 17) count s).map fun last =>
    position raw12 last.trail.frame.pc

set_option maxHeartbeats 30000000 in
theorem checks :
    probe 1768 5 0 17 none = some 1773 ∧ probe 1768 5 1 17 none = none ∧
    probe 1814 9 0 17 none = some 1832 ∧ probe 1814 9 0 18 none = none ∧
    probe 1814 9 0 17 (some ⟨[(10,1),(5,0)],[]⟩) = none ∧
    probe 1814 9 0 17 (some ⟨[(10,1)],[store 0x120000 0]⟩) = none := by
  decide +kernel

end BridgeComparisonPath

open Lean in
run_elab do
  for name in #[
      `BridgeComparisonPath.image,
      `BridgeComparisonPath.sameInputs,
      `BridgeComparisonPath.execution,
      `BridgeComparisonPath.retirement,
      `BridgeComparisonPath.examples,
      `BridgeComparisonPath.checks] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
