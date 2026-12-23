/- SPDX-License-Identifier: Apache-2.0 -/
import C10Authority
import SoraSwap.BridgeVaultExample
import SoraSwap.BridgePostedExamples

/-! Bind each selected retirement to the local signed ticket and the
first C10 frame. The native observation and the issuing authority
for the ordered permits must still be authenticated independently. -/
namespace BridgeAdmission
open SoraSwap
open BridgeRetirement (Book Permit Item Trace)
open BridgePosted (Manager Route)
open CodeC10ArgumentBrowser (Seed Bound prepare)
open BridgeClaims (Payout units)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open NoritoChecksum (Bytes)
set_option Elab.async false
variable {n : Nat} {users : MultiSigner.Directory} {k : Nat}
  {m : Manager n} {r : Resolution n} {t : Ticket} {p : Permit n}
  {x : Item n} {s u : Book n} {ps : List (Permit n)} {xs : List (Item n)}
  {xor : Ledger.Asset} {network : Bytes}

def read (m : Manager n) (r : Resolution n) (users : MultiSigner.Directory) (k : Nat)
    (t : Ticket) (paid : Payout) (auth : Ledger.Admit n) : Option (Item n) := do
  if t.key == k && t.address == m.address && t.contract == "bridge.sccp_bridge" &&
      t.method == "finalize_inbound" && !m.listing && m.assetOps t then
    let actor ← r.account (users k).account
    let .relay call ← BridgePosted.read m r t actor .finalize | none
    some ⟨paid,call,m.controls,auth⟩
  else none

structure Fields (m : Manager n) (r : Resolution n) (users : MultiSigner.Directory)
    (k : Nat) (t : Ticket) (p : Permit n) : Prop where
  signer : t.key = k
  target : t.address = m.address ∧ t.contract = "bridge.sccp_bridge" ∧ t.method = "finalize_inbound"
  allowed : m.listing = false ∧ m.assetOps t = true
  signature : t.signature = Route.finalize.signature
  actor : r.account (users k).account = some p.authority
  route : BridgePosted.Name m t "route" p.route
  message : BridgePosted.Name m t "message_id" p.message
  recipient : BridgePosted.account r t "recipient" = some p.vault
  amount : t.args.lookup "amount" = some (AssetNumber.magnitude (units p.payout))

theorem decoded (valid : AssetIntent.Valid network users AssetSignatures.all t)
    (input : read m r users k t x.paid x.auth = some x)
    (matchCall : BridgeRetirement.assigned m.registry xor p x = true) :
    Fields m r users k t p ∧ x.controls = m.controls := by
  unfold read at input
  split at input
  · rename_i ok
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨⟨⟨key,address⟩,contract⟩,method⟩,listing⟩,rights⟩ := ok
    obtain ⟨actor,who,rest⟩ := Option.bind_eq_some_iff.mp input
    obtain ⟨action,hit,result⟩ := Option.bind_eq_some_iff.mp rest
    cases action with
    | register => contradiction
    | relay call =>
      have eq : (⟨x.paid,call,m.controls,x.auth⟩ : Item n) = x := Option.some.inj result
      have same := congrArg Item.call eq
      change call = x.call at same
      rw [same] at hit
      obtain ⟨paid,_,id,path,_,_,_,_,amt,dir⟩ := BridgeRetirement.assigned_iff.mp matchCall
      have sig := BridgePosted.signature (r := .finalize) valid.declared
        (by rw [valid.name,AssetIntent.Ticket.root,contract,method]; rfl)
      have desc : x.call = ⟨p.route,p.message,units p.payout,.receive p.authority p.vault⟩ := by
        rw [path,id,paid,← amt,← dir]
      rw [desc] at hit
      obtain ⟨route,message,recipient,amount,authority⟩ := BridgePosted.fields hit
      refine ⟨⟨key,⟨address,contract,method⟩,⟨listing,rights⟩,sig,?_,route,message,recipient,amount⟩,
        (congrArg Item.controls eq).symm⟩
      rw [authority,who]
  · contradiction

theorem admitted {ctx : SignedCalls.Context} {a : IdSyntax.Profile} {chain : UInt16}
    {d : BrowserSubmission.Delivery ctx} {seed : Seed} {vs : AssetValues.Values} {payload : Bytes}
    (h : Trace m.registry xor s ps xs u) (member : (p,x) ∈ ps.zip xs)
    (input : read m r users k t x.paid x.auth = some x)
    (entry : seed.source ∈ bundle)
    (located : CodeC10Chain.Location compiled seed.source seed.ctx.image seed.root)
    (fresh : seed.cursor = CodeC10ArgumentHeap.fresh)
    (valid : AssetIntent.Valid network users AssetSignatures.all t)
    (typed : AssetValues.decode t.args t.signature.params = some vs)
    (restored : WriterBody.restore users k d.sent.req = some t)
    (approved : CodeC10ArgumentSelection.authorize a chain users k seed d = some payload) :
    Fields m r users k t p ∧ p.authority = m.controls.proofAuthority ∧
    Settlement.operation m.registry x.call = none ∧
    ∃ j, prepare a chain users k d seed = some j ∧ CodeC10GuestCalls.Origin compiled bundle j ∧
      Bound a chain d t vs seed j ∧ j.source.name = Route.finalize.name ∧
      j.root.method = "finalize_inbound" := by
  obtain ⟨matched,authority,empty⟩ := h.authorities _ member
  obtain ⟨fields,controls⟩ := decoded valid input matched
  obtain ⟨j,start,origin,bound⟩ := writerAdmission entry located fresh valid typed restored approved
  refine ⟨fields,authority.trans (congrArg Settlement.Controls.proofAuthority controls),empty,
    j,start,origin,bound,?_,bound.method.symm.trans fields.target.2.2⟩
  rw [← bound.root,← valid.name,fields.signature]
  rfl

-- A synthetic finalize_inbound ticket. One whole local unit is
-- 10^9 native quanta, or 10^28 units in the bridge's ledger.
open AssetPermitExamples (approve resolve)
open BridgePostedExamples (manager)
def sample : Payout := ⟨56,7,3,10^9,41,42,7,10^9⟩
def permit : Permit 3 := ⟨sample,4,1,0,1,0⟩

def ticket (recipient amount : String) : Ticket :=
  (approve "bridge.sccp_bridge" "finalize_inbound" Route.finalize.signature.params
    [("route","second"),("message_id","message"),("recipient",recipient),("amount",amount)] []).ticket

def exampleRead (recipient amount : String) :=
  (read manager resolve AssetPermitExamples.users 0 (ticket recipient amount) sample (fun _ _ => false)).any
    (BridgeRetirement.assigned manager.registry 10 permit)

set_option maxHeartbeats 4000000 in
theorem exampleInputs :
    exampleRead "vault" "1" = true ∧
    exampleRead "treasury" "1" = false ∧
    exampleRead "vault" "0.999999993" = false ∧
    exampleRead "vault" "1000000000" = false := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
set_option exponentiation.threshold 512 in
theorem sameRetirement :
    sample = BridgeVaultExample.payout ∧ permit = BridgeVaultExample.permit ∧
    manager.registry = BridgeVaultExample.registry ∧
    read manager resolve AssetPermitExamples.users 0 (ticket "vault" "1") sample
      (fun _ _ => false) = some BridgeVaultExample.item :=
  ⟨rfl,rfl,rfl,rfl⟩

end BridgeAdmission

open Lean in
run_elab do
  for name in #[
      `BridgeAdmission.decoded,
      `BridgeAdmission.admitted,
      `BridgeAdmission.exampleInputs,
      `BridgeAdmission.sameRetirement] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
