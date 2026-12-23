/- SPDX-License-Identifier: Apache-2.0 -/
import C10BridgeRetirement
import SoraSwap.BridgeGuest

/-! Specialize the monitored control-flow proof to the current C10 image.
The ranges are only witnesses. The kernel checks closure at every word,
including continuation addresses and both arms of all unmonitored tests. -/
namespace BridgePath
open SoraSwap
open BridgeControl (monitor NoPayment)
open CodeC10ByteTrace (Trail beginAt)
open CodeC10ControlStep (Bank)
open CodeC10Chain (Location)
open BridgePosted (Route)
set_option Elab.async false
set_option maxRecDepth 32768

def bridge : CodeC10Policy.Loaded := ⟨raw12,roots12,certified12⟩
def root : CodeC10Image.Root := ⟨"finalize_inbound",6464,3⟩

def span (lo hi : Nat) : Nat := (1 <<< hi) - (1 <<< lo)
def region :=
  span 83 89 + span 391 446 + span 646 780 + span 1083 1256 +
  span 1616 1823 + span 1832 1890 + span 3734 3797 + span 3880 3949 + span 4075 4144

theorem member : bridge ∈ compiled ∧ root ∈ bridge.directory :=
  ⟨List.mem_of_getElem? (i := 12) rfl,List.mem_of_getElem? (i := 13) rfl⟩

set_option maxHeartbeats 30000000 in
theorem closed : BridgeControl.check raw12 region = true := by decide +kernel

theorem located {entry : AssetAccess.Entry} {g : CodeC10Policy.Loaded} {r : CodeC10Image.Root}
    (site : Location compiled entry g r) (name : entry.name = Route.finalize.name) :
    g = bridge ∧ r = root :=
  CodeC10Chain.identify deliveredWrites.chain site ⟨member.1,member.2,name⟩

theorem monitored {entry : AssetAccess.Entry} {g : CodeC10Policy.Loaded} {r : CodeC10Image.Root}
    {bs : List Bank} {last : Trail}
    (site : Location compiled entry g r) (name : entry.name = Route.finalize.name)
    (pass : monitor g.file (beginAt g.file r) bs = some last) :
    NoPayment g.file r bs last := by
  obtain ⟨rfl,rfl⟩ := located site name
  exact BridgeControl.noPayment closed certified12 member.2 rfl pass

def QuietInvocation (j : CodeC10GuestCalls.Invocation) :=
  ∀ n s, BridgeGuest.enter j.ctx j.root j.regs j.mem n = some s →
    CodeC10Guest.execute j.ctx j.root j.regs j.mem n = some s ∧
      ∀ i ≤ n, ∃ u, CodeC10Guest.execute j.ctx j.root j.regs j.mem i = some u ∧
        BridgeGuest.Quiet j.ctx u

theorem guest {j : CodeC10GuestCalls.Invocation}
    (origin : CodeC10GuestCalls.Origin compiled bundle j)
    (name : j.source.name = Route.finalize.name) : QuietInvocation j := by
  obtain ⟨file,entry⟩ := located origin.location name
  change j.ctx.image = bridge at file
  have member' : j.root ∈ j.ctx.image.directory := origin.location.root
  have image : BridgeControl.check j.ctx.image.file region = true := by
    rw [file]; exact closed
  have pc : j.root.address / 4 = 1616 := by rw [entry]; rfl
  exact fun _ _ pass => BridgeGuest.allSteps image member' pc pass

open BridgeRetirement (Book Permit Item Trace)
open BridgePosted (Manager)
open CodeC10ArgumentBrowser (Seed Bound prepare)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open NoritoChecksum (Bytes)
variable {n : Nat} {users : MultiSigner.Directory} {k : Nat}
  {m : Manager n} {r : Resolution n} {t : Ticket} {p : Permit n}
  {x : Item n} {s u : Book n} {ps : List (Permit n)} {xs : List (Item n)}
  {xor : Ledger.Asset} {network : Bytes}

theorem retirement {ctx : SignedCalls.Context} {a : IdSyntax.Profile} {chain : UInt16}
    {d : BrowserSubmission.Delivery ctx} {seed : Seed} {vs : AssetValues.Values} {payload : Bytes}
    (h : Trace m.registry xor s ps xs u) (member : (p,x) ∈ ps.zip xs)
    (input : BridgeAdmission.read m r users k t x.paid x.auth = some x)
    (entry : seed.source ∈ bundle)
    (site : Location compiled seed.source seed.ctx.image seed.root)
    (fresh : seed.cursor = CodeC10ArgumentHeap.fresh)
    (valid : AssetIntent.Valid network users AssetSignatures.all t)
    (typed : AssetValues.decode t.args t.signature.params = some vs)
    (restored : WriterBody.restore users k d.sent.req = some t)
    (approved : CodeC10ArgumentSelection.authorize a chain users k seed d = some payload) :
    BridgeAdmission.Fields m r users k t p ∧ p.authority = m.controls.proofAuthority ∧
    Settlement.operation m.registry x.call = none ∧
    ∃ j, prepare a chain users k d seed = some j ∧ CodeC10GuestCalls.Origin compiled bundle j ∧
      Bound a chain d t vs seed j ∧ QuietInvocation j := by
  obtain ⟨fields,authorized,idle,j,start,origin,bound,name,_⟩ :=
    BridgeAdmission.admitted h member input entry site fresh valid typed restored approved
  exact ⟨fields,authorized,idle,j,start,origin,bound,guest origin name⟩

-- Exercise each branch with a single-word execution, separately from
-- the unbounded path proof. Removing a required continuation must fail.
def branch (i value : Nat) :=
  let t : Trail := ⟨⟨CodeC10BytePC.address raw12 i,[]⟩,[],none⟩
  (monitor raw12 t [fun _ => BitVec.ofNat 64 value]).map
    fun last => CodeC10ByteTrace.position raw12 last.frame.pc

set_option maxHeartbeats 1000000 in
theorem decisions :
    branch 1772 1 = some 1773 ∧ branch 1772 0 = none ∧
    branch 1822 0 = some 1832 ∧ branch 1822 1 = none ∧
    BridgeControl.checkAt (CodeC10Image.text raw12) (region - (1 <<< 1832)) 1822 = false ∧
    CodeC10Control.instruction (CodeC10Image.text raw12) 1902 = .host 0x22 ∧
    CodeC10Control.instruction (CodeC10Image.text raw12) 3079 = .host 0x2c := by
  decide +kernel

end BridgePath

open Lean in
run_elab do
  for name in #[
      `BridgePath.member,
      `BridgePath.closed,
      `BridgePath.located,
      `BridgePath.monitored,
      `BridgePath.guest,
      `BridgePath.retirement,
      `BridgePath.decisions] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
