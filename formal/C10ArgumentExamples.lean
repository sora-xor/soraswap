/- SPDX-License-Identifier: Apache-2.0 -/
import C10GuestExamples
import SoraSwap.CodeC10ArgumentCatalog
import SoraSwap.IdentifierSamples

/-! A V1 record for the compiled cover reserve writer. The host uses the
guest read port to check the amount at both comparison and publication.
The service replies, account mapping and initial ledger are synthetic. -/
namespace GuestArguments
open SoraSwap
open CodeC10GuestCalls (Invocation)
open CodeC10ArgumentBrowser (Seed launch)
open GuestWrite (onlyTransfer paymentCheck matchesPayment)
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def params : List AssetABI.Param := [⟨"amount",.quantity⟩]

def record (q : Int) := EntryRecord.record (EntrySchema.hash params)
  [NumericFrame.envelope ⟨.quantity,q,28⟩]

def readAmount (port : CodeC10MemoryPort.ReadPort) (base : Nat) := do
  let raw ← (List.range 85).mapM fun i => port (base+i)
  let x ← NumericFrame.parse (raw.map fun b => ⟨b⟩)
  return NumericScalar.value x

def answers : CodeC10GuestISA.Host := fun n id b port => do
  if n = 0 ∨ n = 12 then
    guard (readAmount port (b 10).toNat = some (.quantity 25))
  GuestWrite.answers true n id b port

-- Exhaust INPUT so that the record spills to the HEAP address used by
-- the service fixture. The image directory supplies the output width.
def seed : Seed :=
  ⟨(GuestWrite.funding true).source,{GuestWrite.context true with host := answers},
    GuestWrite.root,127,⟨0x130040,0x210000⟩,fun _ => 0,fun _ => 0xa5⟩

def loaded (q : Int) := launch seed (some (record q))

def fixture : Invocation := (loaded 25).get (by decide +kernel)

theorem launched : loaded 25 = some fixture := (Option.some_get _).symm

theorem restored :
    CodeC10ArgumentRecord.restore IdentifierSamples.profile 369 params fixture.regs fixture.mem =
      some [("amount",.quantity 25)] := by decide +kernel

theorem exact : GuestWrite.Exact fixture :=
  GuestWrite.exactTransfer fixture
    ⟨List.mem_of_getElem? (i := 62) rfl,
      List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 10) rfl,rfl⟩
    (by decide +kernel)

theorem settlement : GuestWrite.settlement fixture :=
  GuestWrite.paid fixture (GuestWrite.identified (paymentCheck fixture) (by decide +kernel))

-- A different valid quantity reaches an invocation but fails the port check.
theorem altered :
    (loaded 24).isSome ∧ ((loaded 24).bind Invocation.calls).isNone := by decide +kernel

theorem registered : ⟨"cover.policy_manager.fund_reserve",params⟩ ∈ AssetSignatures.all := by
  decide +kernel

theorem canonical :
    MixedRecord.verify IdentifierSamples.profile 369 params (record 25) =
      some [("amount",.quantity 25)] := by decide +kernel

-- Exercise the two framing layers with synthetic public fields. This
-- parser fixture has no signature or authority and makes no fee claim.
def call : CallFrame.Call :=
  ⟨"cover-fixture",List.replicate 32 1,"fund_reserve",some (record 25)⟩

def payload := CallPayload.bare
  ⟨List.replicate 32 1,List.replicate 50 0,1,CallFrame.executable call,100,[],[]⟩

theorem parsed : CodeC10ArgumentBrowser.unpack payload = some call := by decide +kernel

theorem retry :
    let agree := CodeC10ArgumentSelection.agree
    agree [some payload,some payload] = some payload ∧
    agree [some payload,none] = none ∧ agree [some payload,some (payload ++ [0])] = none ∧
    CodeC10ArgumentBrowser.unpack (payload ++ [0]) = none := by decide +kernel

theorem fromPayload :
    ((CodeC10ArgumentBrowser.unpack payload).bind fun x => launch seed x.arguments) =
      some fixture := by
  rw [parsed]
  exact launched

end GuestArguments

