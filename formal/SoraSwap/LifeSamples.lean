/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.LifeReverse
import SoraSwap.LifeWallet
import SoraSwap.QuantityVectors
import SoraSwap.PurposeVectors
import SoraSwap.KeyedAssetChecks

/-! Nonempty synthetic lifecycle and accounting run. Reuse the native
registration seed and compact keys. Assemble the monetary effects here
to test positions, amounts and ordering. This is not a signed receipt. -/
namespace SoraSwap.LifeSamples
open StateRoot (Bytes Word)
open LifeRun (Row Context run)
open LifeClock (Seed Trace Capture)
open QuantityFact (Fact Change)
open QuantitySource (Entry)
open QuantityVectors (data network keys key token unit table)
open PurposeFrames (Instruction authorization)
open PurposeVectors (subject)
open Ledger (Op)
open KeyedImage (Extract)
open EventVectors (raw)

set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def header : Word := ⟨data "registration.header",by decide +kernel⟩
def identity := data "registration.entry"
def context : Context := ⟨network,header⟩
def pending := (List.range 258).map fun t => Seed.mk t none
def registration : Seed := ⟨258,some ⟨0,key⟩⟩
def trace : Trace := ⟨identity,pending ++ [registration]⟩
def clock : Capture := ⟨header,[trace]⟩

def zero := raw "04000000000400000000"
def two := raw "0501000000020400000000"
def five := raw "0501000000050400000000"
def seven := raw "0501000000070400000000"
def wallet := keys.wallet 0 0
def issue : Instruction := ⟨subject,.supply true wallet seven⟩
def back : Instruction := ⟨subject,.transfer .direct [⟨wallet,wallet,two⟩]⟩
def destroy : Instruction := ⟨subject,.supply false wallet two⟩
def record (j : Nat) (x : Instruction) (amount : Bytes) (change : Change Bytes) : Fact Bytes :=
  ⟨j,QuantityAuthority.grant (authorization x),key,token,amount,change⟩
def mint := record 0 issue seven (.mint ⟨wallet,zero,seven⟩ zero seven)
def transfer := record 1 back two (.transfer ⟨wallet,seven,five⟩ ⟨wallet,five,seven⟩)
def burn := record 2 destroy two (.burn ⟨wallet,seven,five⟩ seven five)
def effects := [mint,transfer,burn]
def entry : Entry :=
  ⟨0,identity,⟨[],[]⟩,some ⟨0,⟨0,[],[]⟩,[],effects⟩⟩

def ops : List (Op 2) :=
  [⟨0,.registerOnce⟩,⟨0,.mint 0 (7*unit)⟩,⟨0,.transfer 0 0 (2*unit)⟩,⟨0,.burn 0 (2*unit)⟩]
def call : MultiSigner.Call 2 :=
  ⟨⟨KeyedAssetChecks.entry,fun _ _ => true,ops⟩,some (0,KeyedAssetChecks.request 7)⟩
def policy : PurposePlan.Policy :=
  ⟨entry.route,entry.statement.map QuantitySource.Statement.roots,
    [issue,back,destroy],some header,[258]⟩
def rules : PurposePlan.Rules := fun _ _ => some policy

def empty : Extract := ⟨[],[]⟩
def tables : QuantityLifecycle.Tables := ⟨empty,table⟩
def opening : Ledger.State 2 := ⟨fun _ => .absent,fun _ => 0,fun _ _ => 0⟩
def endState := Ledger.commit call.inv.auth opening ops
def rows := (LifeBlock.columns keys [call] [entry] clock).flatten
def first : Row := ⟨0,identity,0,key,.birth 258⟩
def money (j : Nat) : Row := ⟨0,identity,j+1,key,.payment j token⟩

theorem steps :
    LifeBlock.check keys rules [call] [entry] clock = true ∧
    rows = [first,money 0,money 1,money 2] ∧
    LifeCodec.uuid key = true ∧ LifeCodec.token token = true ∧
    LifeRun.issue context first 258 = token ∧
    run context empty.image rows = true ∧ LifeInventory.finish context tables rows = true := by
  decide +kernel

theorem funds :
    PurposeGroup.check policy.instructions effects = true ∧
    QuantityTape.check network keys tables policy.authorities.plan entry call.inv.auth opening ops =
      true ∧
    endState.balance 0 0 = 5*unit ∧ endState.supply 0 = 5*unit ∧ endState.policy 0 = .closed ∧
    LifeWallet.legs transfer = [wallet,wallet] := by decide +kernel

end SoraSwap.LifeSamples
