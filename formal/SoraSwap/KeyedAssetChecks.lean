/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.KeyedJournal
import SoraSwap.KeyedWorldChecks

/-! Generated from scripts/keyed_asset_vectors.rs using public synthetic
inputs. These are canonical balance and definition bytes, independent
of the private proofs and any network. -/
namespace SoraSwap.KeyedAssetChecks
open KeyedAssets (Registry Tables agrees outside balanceKeys supplyKeys)
open StateRoot (Bytes)
open Ledger (Op State)
open KeyedQuantity (quantity)

set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

def raw (s : String) := (SigningKeys.Projection.decode s.toList).getD []

def vectors : List (String × Nat) := [
  ("04000000000400000000",0*10^28),
  ("0501000000010400000000",1*10^28),
  ("0501000000070400000000",7*10^28),
  ("0501000000050400000000",5*10^28),
  ("05010000007f0400000000",127*10^28),
  ("060200000080000400000000",128*10^28),
  ("05010000007d0402000000",125*10^26),
  ("05010000007d0402000000",125*10^26),
  ("0501000000010402000000",1*10^26),
  ("050100000001041c000000",1*10^0),
  ("0d090000000000000000000080000400000000",9223372036854775808*10^28),
  ("0d090000000000000000000000010400000000",18446744073709551616*10^28),
  ("4440000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f0400000000",6703903964971298549787012499102923063739682910296196688861780721860882015036773488400937149083451713845015929093243025426876941405973284973216824503042047*10^28)]

def id := raw "0122012201220122012201220142012201820122012201220122012201220122"
def blank := raw "2001220122012201220122012201420122018201220122012201220122012201220706766563746f7201000100010004000000000100080000000000000000040000000001003a32000000000000000401de214924ac6557115d4ef1c864d1f1340773d0cd68fd3348c2334015851595bcd0f27aaec79badfee398832fbd077b7b0a040000000004000000000d04000000000100010001000100"
def globalDef := raw "2001220122012201220122012201420122018201220122012201220122012201220706766563746f7201000100010004000000000100080000000000000000040000000001003a32000000000000000401de214924ac6557115d4ef1c864d1f1340773d0cd68fd3348c2334015851595bcd0f27aaec79badfee398832fbd077b7b0b05010000007d04020000000d04000000000100010001000100"
def restricted := raw "2001220122012201220122012201420122018201220122012201220122012201220706766563746f7201000100010004000000000100080000000000000000040100000001003a32000000000000000401de214924ac6557115d4ef1c864d1f1340773d0cd68fd3348c2334015851595bcd0f27aaec79badfee398832fbd077b7b0b05010000007d04020000000d04000000000100010001000100"

theorem rust : (vectors.all fun x => quantity (raw x.1) == some x.2) = true := by decide +kernel

theorem malformed :
    quantity [] = none ∧ quantity (raw "0501000000ff0400000000") = none ∧
    quantity (raw "05010000000a0401000000") = none ∧
    quantity (raw "050100000001041d000000") = none ∧
    quantity (raw "060200000001000400000000") = none ∧
    quantity (raw "0400000000040000000000") = none := by decide +kernel

def token := 125*10^26

theorem definitions :
    KeyedAssets.supply id (some blank) = some (.unlimited,0) ∧
    KeyedAssets.supply id (some globalDef) = some (.unlimited,token) ∧
    KeyedAssets.supply id (some restricted) = some (.unlimited,token) ∧
    KeyedAssets.supply (id ++ [0]) (some globalDef) = none ∧
    KeyedAssets.supply id (some (globalDef ++ [0])) = none ∧
    KeyedDefinition.unchanged id (some blank) (some globalDef) = true ∧
    KeyedDefinition.unchanged id (some globalDef) (some restricted) = false ∧
    KeyedDefinition.mintable [1,0,0,0] = some .once ∧
    KeyedDefinition.mintable [2,0,0,0] = some .closed ∧
    KeyedDefinition.mintable [3,0,0,0] = none := by decide +kernel

-- Synthetic account keys exercise the balance checks independently of
-- the key directory, block signatures and proof tree.
def layout : Registry 2 := ⟨fun _ i => [i.val.toUInt8],fun _ => id⟩
def book (owner : Fin 2) : State 2 :=
  ⟨fun _ => .unlimited,fun _ => token,fun _ i => if i = owner then token else 0⟩

def table (owner : UInt8) : Tables :=
  ⟨⟨[],[([owner],raw "05010000007d0402000000")]⟩,⟨[],[(id,globalDef)]⟩⟩

def entry : AssetAccess.Entry := ⟨"synthetic",true,.assetOps,.write .transfer⟩
def transfer : Op 2 := ⟨7,.transfer 0 1 token⟩
def log : AssetHistory.Journal 2 := [(entry,transfer)]

theorem positions :
    agrees layout (table 0) (book 0) 7 = true ∧ agrees layout (table 1) (book 1) 7 = true ∧
    agrees layout (table 1) (book 0) 7 = false ∧
    outside (table 0).cash (table 1).cash (balanceKeys layout log) = true ∧
    outside (table 0).cash (table 1).cash [] = false ∧
    outside (table 0).cash (table 2).cash (balanceKeys layout log) = false ∧
    supplyKeys layout log = [] ∧ balanceKeys layout [] = [] := by decide +kernel

-- Two equally sized external transfers with distinct request bodies.
-- The index gap represents a transaction outside the selected set.
open KeyedJournal (Record)
open KeyedWorldChecks (cut)

def request (b : UInt8) : CanonicalRequest.Accepted :=
  ⟨⟨List.replicate 32 4,[],[],[],[b],0,[]⟩,by
    constructor
    · simp
    · simp
    · simp⟩

def call (b : UInt8) : MultiSigner.Call 2 :=
  ⟨⟨entry,fun _ _ => true,[transfer]⟩,some (0,request b)⟩

def fields : SignerAudit.Decoders := fun _ body name =>
  match name with
  | "transaction_payload_b64" => some (SignatureEncoding.encode body)
  | "signature_b64" => some (SignatureEncoding.encode (42 :: body))
  | _ => none

def first : Record := ⟨2,[7],[42,7]⟩
def second : Record := ⟨4,[8],[42,8]⟩

def ordered := KeyedJournal.check (n := 2) fields cut.pin cut

theorem full :
    ordered [] [] = true ∧ ordered [call 7,call 8] [first,second] = true ∧
    ordered [call 7] [] = false ∧ ordered [call 7] [first,second] = false ∧
    ordered [{call 7 with tag := none}] [first] = false ∧
    ordered [call 7,call 8] [second,first] = false ∧
    ordered [call 8,call 7] [second,first] = false ∧
    ordered [call 7,call 8] [first,{second with index := 2}] = false ∧
    ordered [call 7,call 7] [first,{first with index := 4}] = false ∧
    ordered [call 7] [{first with signature := [42,8]}] = false ∧
    ordered [call 7] [{first with payload := [8]}] = false ∧
    KeyedJournal.check fields cut.pin {cut with global := false} [call 7] [first] = false := by
  decide +kernel

end SoraSwap.KeyedAssetChecks
