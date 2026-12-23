/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.GrantAccount
import SoraSwap.PurposeVectors
import SoraSwap.QuantityVectors

/-! Native public deployment vector. The joint proof also replays
address and protocol identifier derivation from the first four fields. -/
namespace SoraSwap.GrantVectors
open StateRoot (Bytes)
open GrantAccount (encode protocol read)

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

def fixtures : List (String × String) := [
  ("grant.network","69299bef1e45af8602bc5377e540d65a265adbb9ca1a63beba2e09bcce07f317"),
  ("grant.deployer","0401de214924ac6557115d4ef1c864d1f1340773d0cd68fd3348c2334015851595bcd0f27aaec79badfee398832fbd077b7b"),
  ("grant.space","0000000000000004"),
  ("grant.nonce","0000000000000007"),
  ("grant.address","69726f6861633171797171717171717171717171707264756b6d3774676675763266796e3977717a64326e68637667726c37303630717a776e733667"),
  ("grant.identifier","1400b507996ba748710dd618d455266376e368580e75528b603ed54327d69c1567e5f0c51f8ede8f1943878243878883c2be"),
  ("grant.account","32000000000000001400b507996ba748710dd618d455266376e368580e75528b603ed54327d69c1567e5f0c51f8ede8f1943878243878883c2be"),
  ("grant.digest","85414690f93b9ca3d9514d709d5236b6b9d00c4d292d8dbd1bdea169315a8a41")]

def data (k : String) := EventVectors.raw ((fixtures.lookup ("grant." ++ k)).getD "")

def subject := data "identifier"
def account := data "account"

theorem encoded :
    (data "network").length = 32 ∧ I105.Projection.valid (data "deployer") = true ∧
    protocol subject = true ∧ encode subject = account ∧
    read account = some subject ∧ read (encode (data "deployer")) = none ∧
    read (account ++ [0]) = none ∧ read (0 :: account.tail) = none := by decide +kernel

theorem ordinary :
    account = PurposeVectors.subject ∧ account = QuantityVectors.authority ∧
    QuantityAuthority.digest account = data "digest" ∧
    data "digest" = (QuantityVectors.grant "0.0").authority := by decide +kernel

end SoraSwap.GrantVectors
