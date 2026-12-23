/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ContractOrigin
import SoraSwap.EdVectors
import SoraSwap.AccountHeader

/-! Public RFC 8032 test key and synthetic network. The same nontrivial
big-endian nonce and dataspace are checked by the offline Rust probe. -/
namespace SoraSwap.ContractVector

open ContractOrigin (Deployment)
open ContractLiteral (parse)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def deployment : Deployment :=
  ⟨(List.range 32).map Nat.toUInt8,0x0102030405060708,0x090a0b0c0d0e0f10,
    AccountHeader.identifier EdVectors.public1.val⟩

def body : List UInt8 :=
  [1,1,2,3,4,5,6,7,8,1,147,35,73,124,211,130,125,57,28,202,244,173,7,148,187,48,215,139,84]

def text := "irohac1qyqsyqcyq5rqwzqpjv35jlxnsf7nj8x27jks099mxrtck4qy6ww82"

theorem eligible : ContractOrigin.Valid deployment := by
  simp only [ContractOrigin.Valid,deployment,AccountHeader.id_size,List.length_map,List.length_range]
  decide

theorem digest : ContractOrigin.payload deployment = body := by decide +kernel

theorem literal : ContractLiteral.render body = text := by decide +kernel

theorem native : ContractOrigin.address deployment = text := by
  rw [ContractOrigin.address,digest,literal]

theorem parsed : parse text = some body :=
  ContractLiteral.exact.mpr ⟨by decide,literal⟩

theorem changed :
    parse "irohac1qyqsyqcyq5rqwzqpjv35jlxnsf7nj8x27jks099mxrtck4qy6ww83" = none := by
  decide +kernel

end SoraSwap.ContractVector
