/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ContractLiteral
import SoraSwap.ArgumentHash

/-! V1 deployment address derivation. The deployer is supplied as
canonical bytes. Treat truncation of the BLAKE3 output as part of the
collision condition. Parsing a literal cannot authenticate a deployment. -/
namespace SoraSwap.ContractOrigin

open NoritoChecksum (Bytes)
open SeedHash (encode decode)
open ContractLiteral (render V1)

structure Deployment where
  network : Bytes
  space : Nat
  nonce : Nat
  deployer : Bytes
  deriving DecidableEq, Repr

def Valid (d : Deployment) :=
  d.network.length = 32 ∧ d.space < 256^8 ∧ d.nonce < 256^8 ∧ d.deployer.length < 256^4

def tag := ClientEcho.utf8 "iroha:contract-address:v1"

def message (d : Deployment) :=
  tag ++ (d.network ++ (encode 8 d.space ++ (encode 8 d.nonce ++
    (encode 4 d.deployer.length ++ d.deployer))))

def restore (raw : Bytes) : Deployment :=
  let net := raw.drop tag.length
  let space := net.drop 32
  let nonce := space.drop 8
  ⟨net.take 32,decode (space.take 8),decode (nonce.take 8),((nonce.drop 8).drop 4)⟩

def commitment (d : Deployment) := (ArgumentHash.digest (message d)).take 20
def payload (d : Deployment) : Bytes := 1 :: (encode 8 d.space ++ commitment d)
def address (d : Deployment) := render (payload d)

variable {x y : Deployment}

theorem recovered (ok : Valid x) : restore (message x) = x := by
  simp only [restore,message,List.drop_left,List.take_left' ok.1,List.drop_left' ok.1,
    List.take_left' (SeedHash.encode_length ..),List.drop_left' (SeedHash.encode_length ..),
    SeedHash.decode_encode ok.2.1,SeedHash.decode_encode ok.2.2.1]

theorem framing (a : Valid x) (b : Valid y) : message x = message y ↔ x = y := by
  refine ⟨fun same => ?_,by rintro rfl; rfl⟩
  rw [← recovered a,same,recovered b]

theorem hash (ok : Valid x) :
    ∃ h, ArgumentHash.Conforms (message x) h ∧ commitment x = h.take 20 := by
  have n := ok.2.2.2
  have width : tag.length = 25 := rfl
  refine ⟨_,ArgumentHash.exact.mpr ⟨?_,rfl⟩,rfl⟩
  simp only [message,List.length_append,width,ok.1,SeedHash.encode_length]
  omega

theorem v1 (d : Deployment) : V1 (payload d) := by
  constructor
  · rw [payload,List.length_cons,List.length_append,SeedHash.encode_length,
      commitment,List.length_take,ArgumentHash.length]
    decide
  · rfl

theorem read (d : Deployment) :
    ContractLiteral.parse (address d) = some (payload d) ∧
      (ClientEcho.utf8 (address d)).length = 60 :=
  ⟨ContractLiteral.roundtrip (v1 _),ContractLiteral.length (ContractLiteral.shape _)⟩

theorem space (ok : Valid x) : decode (((payload x).drop 1).take 8) = x.space := by
  change decode ((encode 8 x.space ++ commitment x).take 8) = _
  rw [List.take_left' (SeedHash.encode_length ..),SeedHash.decode_encode ok.2.1]

theorem same (a : Valid x) (b : Valid y) :
    address x = address y ↔ x.space = y.space ∧ commitment x = commitment y := by
  rw [address,address,ContractLiteral.unique (v1 _) (v1 _)]
  constructor
  · intro eq
    have s := space a
    rw [eq,space b] at s
    rw [payload,payload,s] at eq
    exact ⟨s.symm,List.append_cancel_left (List.cons.inj eq).2⟩
  · rintro ⟨s,h⟩
    rw [payload,payload,s,h]

theorem ambiguity (a : Valid x) (b : Valid y) (eq : address x = address y) :
    x = y ∨ (x.space = y.space ∧ message x ≠ message y ∧
      (ArgumentHash.digest (message x)).take 20 = (ArgumentHash.digest (message y)).take 20) := by
  by_cases id : x = y
  · exact .inl id
  obtain ⟨s,hash⟩ := (same a b).mp eq
  exact .inr ⟨s,fun h => id ((framing a b).mp h),hash⟩

end SoraSwap.ContractOrigin
