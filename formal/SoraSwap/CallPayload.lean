/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PayloadFee
import SoraSwap.PayloadMetadata

/-! The nine packed fields of a browser contract transaction with network domain, explicit TTL, authority fee, absent transaction nonce and absent attachments. -/
namespace SoraSwap.CallPayload

open NoritoChecksum (Bytes read little)
open CompactField (pack split)
open PayloadFields (encode readField)
open PayloadHash (signing)

structure Parts where
  network : Bytes
  authority : Bytes
  created : Nat
  call : Bytes
  ttl : Nat
  fee : Bytes
  metadata : Bytes
  deriving DecidableEq, Repr

def domain (net : Bytes) := little 4 0 ++ pack net

def someTime (n : Nat) : Bytes := 1 :: pack (little 8 n)

def fields (x : Parts) : List Bytes :=
  [domain x.network,CallFrame.counted x.authority,little 8 x.created,x.call,
    someTime x.ttl,[0],x.fee,x.metadata,[0]]

def bare (x : Parts) := encode (fields x)

def entry (bs : Bytes) := little 4 0 ++ pack bs
def transactionId (bs : Bytes) := signing (entry bs)

def restore (raw : Bytes) : Parts :=
  ⟨(readField raw 0).drop 5,(readField raw 1).drop 8,read (readField raw 2),
    readField raw 3,read ((readField raw 4).drop 2),readField raw 6,readField raw 7⟩

def Fits (x : Parts) :=
  x.network.length = 32 ∧ (x.network.getLast?.getD 0).toNat % 2 = 1 ∧
    x.authority.length = 50 ∧ 0 < x.created ∧ x.created < 256^8 ∧
    0 < x.ttl ∧ x.ttl < 256^8 ∧ (bare x).length < 16384

instance (x : Parts) : Decidable (Fits x) := by unfold Fits; infer_instance

def parse (raw : Bytes) : Option Parts :=
  let x := restore raw
  if Fits x ∧ bare x = raw then some x else none

variable {x y : Parts} {raw : Bytes}

theorem net {bs : Bytes} (len : bs.length = 32) : (domain bs).drop 5 = bs := by
  rw [domain,pack,len]; rfl

theorem counted (bs : Bytes) : (CallFrame.counted bs).drop 8 = bs :=
  List.drop_left' (NoritoChecksum.length _ _)

theorem time {n : Nat} (ok : n < 256^8) : read ((someTime n).drop 2) = n :=
  PayloadFee.gas_back ok

theorem recovered (ok : Fits x) : restore (bare x) = x := by
  obtain ⟨network,_,_,_,creation,_,ttl,len⟩ := ok
  have small := PayloadFields.small (xs := fields x) len
  simp only [restore,bare,
    PayloadFields.field small (n := 0) (bs := domain x.network) rfl,
    PayloadFields.field small (n := 1) (bs := CallFrame.counted x.authority) rfl,
    PayloadFields.field small (n := 2) (bs := little 8 x.created) rfl,
    PayloadFields.field small (n := 3) (bs := x.call) rfl,
    PayloadFields.field small (n := 4) (bs := someTime x.ttl) rfl,
    PayloadFields.field small (n := 6) (bs := x.fee) rfl,
    PayloadFields.field small (n := 7) (bs := x.metadata) rfl,
    net network,counted,NoritoChecksum.roundtrip creation,time ttl]

theorem exact : parse raw = some x ↔ Fits x ∧ bare x = raw := by
  constructor
  · intro yes
    simp only [parse] at yes
    split at yes
    · cases yes; assumption
    · contradiction
  · rintro ⟨ok,rfl⟩
    simp only [parse,recovered ok,ok,and_self,↓reduceIte]

theorem unique (a : Fits x) (b : Fits y) : bare x = bare y ↔ x = y := by
  constructor
  · intro eq
    exact Option.some.inj ((exact.mpr ⟨a,eq⟩).symm.trans (exact.mpr ⟨b,rfl⟩))
  · rintro rfl; rfl

theorem offset (ok : Fits x) :
    (encode [domain x.network,CallFrame.counted x.authority,little 8 x.created]).length = 106 := by
  have netlen : (domain x.network).length = 37 := by
    simp only [domain,List.length_append,NoritoChecksum.length,pack,CompactField.size,ok.1]
    decide
  have acc : (CallFrame.counted x.authority).length = 58 := by
    rw [CallFrame.counted_length,ok.2.2.1]
  simp only [encode,List.flatMap_cons,List.flatMap_nil,List.length_append,pack,CompactField.size,
    netlen,acc,NoritoChecksum.length,List.length_nil]
  decide

theorem messages (ok : Fits x) :
    (∃ hash, PayloadHash.Conforms (bare x) hash ∧ signing (bare x) = DetachedSigning.Projection.mark hash) ∧
    (∃ hash, PayloadHash.Conforms (entry (bare x)) hash ∧
      transactionId (bare x) = DetachedSigning.Projection.mark hash) ∧ entry (bare x) ≠ bare x := by
  have len := ok.2.2.2.2.2.2.2
  have a := CompactField.short (bare x)
  have b := PayloadFields.beneath (bare x)
  have eq : (entry (bare x)).length = 4 + (pack (bare x)).length := by
    rw [entry,List.length_append,NoritoChecksum.length]
  refine ⟨⟨_,(PayloadHash.exact ..).mpr ⟨by omega,rfl⟩,rfl⟩,
    ⟨_,(PayloadHash.exact ..).mpr ⟨by omega,rfl⟩,rfl⟩,?_⟩
  intro same
  rw [same] at eq
  omega

end SoraSwap.CallPayload
