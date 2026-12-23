/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StateRoot
import SoraSwap.CanonicalRequest

/-!
Off-chain reader authorization for one wallet statement. The challenge
binds a server-local audit snapshot. The public key uses the signing
model's 32-byte type. The encoding carries no private key material.
-/
namespace SoraSwap.StatementMessage
open StateRoot (Bytes Word)

structure Claim where
  network : List UInt8
  chain : Nat
  opening : Word
  audience : Word
  channel : Word
  nonce : Word
  issued : Nat
  expires : Nat
  account : Nat
  definition : Nat
  scope : Option Nat
  publicKey : SigningBoundary.Seed
  snapshot : Word
  deriving DecidableEq

def domain := StateRoot.domain "soraswap:wallet-statement:reader:v1"

/-- Minimal unsigned LEB128, with no bound on the number of groups. -/
def uleb (n : Nat) : Bytes :=
  if n < 128 then [n.toUInt8] else (128 + n % 128).toUInt8 :: uleb (n / 128)
termination_by n
decreasing_by omega

def scopeCode : Option Nat → Nat
  | none => 0
  | some n => n + 1

/-- Fields in declaration order, with a length-prefixed network and
    fixed-width words. The NUL is part of the signed domain. -/
def encode (x : Claim) : Bytes :=
  domain ++ uleb x.network.length ++ x.network ++ uleb x.chain ++
  x.opening.val ++ x.audience.val ++ x.channel.val ++ x.nonce.val ++
  uleb x.issued ++ uleb x.expires ++ uleb x.account ++ uleb x.definition ++
  uleb (scopeCode x.scope) ++ x.publicKey.val ++ x.snapshot.val

theorem uleb_inj {n m : Nat} {xs ys : Bytes} (eq : uleb n ++ xs = uleb m ++ ys) :
    n = m ∧ xs = ys := by
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    rw [uleb.eq_def n,uleb.eq_def m] at eq
    split at eq <;> split at eq <;>
      simp only [List.cons_append,List.nil_append,List.cons.injEq] at eq
    all_goals
      have byte := congrArg UInt8.toNat eq.1
      simp only [show ∀ v : Nat, v.toUInt8.toNat = v % 256 from fun _ => rfl] at byte
    · exact ⟨by omega,eq.2⟩
    · omega
    · omega
    obtain ⟨high,rest⟩ := ih (n / 128) (by omega) eq.2
    exact ⟨by omega,rest⟩

private theorem word_inj {a b : Word} {xs ys : Bytes} (eq : a.val ++ xs = b.val ++ ys) :
    a = b ∧ xs = ys := by
  obtain ⟨same,rest⟩ := List.append_inj eq (a.property.trans b.property.symm)
  exact ⟨Subtype.ext same,rest⟩

private theorem scope_inj {a b : Option Nat} (eq : scopeCode a = scopeCode b) : a = b := by
  cases a <;> cases b <;> simp_all [scopeCode]

/-- No complete challenge can be a proper prefix of another challenge. -/
theorem framed {a b : Claim} {xs ys : Bytes} (eq : encode a ++ xs = encode b ++ ys) :
    a = b ∧ xs = ys := by
  simp only [encode,List.append_assoc] at eq
  obtain ⟨width,h⟩ := uleb_inj (List.append_cancel_left eq)
  obtain ⟨net,h⟩ := List.append_inj h width
  obtain ⟨chain,h⟩ := uleb_inj h
  obtain ⟨opening,h⟩ := word_inj h
  obtain ⟨audience,h⟩ := word_inj h
  obtain ⟨channel,h⟩ := word_inj h
  obtain ⟨nonce,h⟩ := word_inj h
  obtain ⟨issued,h⟩ := uleb_inj h
  obtain ⟨expires,h⟩ := uleb_inj h
  obtain ⟨account,h⟩ := uleb_inj h
  obtain ⟨definition,h⟩ := uleb_inj h
  obtain ⟨scope,h⟩ := uleb_inj h
  obtain ⟨key,h⟩ := word_inj h
  obtain ⟨snapshot,tail⟩ := word_inj h
  refine ⟨?_,tail⟩
  cases a
  cases b
  rw [Claim.mk.injEq]
  exact ⟨net,chain,opening,audience,channel,nonce,issued,expires,account,definition,
    scope_inj scope,key,snapshot⟩

theorem encode_inj {a b : Claim} (eq : encode a = encode b) : a = b :=
  (framed (xs := []) (ys := []) (congrArg (· ++ []) eq)).1

theorem long (x : Claim) : 32 < (encode x).length := by
  have size : 32 < domain.length := by decide +kernel
  simp only [encode,List.length_append]
  omega

theorem not_request (x : Claim) (sha : Bytes → Bytes) (r : CanonicalRequest.Request) :
    encode x ≠ CanonicalRequest.signed sha r := by
  intro eq
  have first : (encode x).head? = some 115 := by
    simp only [encode,List.append_assoc]
    rw [List.head?_append,show domain.head? = some 115 by decide +kernel]
    rfl
  rw [eq] at first
  exact (by decide : some (105 : UInt8) ≠ some 115) first

theorem not_digest (x : Claim) {bs : Bytes} (size : bs.length = 32) : encode x ≠ bs := by
  intro eq
  exact (Nat.ne_of_gt (long x)) ((congrArg List.length eq).trans size)

theorem not_detached (x : Claim) (blake : Bytes → Bytes) (payload : Bytes)
    (size : (DetachedSigning.Projection.digest blake payload).length = 32) :
    encode x ≠ DetachedSigning.Projection.digest blake payload :=
  not_digest x size

theorem not_transaction (x : Claim) (payload : Bytes) :
    encode x ≠ PayloadHash.signing payload :=
  not_digest x (PayloadHash.signing_length payload)

end SoraSwap.StatementMessage
