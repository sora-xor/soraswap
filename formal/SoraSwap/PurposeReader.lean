/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PurposeLink
import SoraSwap.StatementCommit

/-! A challenge for one private wallet report. The reader signs the
network and chain, opening root, exact execution, physical identifiers,
key, scope, lifetime, nonce, audience and channel. A server checks current
enrollment and directory resolution separately at release. -/
namespace SoraSwap.PurposeReader
open StateRoot (Word Bytes)
open KeyedReceipt (Cut)
open KeyedAssets (Registry)
open StatementMessage (Claim uleb)
open SigningBoundary (Seed)
open EventIdentity (Index)

structure Snapshot where
  height : Nat
  header : Word
  schema : Word
  result : Word
  slot : Nat
  definition : Bytes
  wallet : Bytes
  deriving DecidableEq

def domain := StateRoot.domain "soraswap:wallet-statement:quantity-effects:v1"

def frame (x : Snapshot) :=
  domain ++ (x.header.val ++ (x.schema.val ++ (x.result.val ++ (uleb x.height ++
    (uleb x.slot ++ (uleb x.definition.length ++ (x.definition ++ x.wallet)))))))

def snapshot (x : Snapshot) := StateRoot.hash (frame x)

structure Owner where
  account : Nat
  scope : Option Nat
  key : Seed
  deriving DecidableEq

structure Ticket (n : Nat) where
  asset : Ledger.Asset
  wallet : Fin n
  reader : Owner
  audience : Word
  channel : Word
  nonce : Word
  issued : Nat
  expires : Nat

/-- Both the wallet's current controller and its enrolled read key
come from the server. Revocation at either lookup denies disclosure. -/
structure Directory where
  owner : Bytes → Option (Nat × Option Nat)
  enrolled : Nat → Option Seed

variable {n : Nat}

def image (cut : Cut) (keys : Registry n) (x : Ticket n) : Snapshot :=
  ⟨cut.pin.height,cut.pin.header,cut.pin.schema,cut.result,x.wallet.val,
    keys.definition x.asset,keys.wallet x.asset x.wallet⟩

def claim (chain : Nat) (cut : Cut) (keys : Registry n) (x : Ticket n) : Claim :=
  ⟨cut.pin.network,chain,cut.parent,x.audience,x.channel,x.nonce,x.issued,x.expires,
    x.reader.account,x.asset,x.reader.scope,x.reader.key,snapshot (image cut keys x)⟩

def Current (dir : Directory) (keys : Registry n) (d : Index n) (x : Ticket n) :=
  let wallet := keys.wallet x.asset x.wallet
  dir.owner wallet = some (x.reader.account,x.reader.scope) ∧
  dir.enrolled x.reader.account = some x.reader.key ∧
  d.definition (keys.definition x.asset) = some x.asset ∧ d.wallet wallet = some (x.asset,x.wallet)

instance (dir : Directory) (keys : Registry n) (d : Index n) (x : Ticket n) :
    Decidable (Current dir keys d x) := by unfold Current; exact inferInstance

def current (dir : Directory) (keys : Registry n) (d : Index n) (x : Ticket n) :=
  decide (Current dir keys d x)

theorem current_iff {dir : Directory} {keys : Registry n} {d : Index n} {x : Ticket n} :
    current dir keys d x = true ↔ Current dir keys d x := by simp only [current,decide_eq_true_eq]

theorem unique {x y : Snapshot} (eq : frame x = frame y) : x = y := by
  have rest := List.append_cancel_left eq
  obtain ⟨head,more⟩ := List.append_inj rest (x.header.property.trans y.header.property.symm)
  obtain ⟨schema,more⟩ := List.append_inj more (x.schema.property.trans y.schema.property.symm)
  obtain ⟨result,more⟩ := List.append_inj more (x.result.property.trans y.result.property.symm)
  obtain ⟨height,more⟩ := StatementMessage.uleb_inj more
  obtain ⟨slot,more⟩ := StatementMessage.uleb_inj more
  obtain ⟨len,more⟩ := StatementMessage.uleb_inj more
  obtain ⟨definition,wallet⟩ := List.append_inj more len
  have headerEq : x.header = y.header := Subtype.ext head
  have schemaEq : x.schema = y.schema := Subtype.ext schema
  have resultEq : x.result = y.result := Subtype.ext result
  cases x
  cases y
  simp_all only

theorem bound {cut other : Cut} {chain alt : Nat} {r s : Registry n} {x y : Ticket n}
    (safe : ¬ StateRoot.Conflict [frame (image cut r x)] [frame (image other s y)])
    (bytes : StatementMessage.encode (claim chain cut r x) =
      StatementMessage.encode (claim alt other s y)) :
    chain = alt ∧ cut.pin.network = other.pin.network ∧ cut.parent = other.parent ∧
    x.asset = y.asset ∧ x.reader = y.reader ∧ image cut r x = image other s y := by
  have same := StatementMessage.encode_inj bytes
  have images := unique (StateRoot.bind safe List.mem_cons_self List.mem_cons_self
    (congrArg Claim.snapshot same))
  refine ⟨congrArg Claim.chain same,congrArg Claim.network same,congrArg Claim.opening same,
    congrArg Claim.definition same,?_,images⟩
  have account : x.reader.account = y.reader.account := congrArg Claim.account same
  have scope : x.reader.scope = y.reader.scope := congrArg Claim.scope same
  have key : x.reader.key = y.reader.key := congrArg Claim.publicKey same
  exact (congrArg (fun a => Owner.mk a x.reader.scope x.reader.key) account).trans
    ((congrArg (fun b => Owner.mk y.reader.account b x.reader.key) scope).trans
      (congrArg (Owner.mk y.reader.account y.reader.scope) key))

end SoraSwap.PurposeReader
