/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Selection
import NativeOwnerRules

/-!
Connect the deployed root to the exact tagged operation. Check both the
native account obtained from the verification key and the encoded authority
in the accepted request body. The signed intent already fixes the address,
entrypoint, resolver, ABI arguments, and disallows an alias substitution.
-/
namespace SoraSwap.NativeC10Requests
open NativeOwnerRules (Encoding owner)
open Authority.Projection (authority)
open NativeC10Authority (Invocation)
open NativeC10Identity (World)
open NativeC10Selection (endpoint)
open MultiSigner (Row Step Call)
open SigningBoundary (Seed)
open SignerTimeline (Population)
open CanonicalRequest (Accepted)
open AssetPermit (Approval)
open WriterReceipt (Receipt)

variable {n : Nat}

structure Target where
  account : Iroha.AccountId
  encoded : String
  signer : Option String
  address : Option String
  selector : Option String
  root : String
  deriving DecidableEq

def target (enc : Encoding) (chain : UInt16) (keys : Nat → Seed) (row : Row n) :=
  row.tag.map fun (k,req) =>
    let fields := BodyCodec.decode req.val.body
    Target.mk (owner enc (keys k)) (authority chain (keys k)) (fields "authority")
      (fields "contract_address") (fields "entrypoint") row.entry.name

def matchesRoot (i : Invocation) (w : World) (t : Target) :=
  decide (i.caller = t.account ∧ t.signer = some t.encoded ∧
    t.address = some i.root.address ∧ t.selector = some i.root.entry ∧
    endpoint w i.root = some t.root)

def named (i : Invocation) (w : World) (enc : Encoding) (chain : UInt16)
    (keys : Nat → Seed) (row : Row n) : Bool :=
  (target enc chain keys row).any (matchesRoot i w)

variable {i : Invocation} {w : World} {enc : Encoding} {chain : UInt16} {p : Population}
  {d : PostedHistory.Policy n} {s : Ledger.State n} {xs l r : List (Step p n)}
  {row : Row n} {before after : List (Row n)} {call : Call n}
  {left right : List (Ledger.Op n)} {u v t : Ledger.State n} {a : Approval n} {req : Accepted}

structure Bound (i : Invocation) (w : World) (enc : Encoding) (chain : UInt16)
    (p : Population) (d : PostedHistory.Policy n) (a : Approval n) (req : Accepted) : Prop where
  caller : i.caller = owner enc (p.verification a.ticket.key)
  profile : (d.users a.ticket.key).account = authority chain (p.verification a.ticket.key)
  authority : BodyCodec.decode req.val.body "authority" =
    some (Authority.Projection.authority chain (p.verification a.ticket.key))
  address : i.root.address = a.ticket.address
  entry : i.root.entry = a.ticket.method
  manifest : w.manifest i.root.address i.root.code = some a.ticket.contract
  noAlias : BodyCodec.decode req.val.body "contract_alias" = none
  name : endpoint w i.root = some a.ticket.signature.root

theorem linked (receipt : Receipt d s xs before row after l call r left right u v t a req)
    (checked : named i w enc chain p.verification row = true) :
    Bound i w enc chain p d a req := by
  obtain ⟨_,_,_,_,issued⟩ := receipt.approved
  have ok := issued.valid
  simp only [named,target,matchesRoot,receipt.identified,Option.map_some,Option.any_some,decide_eq_true_eq] at checked
  obtain ⟨who,body,target,method,same⟩ := checked
  have all := receipt.request
  have align : (d.users a.ticket.key).account = authority chain (p.verification a.ticket.key) := by
    rw [← all] at body
    exact Option.some.inj (ok.authority.symm.trans body)
  rw [← all] at target method
  have addr := Option.some.inj (target.symm.trans ok.address)
  have name := Option.some.inj (method.symm.trans ok.entry)
  rw [← receipt.name] at same
  refine ⟨who,align,body,addr,name,?_,by rw [← all]; exact ok.aliasFree,same⟩
  rw [ok.name,AssetIntent.Ticket.root,endpoint,name] at same
  obtain ⟨c,hit,eq⟩ := Option.map_eq_some_iff.mp same
  have eq' : c = a.ticket.contract := by simpa using eq
  rw [← eq']
  exact hit

end SoraSwap.NativeC10Requests
