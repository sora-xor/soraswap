/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePoolLedger
import SoraSwap.WriterKey

/-!
Direct pool payments. Recover method, asset, amount, minimum and authority
from the accepted ticket. The caller cannot choose a different recipient.
-/
namespace SoraSwap.CodePoolBinding
open CodePolicy (Loaded)
open CodePoolTable (Method)
open CodePoolBundle (Checked)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open SwapIntent (Venue Route Quote price)

def method : Route → Method
  | .pool => .selected
  | .poolBase => .base
  | .poolQuote => .quoteSide
  | _ => .quoteView

def signature (r : Route) : AssetABI.Signature :=
  let params := [AssetABI.Param.mk "amount_in" .quantity,⟨"min_out",.quantity⟩]
  ⟨r.name,if r = .pool then ⟨"input_asset",.asset⟩ :: params else params⟩

variable {n : Nat} {v : Venue n} {r : Route} {t : Ticket} {q : Quote n}
  {users : MultiSigner.Directory} {ρ : Resolution n} {network : CanonicalRequest.Bytes}
  {x : Loaded}

theorem direct (via : r.via = false) :
    (method r).writer = true ∧ r.name = CodePoolABI.owner ++ "." ++ (method r).name ∧
    signature r ∈ AssetSignatures.all := by
  cases r <;> first | contradiction | decide +kernel

theorem entry (image : Checked x) (via : r.via = false) :
    ((method r).name,4*(method r).shape.root) ∈ CodeHeader.entries (CodeImage.header x.file) ∧
    ∀ id ∈ CodeImage.subjects,
      CodeFlow.Possible (CodeImage.text x.file) (method r).shape.root id ↔ id = 0x2c := by
  refine ⟨(image.declared (method r)).1,fun id hit => ?_⟩
  rw [CodePoolBundle.principal image _ _ hit,(direct via).1]
  simp

def read (ρ : Resolution n) (t : Ticket) (r : Route) : Option (List Nat) := do
  let amount ← (t.args.lookup "amount_in").bind AssetNumber.quantity
  let minimum ← (t.args.lookup "min_out").bind AssetNumber.quantity
  match r with
  | .pool => return [← (t.args.lookup "input_asset").bind ρ.asset,amount,minimum]
  | .poolBase | .poolQuote => return [amount,minimum]
  | _ => none

def words (v : Venue n) (q : Quote n) (full : Bool) :=
  if full then [q.amount,q.minimum] else [v.input,q.amount,q.minimum]

def target (v : Venue n) (full : Bool) : Method :=
  if full then (if v.base then .base else .quoteSide) else .selected

theorem decoded (via : r.via = false) (ok : price v r users ρ t = some q) :
    read ρ t r = some (words v q r.full) ∧ method r = target v r.full := by
  have h := (SwapIntent.priced ok).side
  unfold price at ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  split at rest
  · obtain ⟨amount,ha,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨minimum,hm,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨⟨used,paid⟩,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    unfold read
    rw [ha,hm]
    cases r <;> simp [Route.via,SwapIntent.direction] at via h
    all_goals simp [words,Route.full,method,target,h]
  · contradiction

structure Payload (v : Venue n) (r : Route) (t : Ticket) (q : Quote n) (ρ : Resolution n) :
    Prop where
  entry : t.fields "entrypoint" = some (method r).name
  abi : t.signature = signature r
  keys : (t.args.map Prod.fst).Perm (signature r).keys
  payload : AssetPayload.encode t.args = t.fields "payload"
  authority : (t.fields "authority").bind ρ.account = some q.trader
  arguments : read ρ t r = some (words v q r.full)
  selected : method r = target v r.full

theorem payload (via : r.via = false) (ok : price v r users ρ t = some q)
    (valid : AssetIntent.Valid network users AssetSignatures.all t)
    (owner : t.contract = CodePoolABI.owner) (name : t.signature.root = r.name) :
    Payload v r t q ρ := by
  obtain ⟨_,route,declared⟩ := direct via
  have abi := Option.some.inj ((WriterBody.declared _ valid.declared).symm.trans
    (by rw [name]; exact WriterBody.declared _ declared))
  have methodEq : t.method = (method r).name := by
    have eq := valid.name.symm.trans (name.trans route)
    have chars := congrArg String.toList eq
    simp only [Ticket.root,owner,String.toList_append,List.append_cancel_left_eq] at chars
    exact String.toList_inj.mp chars
  have args := valid.read
  rw [abi] at args
  have keys : ∀ k ∈ (signature r).keys, ':' ∉ BodyCodec.quote k := by cases r <;> decide +kernel
  obtain ⟨perm,text⟩ := (AssetPayload.read_iff keys).mp args
  obtain ⟨input,dest⟩ := decoded via ok
  exact ⟨by rw [valid.entry,methodEq],abi,perm,text,
    by rw [valid.authority]; exact (SwapIntent.priced ok).trader,input,dest⟩

end SoraSwap.CodePoolBinding
