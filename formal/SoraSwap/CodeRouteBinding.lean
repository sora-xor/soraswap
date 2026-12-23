/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRouteLedger
import SoraSwap.WriterKey

/-!
Relate the public writer selected by a signed ticket to the embedded
entrypoint. Recover the quantity words from the ticket parser and account
from the resolved authority. Fixed-direction wrappers do not read a
direction argument.
-/
namespace SoraSwap.CodeRouteBinding
open CodeRouteTable (Method Checked)
open CodeRoutePrograms (code side)
open CodePolicy (Loaded)
open CodeTargets (Hash Directory)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open SwapIntent (Route Venue Quote Priced price)

def method : Route → Method
  | .routerBase => .base
  | .routerQuote => .quoteSide
  | .router => .swap
  | _ => .direct

def signature (r : Route) : AssetABI.Signature :=
  ⟨r.name,if r = .router then
    [⟨"amount_in",.quantity⟩,⟨"input_is_base",.integer⟩,⟨"min_out",.quantity⟩]
    else [⟨"amount_in",.quantity⟩,⟨"min_out",.quantity⟩]⟩

variable {n : Nat} {v : Venue n} {q : Quote n} {r : Route} {t : Ticket}
  {users : MultiSigner.Directory} {ρ : Resolution n} {network : CanonicalRequest.Bytes}
  {x : Loaded} {hash : Hash} {dir : Directory}

theorem routed (via : r.via = true) :
    (method r ≠ .direct) ∧ r.full = true ∧
    r.name = CodeSwap.owner ++ "." ++ (method r).name ∧ signature r ∈ AssetSignatures.all := by
  cases r <;> first | contradiction | decide +kernel

theorem entry (ok : Checked x hash dir) (m : Method) :
    (m.name,4*m.pc) ∈ CodeHeader.entries (CodeImage.header x.file) ∧
    m.pc < (CodeImage.text x.file).size ∧
    ∀ id ∈ CodeImage.subjects,
      CodeFlow.Possible (CodeImage.text x.file) m.pc id ↔
        id = 0xa9 ∨ (m ≠ .direct ∧ id = 0x2c) := by
  have hit := ok.roots m
  simp only [CodeRouteTable.member,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at hit
  obtain ⟨r,hr,⟨name,address⟩,effects⟩ := hit
  have root := x.proof.all r hr
  unfold CodeImage.Complete at root
  rw [name,address] at root
  change r.mask = (if m = .direct then 16 else 17) at effects
  simp only [Method.root,show 4 * m.pc / 4 = m.pc by omega] at root
  refine ⟨root.1,root.2.2.1,?_⟩
  intro id mem
  rw [root.2.2.2.1 id mem,effects]
  simp [CodeImage.subjects] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;> cases m <;> decide +kernel

def read (r : Route) (t : Ticket) : Option (Nat × Int × Nat) := do
  let amount ← (t.args.lookup "amount_in").bind AssetNumber.quantity
  let minimum ← (t.args.lookup "min_out").bind AssetNumber.quantity
  let direction ← match r with
    | .router => (t.args.lookup "input_is_base").bind AssetNumber.integer
    | .routerBase => some 1
    | .routerQuote => some 0
    | _ => none
  return (amount,direction,minimum)

theorem binary :
    AssetNumber.integer "0" = some 0 ∧ AssetNumber.integer "1" = some 1 := by
  decide +kernel

theorem words (via : r.via = true) (ok : price v r users ρ t = some q) :
    read r t = some (q.amount,(code v.base : Int),q.minimum) ∧
    side (method r) (code v.base) = code v.base := by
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
    cases r <;> cases b : v.base <;>
      simp [Route.via,SwapIntent.direction,b] at via h
    all_goals simp [Option.bind_eq_bind,h,binary,code,method,side,CodeRoutePrograms.encode]
  · contradiction

structure Payload (v : Venue n) (r : Route) (t : Ticket) (q : Quote n) (ρ : Resolution n) :
    Prop where
  entry : t.fields "entrypoint" = some (method r).name
  abi : t.signature = signature r
  keys : (t.args.map Prod.fst).Perm (signature r).keys
  payload : AssetPayload.encode t.args = t.fields "payload"
  authority : (t.fields "authority").bind ρ.account = some q.trader
  decoded : read r t = some (q.amount,(code v.base : Int),q.minimum)

theorem payload (via : r.via = true) (ok : price v r users ρ t = some q)
    (valid : AssetIntent.Valid network users AssetSignatures.all t)
    (owner : t.contract = CodeSwap.owner) (name : t.signature.root = r.name) :
    Payload v r t q ρ := by
  obtain ⟨_,_,route,declared⟩ := routed via
  have abi := Option.some.inj ((WriterBody.declared _ valid.declared).symm.trans
    (by rw [name]; exact WriterBody.declared _ declared))
  have methodEq : t.method = (method r).name := by
    have eq := valid.name.symm.trans (name.trans route)
    have chars := congrArg String.toList eq
    simp only [Ticket.root,owner,String.toList_append,List.append_cancel_left_eq] at chars
    exact String.toList_inj.mp chars
  have readArgs := valid.read
  rw [abi] at readArgs
  have keys : ∀ k ∈ (signature r).keys, ':' ∉ BodyCodec.quote k := by cases r <;> decide +kernel
  obtain ⟨perm,text⟩ := (AssetPayload.read_iff keys).mp readArgs
  exact ⟨by rw [valid.entry,methodEq],abi,perm,text,
    by rw [valid.authority]; exact (SwapIntent.priced ok).trader,(words via ok).1⟩

end SoraSwap.CodeRouteBinding
