/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PostedHistory
import SoraSwap.SignedBudget

/-!
Recover the signed fields of any posted asset writer from the request bytes.
Only the directory and the generated ABI are used for decoding. In particular
the decoder has no access to a payment, a quote or an approval book.
-/
namespace SoraSwap.WriterBody
open CanonicalRequest (Bytes Accepted signed)
open MultiSigner (Step Call events Directory)
open PostedHistory (Policy batch Approved)
open AssetABI (Signature)
open AssetPermit (Approval)

structure Input where
  address : String
  signature : Signature
  args : AssetPayload.Fields

def parse (users : Directory) (k : Nat) (authority target method payload : Option String) :
    Option Input := do
  if authority ≠ some (users k).account then none else
    let addr ← target
    let contract ← (users k).resolve addr
    let entry ← method
    let sig ← AssetSignatures.all.find? (fun s => decide (s.root = contract ++ "." ++ entry))
    return ⟨addr,sig,← AssetPayload.read sig payload⟩

def decode (users : Directory) (k : Nat) (body : Bytes) :=
  let f := BodyCodec.decode body
  parse users k (f "authority") (f "contract_address") (f "entrypoint") (f "payload")

def prepared (users : Directory) (k : Nat) (prep : BrowserSubmission.Preparation) :=
  parse users k (some prep.raw.scope.account) (some prep.stable.target.address)
    (some prep.stable.target.entrypoint) prep.payload

def input (t : AssetIntent.Ticket) : Input := ⟨t.address,t.signature,t.args⟩

variable {n : Nat} {p : SignerTimeline.Population} {d : Policy n} {x : Call n} {a : Approval n}
  {k : Nat} {req : Accepted} {i : Input} {xs front back : List (Step p n)} {users : Directory}

theorem declared (s : Signature) (mem : s ∈ AssetSignatures.all) :
    (AssetSignatures.all.find? fun t => decide (t.root = s.root)) = some s := by
  have unique : (AssetSignatures.all.map Signature.root).Nodup := by decide +kernel
  cases h : AssetSignatures.all.find? (fun t => decide (t.root = s.root)) with
  | none => have := List.find?_eq_none.mp h s mem; simp at this
  | some t =>
    have hit := List.find?_some h
    exact congrArg some (AssetABI.unique unique (List.mem_of_find?_eq_some h) mem
      (of_decide_eq_true hit))

theorem recovered (approved : Approved d (batch x) a) :
    ∃ req : Accepted, x.tag = some (a.ticket.key,req) ∧ a.ticket.request = req.val ∧
      a.ticket.signature.root = x.inv.entry.name ∧
      decode d.users a.ticket.key req.val.body = some (input a.ticket) := by
  obtain ⟨_,_,tag,root,issued⟩ := approved
  obtain ⟨⟨key,req⟩,atTag,same⟩ := Option.map_eq_some_iff.mp tag
  cases same
  obtain ⟨_,keyEq,reqEq⟩ := issued.record
  refine ⟨req,by rw [keyEq]; exact atTag,reqEq,root,?_⟩
  have valid := issued.valid
  rw [← reqEq]
  change parse _ _ (a.ticket.fields _) (a.ticket.fields _) (a.ticket.fields _)
    (a.ticket.fields _) = _
  have name := valid.name
  unfold AssetIntent.Ticket.root at name
  simp only [parse,valid.authority,ne_eq,not_true_eq_false,ite_false,valid.address,valid.entry,
    Option.bind_eq_bind,Option.bind_some,valid.resolver,← name,declared _ valid.declared,valid.read]
  rfl

/-- Reconstruct the whole ticket, including the lookup key of any
    independently supplied quote. This function has no access to the
    approval book, ledger or caller-provided amounts. -/
def restore (users : Directory) (k : Nat) (q : CanonicalRequest.Request) :
    Option AssetIntent.Ticket := do
  let f ← decode users k q.body
  let contract ← (users k).resolve f.address
  let method ← BodyCodec.decode q.body "entrypoint"
  return ⟨k,q,f.address,contract,method,f.signature,f.args⟩

theorem restored (approved : Approved d (batch x) a)
    (tag : x.tag = some (a.ticket.key,req)) :
    restore d.users a.ticket.key req.val = some a.ticket := by
  obtain ⟨other,hit,same,_,read⟩ := recovered approved
  have eq := (Prod.mk.inj (Option.some.inj (hit.symm.trans tag))).2
  subst other
  obtain ⟨_,_,_,_,issued⟩ := approved
  have entry : BodyCodec.decode req.val.body "entrypoint" = some a.ticket.method := by
    rw [← same]
    exact issued.valid.entry
  simp only [restore,read,input,issued.valid.resolver,entry,Option.bind_eq_bind,Option.bind_some]
  rw [← same]
  rfl

def Released (users : Directory) (front : List (Step p n)) (k : Nat) (req : Accepted) (i : Input) : Prop :=
  ∃ delivery sig, .send k (.browser delivery) ∈ events front ∧
    req.val = delivery.sent.req ∧ BrowserSubmission.Bound delivery sig ∧
    prepared users k delivery.prep = some i

theorem origin (timed : MultiSigner.Timed users xs) (codec : p.fields k = BodyCodec.decode)
    (split : xs = front ++ .invoke x :: back) (tag : x.tag = some (k,req))
    (input : decode users k req.val.body = some i) :
    SignedBudget.Alternative (MultiSigner.signer users k) (MultiSigner.project k front) req ∨
    Released users front k req i := by
  obtain ⟨path,known,sig,_,_,_,attached,_⟩ := timed front x back split k req tag
  have seen : SignerTimeline.Before (events front) (events front).length
      (.signature k (signed (p.sha k) req.val)) := by
    rw [SignerTimeline.Before,List.take_length]
    exact known
  change p.fields k req.val.body "signature_b64" = some sig at attached
  obtain ⟨l,e,t,atEvent,_,cause,when⟩ := SignerTimeline.origin req sig path attached seen
  unfold SignedBudget.Alternative
  rw [MultiSigner.observations]
  rcases cause with key | collision | other | ⟨delivery,rfl,same,bound⟩
  · exact .inl ⟨l,e,t,sig,atEvent,attached,.inl key,when⟩
  · exact .inl ⟨l,e,t,sig,atEvent,attached,.inr (.inl collision),when⟩
  · exact .inl ⟨l,e,t,sig,atEvent,attached,.inr (.inr other),when⟩
  · refine .inr ⟨delivery,sig,by rw [atEvent]; simp,same,bound,?_⟩
    have fields : BodyCodec.decode req.val.body = (p.context k).fields delivery.sent.req.body := by
      rw [same,← codec]; rfl
    simp only [decode,fields,bound.authority,bound.address,bound.entry,bound.payload] at input
    exact input

theorem signed_call (approved : Approved d (batch x) a)
    (timed : MultiSigner.Timed d.users xs) (codec : ∀ j, p.fields j = BodyCodec.decode)
    (split : xs = front ++ .invoke x :: back) :
    ∃ req : Accepted, x.tag = some (a.ticket.key,req) ∧ a.ticket.request = req.val ∧
      a.ticket.signature.root = x.inv.entry.name ∧
      decode d.users a.ticket.key req.val.body = some (input a.ticket) ∧
      (SignedBudget.Alternative (MultiSigner.signer d.users a.ticket.key)
          (MultiSigner.project a.ticket.key front) req ∨
        Released d.users front a.ticket.key req (input a.ticket)) := by
  obtain ⟨r,tag,eq,root,read⟩ := recovered approved
  exact ⟨r,tag,eq,root,read,origin timed (codec _) split tag read⟩

end SoraSwap.WriterBody
