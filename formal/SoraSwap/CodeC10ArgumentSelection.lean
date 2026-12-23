/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ArgumentPrivacy
import SoraSwap.CodeC10GuestLedger

/-! Local selection for a single posted payment. All browser deliveries
with its signer and request must pass reconstruction and agree byte for
byte. Retries of the identical payload are permitted. Only the agreed
payload can supply the initial argument record. -/
namespace SoraSwap.CodeC10ArgumentSelection
open CodeC10ArgumentBrowser (Seed image prepare launch unpack)
open CodeC10GuestCalls (Invocation)
open CanonicalRequest (Request Bytes)
open SignerTimeline (Population Event)
open MultiSigner (Directory events Step)
open PostedHistory (posted Batch)
open BrowserSubmission (Delivery)
open IdSyntax (Profile)

def authorize {ctx : SignedCalls.Context} (p : Profile) (chain : UInt16)
    (users : Directory) (k : Nat) (e : Seed) (delivery : Delivery ctx) : Option Bytes := do
  let t ← WriterBody.restore users k delivery.sent.req
  guard (t.root = e.source.name ∧ t.method = e.root.method)
  guard (PayloadBinding.inspect p chain delivery t (image e))
  return delivery.exchange.localPayload

def candidate {pop : Population} (p : Profile) (chain : UInt16)
    (users : Directory) (k : Nat) (request : Request) (e : Seed) :
    Event pop → Option (Option Bytes)
  | .send key (.browser delivery) =>
    if key = k ∧ delivery.sent.req = request then some (authorize p chain users key e delivery)
    else none
  | _ => none

def agree : List (Option Bytes) → Option Bytes
  | some raw :: tail => if tail.all (· == some raw) then some raw else none
  | _ => none

def select {n : Nat} {pop : Population} (p : Profile) (chain : UInt16) (users : Directory)
    (e : Seed) (batches : List (Batch n)) (es : List (Event pop)) : Option Bytes := do
  let [b] := batches | none
  let (k,req) ← b.tag
  agree (es.filterMap (candidate p chain users k req e))

def start {n : Nat} {pop : Population} (p : Profile) (chain : UInt16) (users : Directory)
    (e : Seed) (s : Ledger.State n) (xs : List (Step pop n)) : Option Invocation := do
  let payload ← select p chain users e (posted s xs) (events xs)
  let call ← unpack payload
  launch e call.arguments

variable {n : Nat} {p : Profile} {chain : UInt16} {users : Directory} {e : Seed}
  {pop : Population} {k : Nat} {request : Request} {b : Batch n} {bs : List (Batch n)}
  {es : List (Event pop)} {raw : Bytes} {choices : List (Option Bytes)}
  {delivery : Delivery (pop.context k)} {j : Invocation} {s : Ledger.State n}
  {xs : List (Step pop n)}

theorem agreed : agree choices = some raw ↔
    choices ≠ [] ∧ ∀ x ∈ choices, x = some raw := by
  cases choices with
  | nil => simp [agree]
  | cons v vs =>
    cases v with
    | none => simp [agree]
    | some value =>
      simp only [agree,List.all_eq_true,beq_iff_eq]
      split
      · simp
        grind
      · simp
        grind

theorem selected (single : bs = [b]) (tag : b.tag = some (k,request))
    (hit : Event.send k (.browser delivery) ∈ es) (sent : request = delivery.sent.req)
    (pass : select p chain users e bs es = some raw) :
    authorize p chain users k e delivery = some raw := by
  subst bs
  simp only [select,tag,Option.bind_eq_bind,Option.bind_some] at pass
  refine (agreed.mp pass).2 _ (List.mem_filterMap.mpr ⟨_,hit,?_⟩)
  simp [candidate,sent]

theorem prepared (one : posted s xs = [b]) (tag : b.tag = some (k,request))
    (hit : Event.send k (.browser delivery) ∈ events xs) (sent : request = delivery.sent.req)
    (pass : start p chain users e s xs = some j) :
    select p chain users e (posted s xs) (events xs) = some delivery.exchange.localPayload ∧
    prepare p chain users k delivery e = some j := by
  obtain ⟨payload,chosen,next⟩ := Option.bind_eq_some_iff.mp pass
  have auth := selected one tag hit sent chosen
  obtain ⟨ticket,source,more⟩ := Option.bind_eq_some_iff.mp auth
  obtain ⟨_,root,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,checked,bytes⟩ := Option.bind_eq_some_iff.mp more
  cases Option.some.inj bytes
  refine ⟨chosen,Option.bind_eq_some_iff.mpr ⟨ticket,source,?_⟩⟩
  exact Option.bind_eq_some_iff.mpr ⟨_,root,Option.bind_eq_some_iff.mpr ⟨_,checked,next⟩⟩

theorem refused (one : posted s xs = [b]) (tag : b.tag = some (k,request))
    (hit : Event.send k (.browser delivery) ∈ events xs) (sent : request = delivery.sent.req)
    (failed : prepare p chain users k delivery e = none) :
    start p chain users e s xs = none := by
  cases h : start p chain users e s xs with
  | none => rfl
  | some j => rw [(prepared one tag hit sent h).2] at failed; cases failed

theorem disagreement {other : Delivery (pop.context k)}
    (one : posted s xs = [b]) (tag : b.tag = some (k,request))
    (first : Event.send k (.browser delivery) ∈ events xs) (a : request = delivery.sent.req)
    (second : Event.send k (.browser other) ∈ events xs) (b : request = other.sent.req)
    (different : delivery.exchange.localPayload ≠ other.exchange.localPayload) :
    start p chain users e s xs = none := by
  cases h : start p chain users e s xs with
  | none => rfl
  | some j =>
    have l := (prepared one tag first a h).1
    have r := (prepared one tag second b h).1
    exact False.elim (different (Option.some.inj (l.symm.trans r)))

end SoraSwap.CodeC10ArgumentSelection
