/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmBudget
import SoraSwap.FarmPosted

/-!
Farm payment rows omit the position name. Recover it from the HTTP body
at the same invocation, then trace it back to the preparation in the
exact browser case. The local decoder reads no payment, ticket or book.
-/
namespace SoraSwap.FarmTicket

open CanonicalRequest (Accepted Bytes signed)
open AssetPermit (Approval)
open PostedHistory (Policy batch posted scan)
open FarmJournal (Method Payment operation)
open FarmCalls (Action Snapshot attempt address)
open FarmPosted (Manager signature route read step clean Applied)
open MultiSigner (Step Call ledger events)
open SignerTimeline (Population)

variable {n : Nat} {d : Policy n} {c : Manager n} {k q : Nat} {req : Accepted}
  {r : Method} {i : Action} {actor : Fin n} {x : Call n} {a : Approval n}
  {s v u start z : Snapshot n} {out : Ledger.State n} {p : Population}
  {xs front back : List (Step p n)}

def parse (args : AssetPayload.Fields) (r : Method) : Option Action :=
  let qty := (args.lookup "amount").bind AssetNumber.quantity
  match r with
    | .fund => do return .fundRewards (← qty)
    | .stake => do return .stake (← args.lookup "position") (← qty)
    | .unstake => do return .unstake (← args.lookup "position") (← qty)
    | .claim => do return .claim (← args.lookup "position")

/-- Resolve the submitted fields. The same function can consume a browser
    preparation or the decoded HTTP bytes. -/
def resolve (d : Policy n) (k : Nat) (authority target entry payload : Option String) :
    Option (Fin n × Method × Action) := do
  let actor ← authority.bind d.resolve.account
  let contract ← target.bind (d.users k).resolve
  let method ← entry
  let r ← route (contract ++ "." ++ method)
  let args ← AssetPayload.read (signature r) payload
  let i ← parse args r
  return (actor,r,i)

def decode (d : Policy n) (k : Nat) (bs : Bytes) :=
  let f := BodyCodec.decode bs
  resolve d k (f "authority") (f "contract_address") (f "entrypoint") (f "payload")

def position : Action → Option String
  | .stake name _ | .unstake name _ | .claim name => some name
  | _ => none

/-- A claim signs a name only. Its reward depends on the live position. -/
def amount : Action → Option Nat
  | .stake _ m | .unstake _ m | .fundRewards m => some m
  | _ => none

def price (d : Policy n) (k : Nat) : FarmBudget.Decode := fun request => do
  let (_,r,i) ← decode d k request.body
  return (r,← amount i)

/-- Equal signing messages for distinct named actions require a collision
    on these particular bodies. This does not require hash injectivity. -/
theorem distinct {other : Accepted} {who : Fin n} {m : Method} {j : Action}
    (left : decode d k req.val.body = some (actor,r,i))
    (right : decode d k other.val.body = some (who,m,j))
    (different : position i ≠ position j) (sha : Bytes → Bytes) :
    req.val.body ≠ other.val.body ∧
    (signed sha req.val = signed sha other.val → sha req.val.body = sha other.val.body) := by
  refine ⟨?_,fun eq => ((CanonicalRequest.signed_iff req.property other.property sha).mp eq).2.2.2.2.1⟩
  intro same
  rw [same,right] at left
  cases left
  exact different rfl

private theorem recover (approved : PostedHistory.Approved d (batch x) a)
    (entry : x.inv.entry.name = r.name)
    (authority : (a.ticket.fields "authority").bind d.resolve.account = some actor)
    (cmd : read a.ticket r = some i) :
    ∃ req : Accepted, x.tag = some (a.ticket.key,req) ∧ a.ticket.request = req.val ∧
      decode d a.ticket.key req.val.body = some (actor,r,i) := by
  obtain ⟨k,request,tag,root,issued⟩ := approved
  obtain ⟨⟨key,req⟩,atTag,same⟩ := Option.map_eq_some_iff.mp tag
  cases same
  obtain ⟨_,keyEq,reqEq⟩ := issued.record
  refine ⟨req,by rw [keyEq]; exact atTag,reqEq,?_⟩
  have valid := issued.valid
  have path := valid.name.symm.trans (root.trans entry)
  unfold AssetIntent.Ticket.root at path
  have parsed := valid.read
  rw [FarmPosted.declared valid.declared (root.trans entry)] at parsed
  rw [← reqEq]
  change resolve d _ (a.ticket.fields _) (a.ticket.fields _) (a.ticket.fields _)
    (a.ticket.fields _) = _
  simp only [resolve,authority,valid.address,valid.entry,Option.bind_eq_bind,
    Option.bind_some,valid.resolver,path,FarmPosted.named,parsed]
  have input : parse a.ticket.args r = some i := by cases r <;> exact cmd
  rw [input]; rfl

private theorem entered (ok : step d c (clean s) (batch x) = some u) :
    ∃ (a : Approval n) (r : Method) (actor : Fin n) (i : Action) (v : Snapshot n) (y : Payment n),
      PostedHistory.Approved d (batch x) a ∧ x.inv.entry.name = r.name ∧
      a.ticket.address = c.address ∧
      (a.ticket.fields "authority").bind d.resolve.account = some actor ∧
      read a.ticket r = some i ∧
      attempt c.venue (clean s) ⟨c.now a.ticket,actor,fun _ _ => true,i⟩ = some v ∧
      v.payments = [y] ∧ y.method = r ∧ y.caller = actor ∧
      x.inv.ops = [operation c.venue y] ∧ FarmPosted.Reserve c v ∧ clean v = u := by
  obtain ⟨a,look,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,path,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨actor,who,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨i,input,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨v,exec,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · rename_i y one
    split at rest
    · rename_i pass
      obtain ⟨addr,method,caller,ops,covered⟩ := pass
      obtain ⟨_,_,_,_,issued⟩ := PostedHistory.lookup_iff.mp look
      unfold route at path
      have hit := List.find?_some path
      exact ⟨a,r,actor,i,v,y,PostedHistory.lookup_iff.mp look,
        (of_decide_eq_true hit).symm,addr,
        by rw [issued.valid.authority]; exact who,input,exec,one,method,caller,ops,covered,
        Option.some.inj rest⟩
    · contradiction
  · contradiction

/-- Rejection requires neither a successful ledger run nor a valid
    approval. Even an otherwise authorized batch cannot use this name. -/
theorem nonOwner {owner : Fin n} {slot : Nat} {key : String}
    (tag : x.tag = some (k,req)) (input : decode d k req.val.body = some (actor,r,i))
    (named : position i = some key) (owned : address s.positions key = some (owner,slot))
    (other : owner ≠ actor) (c : Manager n) :
    step d c (clean s) (batch x) = none := by
  cases ok : step d c (clean s) (batch x) with
  | none => rfl
  | some u =>
    obtain ⟨a,m,who,j,v,y,approval,entry,_,authority,cmd,exec,_⟩ := entered ok
    obtain ⟨req',tag',_,input'⟩ := recover approval entry authority cmd
    rw [tag] at tag'
    cases tag'
    rw [input] at input'
    cases input'
    have refusal := FarmCalls.nonOwner (s := clean s) owned other c.venue (c.now a.ticket)
    cases i <;> cases named
    case stake.refl m => rw [(refusal m _).1] at exec; contradiction
    case unstake.refl m => rw [(refusal m _).2.1] at exec; contradiction
    case claim.refl => rw [(refusal 0 _).2.2] at exec; contradiction

private theorem gate {P : Prop} [Decidable P] {o : Option (Snapshot n)}
    (ok : (if P then o else none) = some v) : P ∧ o = some v := by
  split at ok
  · exact ⟨by assumption,ok⟩
  · contradiction

private theorem paid {venue : FarmCustody.Venue n} {y b : Payment n}
    (ok : FarmCalls.post venue s y = some v)
    (log : v.payments = s.payments ++ [b]) : y.amount = b.amount := by
  obtain ⟨_,posted⟩ := gate ok
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp posted
  cases eq
  exact congrArg Payment.amount (List.cons.inj (List.append_cancel_left log)).1

/-- The journal amount is the parsed quantity in all three methods with
    an amount parameter. For named actions the account is the owner after
    the call, including a full withdrawal. -/
theorem exactPayment (app : Applied d c s x v a r actor i q) (ready : FarmPosted.Ready c s) :
    (r ≠ .claim → amount i = some q) ∧
    ∀ key, position i = some key → ∃ j, address v.positions key = some (actor,j) := by
  have valid := app.fields
  have ran := app.executed
  have keep := (app.preserved ready).2
  cases i with
  | syncSlot => cases r <;> contradiction
  | fundRewards m =>
    obtain ⟨_,post⟩ := gate ran
    have eq : m = q := paid post app.journal
    exact ⟨fun _ => congrArg some eq,fun _ h => by contradiction⟩
  | stake key m =>
    refine ⟨fun _ => ?_,fun _ h => by cases h; exact FarmCalls.registered app.executed⟩
    simp only [attempt] at ran
    obtain ⟨_,ok⟩ := gate ran
    cases found : FarmCalls.find key s.positions with
    | none =>
      simp only [found] at ok
      have eq : m = q := paid ok app.journal
      exact congrArg some eq
    | some pair =>
      obtain ⟨_,site⟩ := pair
      simp only [found] at ok
      have eq : m = q := paid (gate ok).2 app.journal
      exact congrArg some eq
  | unstake key m =>
    simp only [attempt] at ran
    cases found : FarmCalls.find key s.positions with
    | none => simp [found] at ran
    | some pair =>
      obtain ⟨owner,site⟩ := pair
      simp only [found] at ran
      obtain ⟨⟨rfl,_⟩,post⟩ := gate ran
      have eq : m = q := paid post app.journal
      refine ⟨fun _ => congrArg some eq,fun _ h => ?_⟩
      cases h
      exact ⟨site.right.length,keep _ _ (by simp [address,found])⟩
  | claim key =>
    cases r <;> try contradiction
    obtain ⟨site,found,_⟩ := app.claimed
    refine ⟨fun no => False.elim (no rfl),fun _ h => ?_⟩
    cases h
    exact ⟨site.right.length,keep _ _ (by simp [address,found])⟩

/-- The accepted request, invocation and restored grant are all from
    this same successful occurrence. -/
theorem dispatched (ran : Ledger.run x.inv.auth s.ledger x.inv.ops = some out)
    (ok : step d c (clean s) (batch x) = some u) :
    ∃ v a r actor i q req, clean v = u ∧ v.ledger = out ∧
      Applied d c s x v a r actor i q ∧ x.tag = some (a.ticket.key,req) ∧
      a.ticket.request = req.val ∧ decode d a.ticket.key req.val.body = some (actor,r,i) := by
  obtain ⟨a,r,actor,i,v,y,approved,entry,addr,authority,cmd,exec,one,method,caller,ops,covered,rfl⟩ :=
    entered ok
  obtain ⟨req,tag,request,decoded⟩ := recover approved entry authority cmd
  rw [ops] at ran
  obtain ⟨same,pos,diff,done⟩ := FarmPosted.reauthorize exec one ran
  have evidence := approved
  obtain ⟨_,_,_,root,issued⟩ := approved
  have pay : FarmPosted.authorized y x.inv.auth = ⟨r,actor,y.amount,x.inv.auth⟩ := by
    rw [← method,← caller]; rfl
  refine ⟨FarmPosted.restore v s.payments y x.inv.auth,a,r,actor,i,y.amount,req,rfl,same,
    ⟨evidence,entry,FarmPosted.declared issued.valid.declared (root.trans entry),
     by rw [issued.valid.address,addr],authority,FarmPosted.fields cmd,pos,by rwa [← caller],
     ?_,?_,done,covered⟩,tag,request,decoded⟩
  · rw [← pay,FarmPosted.operation_authorized,ops]
  · rw [← pay]; rfl

def prepared (d : Policy n) (k : Nat) (prep : BrowserSubmission.Preparation) :=
  resolve d k (some prep.raw.scope.account) (some prep.stable.target.address)
    (some prep.stable.target.entrypoint) prep.payload

/-- A preceding browser delivery, including the exact named preparation.
    The alternatives in SignedBudget distinguish a key exposure, a hash
    collision and an exact call signed through a different route. -/
def Released (d : Policy n) (front : List (Step p n)) (k : Nat) (req : Accepted)
    (actor : Fin n) (r : Method) (i : Action) : Prop :=
  ∃ delivery sig, .send k (.browser delivery) ∈ events front ∧
    req.val = delivery.sent.req ∧ BrowserSubmission.Bound delivery sig ∧
    prepared d k delivery.prep = some (actor,r,i)

theorem origin (timed : MultiSigner.Timed d.users xs) (codec : p.fields k = BodyCodec.decode)
    (split : xs = front ++ .invoke x :: back) (tag : x.tag = some (k,req))
    (input : decode d k req.val.body = some (actor,r,i)) :
    SignedBudget.Alternative (MultiSigner.signer d.users k) (MultiSigner.project k front) req ∨
    Released d front k req actor r i := by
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

/-- For any successful nonempty invocation in the checked interval,
    identify its exact tag, request, payment, slot and signing source.
    The name and slot survive through the end of the interval. -/
theorem checked (initial : FarmPosted.Ready c start)
    (ok : scan (step d c) (clean start) (posted start.ledger xs) = some z)
    (timed : MultiSigner.Timed d.users xs) (codec : ∀ k, p.fields k = BodyCodec.decode)
    (split : xs = front ++ .invoke x :: back)
    (ran : Ledger.run x.inv.auth (ledger start.ledger front) x.inv.ops = some out)
    (active : x.inv.ops ≠ []) :
    ∃ s v a r actor i q req,
      FarmPosted.At c start s (ledger start.ledger front) ∧ v.ledger = out ∧
      Applied d c s x v a r actor i q ∧
      x.tag = some (a.ticket.key,req) ∧ a.ticket.request = req.val ∧
      decode d a.ticket.key req.val.body = some (actor,r,i) ∧
      (r ≠ .claim → amount i = some q ∧
        FarmBudget.Matches (price d a.ticket.key) ⟨r,actor,q,x.inv.auth⟩
          (x.project a.ticket.key)) ∧
      (∀ key, position i = some key → ∃ j, address v.positions key = some (actor,j) ∧
         address z.positions key = some (actor,j)) ∧
      (SignedBudget.Alternative (MultiSigner.signer d.users a.ticket.key)
        (MultiSigner.project a.ticket.key front) req ∨ Released d front a.ticket.key req actor r i) := by
  obtain ⟨u,b,first,one,last⟩ := PostedHistory.atCall ok split ran active
  obtain ⟨s,rfl,prefixEq,before⟩ := FarmPosted.linked first
  obtain ⟨ready,keep⟩ := before.preserved initial
  rw [← prefixEq] at ran
  obtain ⟨v,a,r,actor,i,q,req,rfl,paid,app,tag,same,input⟩ := dispatched ran one
  rw [← paid] at last
  obtain ⟨t,rfl,_,after⟩ := FarmPosted.linked (s := v) last
  have extend := (after.preserved (app.preserved ready).1).2
  obtain ⟨cost,owner⟩ := exactPayment app ready
  refine ⟨s,v,a,r,actor,i,q,req,⟨ready,keep,prefixEq⟩,paid,app,tag,same,input,?_,?_,
    origin timed (codec _) split tag input⟩
  · intro other
    refine ⟨cost other,req,MultiSigner.select_iff.mpr tag,?_⟩
    simp only [price,input,Option.bind_eq_bind,Option.bind_some,cost other]
    rfl
  · intro key named
    obtain ⟨j,registered⟩ := owner key named
    exact ⟨j,registered,extend _ _ registered⟩

end SoraSwap.FarmTicket
