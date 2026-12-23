/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PostedHistory
import SoraSwap.CoverExecution

/-!
Replay the five public writers of one initialized cover manager. Each
posted call must match a single approved transfer and its signed inputs.
Recheck the successful execution with the invocation's actual admission.

Assume an accurate opening book, stable configuration and controls, a
trusted height for each ticket, faithful resolution and the arithmetic
conditions of CoverExecution. Restrict the surrounding window separately
to exclude omitted state changes such as observation and expiry. Claimable
policies must already be ready in the opening book. The signer timeline
and source of those observations require separate evidence.
-/
namespace SoraSwap.CoverPosted
open CoverExecution (Config Controls State Call Sound History Preserved Payment)
open CoverExecution.Projection (move execute)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open AssetPermit (Approval)
open PostedHistory (Policy Batch Approved lookup lookup_iff batch posted scan)
open MultiSigner (Step ledger)

structure Manager (n : Nat) where
  address : String
  config : Config n
  controls : Controls n
  now : Ticket → Nat

inductive Route
  | fund | withdraw | buy | claim | push
  deriving DecidableEq

def Route.name : Route → String
  | .fund => "cover.policy_manager.fund_reserve"
  | .withdraw => "cover.policy_manager.withdraw_surplus"
  | .buy => "cover.policy_manager.register_policy"
  | .claim => "cover.policy_manager.route_claim"
  | .push => "cover.policy_manager.push_claim"

def Route.signature (r : Route) : AssetABI.Signature :=
  ⟨r.name, match r with
    | .fund => [⟨"amount",.quantity⟩]
    | .withdraw => [⟨"recipient",.account⟩,⟨"amount",.quantity⟩]
    | .buy => [⟨"lower_bound",.decimal⟩,⟨"upper_bound",.decimal⟩,⟨"payout_amount",.quantity⟩,
        ⟨"term_slots",.integer⟩,⟨"breach_duration_slots",.integer⟩,⟨"required_observations",.integer⟩,
        ⟨"covered_notional",.quantity⟩,⟨"premium_paid",.quantity⟩]
    | .claim | .push => [⟨"policy_id",.integer⟩]⟩

def routes : List Route := [.fund,.push,.buy,.claim,.withdraw]

def route (name : String) : Option Route := routes.find? fun r => decide (r.name = name)

theorem named (r : Route) : route r.name = some r := by cases r <;> decide +kernel

theorem coverage :
    (AssetSignatures.all.filter fun s => s.root.startsWith "cover.") =
      routes.map Route.signature := by decide +kernel

theorem signature {r : Route} {sig : AssetABI.Signature} (mem : sig ∈ AssetSignatures.all)
    (name : sig.root = r.name) : sig = r.signature := by
  have hit : sig ∈ AssetSignatures.all.filter (fun s => decide (s.root = r.name)) :=
    List.mem_filter.mpr ⟨mem,decide_eq_true name⟩
  have only : AssetSignatures.all.filter (fun s => decide (s.root = r.name)) = [r.signature] := by
    cases r <;> decide +kernel
  rwa [only,List.mem_singleton] at hit

/-- Preserve integer magnitudes exactly. Negative signed integers cannot
    be used as policy identifiers, observation counts or durations. -/
def natural (text : String) : Option Nat :=
  match AssetNumber.integer text with
  | some (.ofNat q) => some q
  | _ => none

theorem natural_exact {text : String} {q : Nat} :
    natural text = some q ↔ AssetNumber.integer text = some (q : Int) := by
  unfold natural
  cases AssetNumber.integer text with
  | none => simp
  | some i => cases i <;> simp <;> omega

def quantity (t : Ticket) (field : String) := (t.args.lookup field).bind AssetNumber.quantity
def decimal (t : Ticket) (field : String) := (t.args.lookup field).bind AssetNumber.decimal
def number (t : Ticket) (field : String) := (t.args.lookup field).bind natural

variable {n : Nat}

def read (ρ : Resolution n) (t : Ticket) : Route → Option (Call n)
  | .fund => do return .fund (← quantity t "amount")
  | .withdraw => do
    let recipient ← t.args.lookup "recipient"
    return .withdraw (← ρ.account recipient) (← quantity t "amount")
  | .buy => do
    let l ← decimal t "lower_bound"
    let h ← decimal t "upper_bound"
    let payout ← quantity t "payout_amount"
    let term ← number t "term_slots"
    let duration ← number t "breach_duration_slots"
    let required ← number t "required_observations"
    let notional ← quantity t "covered_notional"
    let premium ← quantity t "premium_paid"
    return .buy ⟨l,h,payout,term,duration,required,notional,premium⟩
  | .claim => do return .claim (← number t "policy_id") false
  | .push => do return .claim (← number t "policy_id") true

def Fields (ρ : Resolution n) (t : Ticket) : Route → Call n → Prop
  | .fund, .fund q => t.args.lookup "amount" = some (AssetNumber.magnitude q)
  | .withdraw, .withdraw dst q =>
    (∃ raw, t.args.lookup "recipient" = some raw ∧ ρ.account raw = some dst) ∧
    t.args.lookup "amount" = some (AssetNumber.magnitude q)
  | .buy, .buy a =>
    t.args.lookup "lower_bound" = some (AssetNumber.render a.lower) ∧
    t.args.lookup "upper_bound" = some (AssetNumber.render a.upper) ∧
    t.args.lookup "payout_amount" = some (AssetNumber.magnitude a.payout) ∧
    t.args.lookup "term_slots" = some (a.term : Int).repr ∧
    t.args.lookup "breach_duration_slots" = some (a.duration : Int).repr ∧
    t.args.lookup "required_observations" = some (a.required : Int).repr ∧
    t.args.lookup "covered_notional" = some (AssetNumber.magnitude a.notional) ∧
    t.args.lookup "premium_paid" = some (AssetNumber.magnitude a.premium)
  | .claim, .claim id false | .push, .claim id true =>
    t.args.lookup "policy_id" = some (id : Int).repr
  | _,_ => False

variable {t : Ticket} {field : String} {q : Nat} {ρ : Resolution n} {r : Route} {i : Call n}

private theorem qty (ok : quantity t field = some q) :
    t.args.lookup field = some (AssetNumber.magnitude q) := by
  obtain ⟨_,h,parse⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,_,_,_,_,eq⟩ := AssetNumber.quantity_exact parse
  rwa [eq]

private theorem dec {v : Int} (ok : decimal t field = some v) :
    t.args.lookup field = some (AssetNumber.render v) := by
  obtain ⟨_,h,parse⟩ := Option.bind_eq_some_iff.mp ok
  rwa [(AssetNumber.decimal_exact.mp parse).2]

private theorem num (ok : number t field = some q) :
    t.args.lookup field = some (q : Int).repr := by
  obtain ⟨_,h,parse⟩ := Option.bind_eq_some_iff.mp ok
  rwa [(AssetNumber.integer_exact.mp (natural_exact.mp parse)).2]

theorem fields (ok : read ρ t r = some i) : Fields ρ t r i := by
  cases r with
  | fund =>
    obtain ⟨_,h,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact qty h
  | withdraw =>
    obtain ⟨raw,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,account,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,amount,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨⟨raw,h,account⟩,qty amount⟩
  | buy =>
    obtain ⟨_,l,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,u,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,payout,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,term,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,duration,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,required,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,notional,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,premium,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact ⟨dec l,dec u,qty payout,num term,num duration,num required,qty notional,qty premium⟩
  | claim | push =>
    obtain ⟨_,id,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact num id

def transfer (c : Config n) (s : State n) (actor : Fin n) : Call n → Option (Ledger.Op n)
  | .fund q => some ⟨c.asset,.transfer actor c.vault q⟩
  | .withdraw dst q => some ⟨c.asset,.transfer c.vault dst q⟩
  | .buy a => some ⟨c.asset,.transfer actor c.vault a.premium⟩
  | .claim id _ => do
    let x ← CoverExecution.Projection.lookup s id
    return ⟨c.asset,.transfer c.vault x.owner x.terms.payout⟩
  | .observe .. | .expire .. => none

def step (d : Policy n) (c : Manager n) (s : State n) (b : Batch n) : Option (State n) := do
  let a ← lookup d b
  let r ← route b.name
  let actor ← d.resolve.account (d.users a.ticket.key).account
  let i ← read d.resolve a.ticket r
  let op ← transfer c.config s actor i
  if a.ticket.address = c.address ∧ b.ops = [op] then
    execute c.config c.controls (fun _ _ => true) s actor (c.now a.ticket) i
  else none

variable {d : Policy n} {c : Manager n} {s v start z : State n} {b : Batch n}
  {a : Approval n} {actor : Fin n}

theorem fund_step (look : lookup d b = some a) (name : b.name = Route.fund.name)
    (addr : a.ticket.address = c.address)
    (who : d.resolve.account (d.users a.ticket.key).account = some actor)
    (amount : (a.ticket.args.lookup "amount").bind AssetNumber.quantity = some q)
    (ops : b.ops = [⟨c.config.asset,.transfer actor c.config.vault q⟩]) :
    step d c s b = execute c.config c.controls (fun _ _ => true) s actor (c.now a.ticket) (.fund q) := by
  simp [step,look,name,named,who,read,quantity,amount,transfer,addr,ops]

variable {o : Ledger.Op n} {auth : Ledger.Admit n} {out : Ledger.State n} {now : Nat}

private theorem reauthorize (line : transfer c.config s actor i = some o)
    (ran : Ledger.run auth s.ledger [o] = some out) :
    execute c.config c.controls auth s actor now i =
      execute c.config c.controls (fun _ _ => true) s actor now i := by
  obtain ⟨_,one,_⟩ := Option.bind_eq_some_iff.mp ran
  have eq : Ledger.step auth s.ledger o = Ledger.step (fun _ _ => true) s.ledger o := by
    unfold Ledger.step
    rw [(Ledger.exact_step one).1]
  cases i with
  | observe | expire => contradiction
  | fund | withdraw | buy =>
    cases line
    simp only [execute,move,eq]
  | claim id push =>
    cases hit : CoverExecution.Projection.lookup s id with
    | none => simp [transfer,hit] at line
    | some x =>
      simp [transfer,hit] at line
      subst o
      simp only [execute,hit,Option.bind_some,move,eq]

private theorem paid (line : transfer c.config s actor i = some o)
    (ran : Ledger.run auth s.ledger [o] = some out)
    (exec : execute c.config c.controls auth s actor now i = some v) :
    v.ledger = out ∧ ∃ src dst q, o = ⟨c.config.asset,.transfer src dst q⟩ ∧
      Payment c.config s src dst q v.ledger := by
  have fromProjection : ∃ src dst q, o = ⟨c.config.asset,.transfer src dst q⟩ ∧
      move c.config auth s src dst q = some v.ledger := by
    cases i with
    | observe | expire => contradiction
    | fund q =>
      obtain ⟨_,_,moved,rfl⟩ := CoverExecution.funded exec
      exact ⟨actor,c.config.vault,q,(Option.some.inj line).symm,moved⟩
    | withdraw dst q =>
      obtain ⟨_,_,_,_,moved,rfl⟩ := CoverExecution.withdrawal exec
      exact ⟨c.config.vault,dst,q,(Option.some.inj line).symm,moved⟩
    | buy a =>
      obtain ⟨_,_,_,_,_,_,_,_,_,moved,rfl⟩ := CoverExecution.registration exec
      exact ⟨actor,c.config.vault,a.premium,(Option.some.inj line).symm,moved⟩
    | claim id push =>
      obtain ⟨x,found,_,_,_,_,_,_,moved,rfl⟩ := CoverExecution.claim exec
      simp [transfer,found] at line
      exact ⟨c.config.vault,x.owner,x.terms.payout,line.symm,moved⟩
  obtain ⟨src,dst,q,rfl,moved⟩ := fromProjection
  have pay := CoverExecution.payment moved
  rw [move,ite_eq_left pay.distinct] at moved
  rw [Ledger.run,moved] at ran
  exact ⟨Option.some.inj ran,src,dst,q,rfl,pay⟩

structure Applied (d : Policy n) (c : Manager n) (s : State n) (x : MultiSigner.Call n)
    (v : State n) (a : Approval n) (r : Route) (actor : Fin n) (i : Call n) : Prop where
  approved : Approved d (batch x) a
  entry : x.inv.entry.name = r.name
  signature : a.ticket.signature = r.signature
  address : a.ticket.fields "contract_address" = some c.address
  authority : (a.ticket.fields "authority").bind d.resolve.account = some actor
  fields : Fields d.resolve a.ticket r i
  payment : ∃ src dst q, x.inv.ops = [⟨c.config.asset,.transfer src dst q⟩] ∧
    transfer c.config s actor i = some ⟨c.config.asset,.transfer src dst q⟩ ∧
    Payment c.config s src dst q v.ledger
  executed : execute c.config c.controls x.inv.auth s actor (c.now a.ticket) i = some v

variable {x : MultiSigner.Call n}

theorem applied (ran : Ledger.run x.inv.auth s.ledger x.inv.ops = some out)
    (ok : step d c s (batch x) = some v) :
    v.ledger = out ∧ ∃ a r actor i, Applied d c s x v a r actor i := by
  obtain ⟨a,look,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,path,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨actor,who,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨i,input,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨o,line,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · rename_i valid
    have ops : x.inv.ops = [o] := valid.2
    rw [ops] at ran
    have exec := (reauthorize (now := c.now a.ticket) line ran).trans rest
    obtain ⟨eq,src,dst,q,rfl,pay⟩ := paid line ran exec
    obtain ⟨_,_,_,root,issued⟩ := lookup_iff.mp look
    unfold route at path
    have hit := List.find?_some path
    have name : (batch x).name = r.name := (of_decide_eq_true hit).symm
    exact ⟨eq,a,r,actor,i,lookup_iff.mp look,name,signature issued.valid.declared (root.trans name),
      by rw [issued.valid.address,valid.1],by rw [issued.valid.authority]; exact who,
      fields input,⟨src,dst,q,ops,line,pay⟩,exec⟩
  · contradiction

def At (c : Manager n) (start s : State n) (l : Ledger.State n) : Prop :=
  History c.config start s ∧ Preserved c.config start s ∧ s.ledger = l

theorem advance (d : Policy n) (c : Manager n) (start : State n) (initial : Sound c.config start)
    (s v : State n) (x : MultiSigner.Call n) (l t : Ledger.State n)
    (prior : At c start s l) (_ : x.inv.ops ≠ [])
    (ran : Ledger.run x.inv.auth l x.inv.ops = some t)
    (ok : step d c s (batch x) = some v) : At c start v t := by
  obtain ⟨hist,_,rfl⟩ := prior
  obtain ⟨same,a,_,actor,i,app⟩ := applied ran ok
  have next := hist.next c.controls x.inv.auth actor (c.now a.ticket) i
  simp only [CoverExecution.Projection.applyCall,app.executed,Option.getD_some] at next
  exact ⟨next,CoverExecution.accounting initial next,same⟩

variable {pop : SignerTimeline.Population} {xs : List (Step pop n)}

structure Checked (d : Policy n) (c : Manager n) (start : State n)
    (xs : List (Step pop n)) (z : State n) : Prop where
  closing : At c start z (ledger start.ledger xs)
  every : ∀ l r, xs = l ++ r →
    ∃ v, scan (step d c) start (posted start.ledger l) = some v ∧
      scan (step d c) v (posted (ledger start.ledger l) r) = some z ∧
      At c start v (ledger start.ledger l)
  each : ∀ l x r t, xs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger start.ledger l) x.inv.ops = some t → x.inv.ops ≠ [] →
    ∃ u v a route actor i, scan (step d c) start (posted start.ledger l) = some u ∧
      step d c u (batch x) = some v ∧ scan (step d c) v (posted t r) = some z ∧
      At c start u (ledger start.ledger l) ∧ At c start v t ∧
      Applied d c u x v a route actor i ∧ History c.config v z

theorem verified (initial : Sound c.config start)
    (ok : scan (step d c) start (posted start.ledger xs) = some z) :
    Checked d c start xs z := by
  have keep := fun {ys : List (Step pop n)} {w : State n}
      (eq : scan (step d c) start (posted start.ledger ys) = some w) =>
    PostedHistory.preserves (At c start) (advance d c start initial)
      ⟨.start,CoverExecution.accounting initial .start,rfl⟩ eq
  refine ⟨keep ok,?_,?_⟩
  · intro l r split
    obtain ⟨v,first,last⟩ := PostedHistory.cut ok split
    exact ⟨v,first,last,keep first⟩
  · intro l x r t split ran active
    obtain ⟨u,v,first,one,last⟩ := PostedHistory.atCall ok split ran active
    have before := keep first
    have after := advance d c start initial _ _ _ _ _ before active ran one
    have safe := after.2.1.sound
    have later := PostedHistory.preserves (At c v) (advance d c v safe)
      ⟨.start,CoverExecution.accounting safe .start,after.2.2⟩ last
    rw [← before.2.2] at ran
    obtain ⟨_,a,route,actor,i,app⟩ := applied ran one
    exact ⟨u,v,a,route,actor,i,first,one,last,before,after,app,later.1⟩

/-- After either claim route has paid, even the other route at a
    different height cannot pay the same policy again. -/
theorem Applied.no_replay {id : Nat} {push : Bool}
    (app : Applied d c s x v a r actor (.claim id push))
    (safe : Sound c.config s) (later : History c.config v z)
    (cfg : Controls n) (policy : Ledger.Admit n) (who : Fin n) (slot : Nat) (again : Bool) :
    execute c.config cfg policy z who slot (.claim id again) = none :=
  CoverExecution.no_replay safe app.executed later cfg policy who slot again

end SoraSwap.CoverPosted
