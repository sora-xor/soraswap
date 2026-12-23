/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetScope
import SoraSwap.EscrowJournal

/-!
One venue and custody allocation per history. Each posted batch has an
approval and an observed execution context. The host supplies the height,
AssetOps grant and authenticated trigger payload. A trigger ticket with an
empty argument list cannot establish the event ID or code by itself.
Names and account and asset resolutions are fixed over the interval.
-/
namespace SoraSwap.EscrowPosted
open EscrowExecution (Venue Context Call Result Covered Separate History closing)
open EscrowExecution.Projection (execute perform fund finish move resolve accept)
open EscrowJournal (leg record)
open AssetIntent (Ticket)
open AssetPermit (Approval)
open AssetInstruction (Resolution)
open PostedHistory (Policy Batch Approved lookup lookup_iff batch posted scan)
open MultiSigner (Step ledger)

structure Manager (n : Nat) where
  venue : Venue
  address : String
  config : Escrow.Config n
  identify : String → Option Nat
  name : Nat → String
  inverse : ∀ raw id, identify raw = some id → name id = raw
  now : Ticket → Nat
  event : Ticket → Option (String × Int)
  assetOps : Ticket → Bool

structure State (n : Nat) where
  book : Escrow.State n
  slot : Nat

variable {n : Nat}

def State.ledger (s : State n) := s.book.ledger

inductive Route
  | accept | cancelEscrow | trigger | openEscrow | refund | cancelIntent | fill | openIntent
  deriving DecidableEq

def Route.name : Route → String
  | .accept => "escrow.conditional_escrow.accept_escrow"
  | .cancelEscrow => "escrow.conditional_escrow.cancel_escrow"
  | .trigger => "escrow.conditional_escrow.native_by_call_settle"
  | .openEscrow => "escrow.conditional_escrow.open_escrow"
  | .refund => "escrow.conditional_escrow.refund_expired"
  | .cancelIntent => "intents.settlement_router.cancel_intent"
  | .fill => "intents.settlement_router.fill_intent"
  | .openIntent => "intents.settlement_router.open_intent"

def Route.venue : Route → Venue
  | .cancelIntent | .fill | .openIntent => .router
  | _ => .escrow

def Route.signature (r : Route) : AssetABI.Signature :=
  ⟨r.name, match r with
    | .accept => [⟨"escrow_id",.name⟩,⟨"condition_code",.integer⟩]
    | .cancelEscrow | .refund => [⟨"escrow_id",.name⟩]
    | .trigger => []
    | .openEscrow => [⟨"escrow_id",.name⟩,⟨"taker",.account⟩,⟨"asset",.asset⟩,
        ⟨"amount",.quantity⟩,⟨"expiry_slot",.integer⟩,⟨"condition_code",.integer⟩]
    | .cancelIntent => [⟨"intent_id",.name⟩]
    | .fill => [⟨"intent_id",.name⟩,⟨"amount_out",.quantity⟩]
    | .openIntent => [⟨"intent_id",.name⟩,⟨"input_asset",.asset⟩,⟨"output_asset",.asset⟩,
        ⟨"amount_in",.quantity⟩,⟨"min_out",.quantity⟩,⟨"solver_fee_bps",.integer⟩,
        ⟨"deadline_slot",.integer⟩,⟨"nonce",.integer⟩]⟩

def routes : List Route :=
  [.accept,.cancelEscrow,.trigger,.openEscrow,.refund,.cancelIntent,.fill,.openIntent]

def route (name : String) : Option Route := routes.find? fun r => decide (r.name = name)

def allowed (c : Manager n) (name : String) : Bool :=
  (route name).any fun r => decide (r.venue = c.venue)

theorem named (r : Route) : route r.name = some r := by cases r <;> decide +kernel

theorem coverage :
    (AssetSignatures.all.filter fun s => s.root.startsWith "escrow." || s.root.startsWith "intents.") =
      routes.map Route.signature := by decide +kernel

theorem signature {r : Route} {sig : AssetABI.Signature} (mem : sig ∈ AssetSignatures.all)
    (name : sig.root = r.name) : sig = r.signature := by
  have hit : sig ∈ AssetSignatures.all.filter (fun s => decide (s.root = r.name)) :=
    List.mem_filter.mpr ⟨mem,decide_eq_true name⟩
  have only : AssetSignatures.all.filter (fun s => decide (s.root = r.name)) = [r.signature] := by
    cases r <;> decide +kernel
  rwa [only,List.mem_singleton] at hit

def identify (c : Manager n) (t : Ticket) (field : String) := (t.args.lookup field).bind c.identify
def account (ρ : Resolution n) (t : Ticket) (field : String) := (t.args.lookup field).bind ρ.account
def asset (ρ : Resolution n) (t : Ticket) (field : String) := (t.args.lookup field).bind ρ.asset
def quantity (t : Ticket) (field : String) := (t.args.lookup field).bind AssetNumber.quantity
def integer (t : Ticket) (field : String) := (t.args.lookup field).bind AssetNumber.integer

def read (c : Manager n) (ρ : Resolution n) (t : Ticket) : Route → Option (Nat × Call n)
  | .accept => do return (← identify c t "escrow_id",.accept (← integer t "condition_code"))
  | .cancelEscrow => do return (← identify c t "escrow_id",.cancel)
  | .trigger => do
    let event ← c.event t
    return (← c.identify event.1,.trigger)
  | .openEscrow => do
    let id ← identify c t "escrow_id"
    let taker ← account ρ t "taker"
    let coin ← asset ρ t "asset"
    let amount ← quantity t "amount"
    let expiry ← integer t "expiry_slot"
    let code ← integer t "condition_code"
    return (id,.openEscrow taker coin amount expiry code)
  | .refund => do return (← identify c t "escrow_id",.refund)
  | .cancelIntent => do return (← identify c t "intent_id",.cancel)
  | .fill => do return (← identify c t "intent_id",.fill (← quantity t "amount_out"))
  | .openIntent => do
    let id ← identify c t "intent_id"
    let input ← asset ρ t "input_asset"
    let output ← asset ρ t "output_asset"
    let amount ← quantity t "amount_in"
    let minimum ← quantity t "min_out"
    let bps ← integer t "solver_fee_bps"
    let deadline ← integer t "deadline_slot"
    let nonce ← integer t "nonce"
    return (id,.openIntent input output amount minimum bps deadline nonce)

def context (c : Manager n) (t : Ticket) (actor : Fin n) (auth : Ledger.Admit n) : Context n :=
  ⟨actor,c.now t,c.assetOps t,(c.event t).bind (fun event => c.identify event.1),
    (c.event t).map Prod.snd,auth⟩

def step (d : Policy n) (c : Manager n) (s : State n) (b : Batch n) : Option (State n) := do
  let a ← lookup d b
  let r ← route b.name
  let actor ← d.resolve.account (d.users a.ticket.key).account
  let (id,i) ← read c d.resolve a.ticket r
  if a.ticket.address = c.address ∧ r.venue = c.venue ∧ s.slot ≤ c.now a.ticket then
    let out ← execute c.venue c.config (context c a.ticket actor (fun _ _ => true)) s.book id i
    if b.ops = record c.config out.state id then some ⟨out.state,c.now a.ticket⟩ else none
  else none

theorem scope {book : List (Approval n)} {users other : MultiSigner.Directory}
    (same : AssetScope.Agree book users other) (network : CanonicalRequest.Bytes) (ρ : Resolution n)
    (c : Manager n) :
    step ⟨network,users,ρ,book⟩ c = step ⟨network,other,ρ,book⟩ c := by
  funext u b
  simp only [step,AssetScope.approval same network ρ]
  cases eq : lookup ⟨network,other,ρ,book⟩ b with
  | none => rfl
  | some y =>
    obtain ⟨_,_,_,_,issued⟩ := lookup_iff.mp eq
    simp only [Option.bind_eq_bind,Option.bind_some,(same y issued.record.1).1]

variable {c : Manager n} {t : Ticket} {ρ : Resolution n} {r : Route} {id : Nat} {i : Call n}

def Name (c : Manager n) (t : Ticket) (field : String) (id : Nat) : Prop :=
  t.args.lookup field = some (c.name id) ∧ c.identify (c.name id) = some id

def Fields (c : Manager n) (ρ : Resolution n) (t : Ticket) (id : Nat) : Route → Call n → Prop
  | .accept,.accept code =>
    Name c t "escrow_id" id ∧ t.args.lookup "condition_code" = some code.repr
  | .cancelEscrow,.cancel | .refund,.refund => Name c t "escrow_id" id
  | .trigger,.trigger => ∃ code, c.event t = some (c.name id,code) ∧ c.identify (c.name id) = some id
  | .openEscrow,.openEscrow who coin q expiry code =>
    Name c t "escrow_id" id ∧
    (∃ raw, t.args.lookup "taker" = some raw ∧ ρ.account raw = some who) ∧
    (∃ raw, t.args.lookup "asset" = some raw ∧ ρ.asset raw = some coin) ∧
    t.args.lookup "amount" = some (AssetNumber.magnitude q) ∧
    t.args.lookup "expiry_slot" = some expiry.repr ∧ t.args.lookup "condition_code" = some code.repr
  | .cancelIntent,.cancel => Name c t "intent_id" id
  | .fill,.fill q => Name c t "intent_id" id ∧ t.args.lookup "amount_out" = some (AssetNumber.magnitude q)
  | .openIntent,.openIntent input output q minimum bps deadline nonce =>
    Name c t "intent_id" id ∧
    (∃ raw, t.args.lookup "input_asset" = some raw ∧ ρ.asset raw = some input) ∧
    (∃ raw, t.args.lookup "output_asset" = some raw ∧ ρ.asset raw = some output) ∧
    t.args.lookup "amount_in" = some (AssetNumber.magnitude q) ∧
    t.args.lookup "min_out" = some (AssetNumber.magnitude minimum) ∧
    t.args.lookup "solver_fee_bps" = some bps.repr ∧
    t.args.lookup "deadline_slot" = some deadline.repr ∧ t.args.lookup "nonce" = some nonce.repr
  | _,_ => False

private theorem identified {field : String} (ok : identify c t field = some id) :
    Name c t field id := by
  obtain ⟨raw,found,parsed⟩ := Option.bind_eq_some_iff.mp ok
  rw [← c.inverse raw id parsed] at found parsed
  exact ⟨found,parsed⟩

theorem unambiguous {field key : String} {u : Ticket} {j : Nat}
    (left : Name c t field id) (right : Name c u key j)
    (same : t.args.lookup field = u.args.lookup key) : id = j := by
  have name := Option.some.inj (left.1.symm.trans (same.trans right.1))
  exact Option.some.inj (left.2.symm.trans ((congrArg c.identify name).trans right.2))

private theorem qty {field : String} {q : Nat} (ok : quantity t field = some q) :
    t.args.lookup field = some (AssetNumber.magnitude q) := by
  obtain ⟨_,h,parse⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,_,_,_,_,eq⟩ := AssetNumber.quantity_exact parse
  rwa [eq]

private theorem num {field : String} {q : Int} (ok : integer t field = some q) :
    t.args.lookup field = some q.repr := by
  obtain ⟨_,h,parse⟩ := Option.bind_eq_some_iff.mp ok
  rwa [(AssetNumber.integer_exact.mp parse).2]

theorem fields (ok : read c ρ t r = some (id,i)) : Fields c ρ t id r i := by
  cases r with
  | cancelEscrow | refund | cancelIntent =>
    obtain ⟨_,h,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact identified h
  | accept | fill =>
    obtain ⟨_,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,arg,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    first | exact ⟨identified h,num arg⟩ | exact ⟨identified h,qty arg⟩
  | trigger =>
    obtain ⟨⟨raw,code⟩,event,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,named,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    have found : c.identify raw = some id := named
    rw [← c.inverse raw id found] at event found
    exact ⟨code,event,found⟩
  | openEscrow =>
    obtain ⟨_,h,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,who,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,coin,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,amount,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,expiry,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,code,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact ⟨identified h,Option.bind_eq_some_iff.mp who,Option.bind_eq_some_iff.mp coin,
      qty amount,num expiry,num code⟩
  | openIntent =>
    obtain ⟨_,h,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,input,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,output,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,amount,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,minimum,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,bps,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,deadline,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,nonce,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact ⟨identified h,Option.bind_eq_some_iff.mp input,Option.bind_eq_some_iff.mp output,
      qty amount,qty minimum,num bps,num deadline,num nonce⟩

section Grants
open Escrow (Config Row Offer)
open EscrowJournal (booked)

variable {auth other : Ledger.Admit n} {l u z : Ledger.State n}
  {coin : Ledger.Asset} {src dst : Fin n} {q : Nat} {rest : List (Ledger.Op n)}
  {ctx : Context n} {cfg : Config n} {before : Escrow.State n} {out : Result n}
  {row : Row n} {o : Offer n} {venue : Venue}

/-- The next grant is evaluated on the state left by the preceding leg.
    An omitted zero transfer consumes no grant. -/
private theorem next (paid : move other l coin src dst q = some u)
    (ran : Ledger.run auth l (leg coin src dst q ++ rest) = some z) :
    move auth l coin src dst q = some u ∧ Ledger.run auth u rest = some z := by
  by_cases h : q = 0
  · subst q
    simp [move] at paid
    subst u
    exact ⟨rfl,ran⟩
  · have positive := Nat.pos_of_ne_zero h
    have old := EscrowExecution.move_iff.mp paid
    rw [Escrow.Move,ite_eq_right h] at old
    rw [leg,ite_eq_right h] at ran
    obtain ⟨mid,step,tail⟩ := Option.bind_eq_some_iff.mp ran
    have same : Ledger.step auth l ⟨coin,.transfer src dst q⟩ =
        Ledger.step other l ⟨coin,.transfer src dst q⟩ := by
      unfold Ledger.step
      rw [(Ledger.exact_step step).1,(Ledger.exact_step old.2).1]
    have actual := same.trans old.2
    cases Option.some.inj (actual.symm.trans step)
    exact ⟨by simp [move,positive,old.1,actual],tail⟩

private theorem last (paid : move other l coin src dst q = some u)
    (ran : Ledger.run auth l (leg coin src dst q) = some z) :
    move auth l coin src dst q = some u :=
  (next (rest := []) paid (by rw [List.append_nil]; exact ran)).1

private theorem open_grant (owner : o.owner = ctx.actor) (ok : fund cfg ctx before id o = some out)
    (ran : Ledger.run auth before.ledger (record cfg out.state id) = some z) :
    fund cfg {ctx with auth} before id o = some out := by
  unfold fund at ok ⊢
  split at ok
  · rename_i fresh
    obtain ⟨_,paid,rfl⟩ := Option.map_eq_some_iff.mp ok
    simp only [record,Escrow.write,ite_true,booked,owner] at ran
    simp [fresh,last paid ran]
  · contradiction

private theorem accept_grant {code : Int} {triggered : Bool}
    (ok : accept cfg ctx before id row code triggered = some out)
    (ran : Ledger.run auth before.ledger (record cfg out.state id) = some z) :
    accept cfg {ctx with auth} before id row code triggered = some out := by
  unfold accept at ok ⊢
  split at ok
  · rename_i taker stored terms
    split at ok
    · rename_i valid
      obtain ⟨_,paid,rfl⟩ := Option.map_eq_some_iff.mp ok
      simp only [record,finish,Escrow.write,ite_true,booked,terms] at ran
      simp [valid.1,valid.2.1,valid.2.2,last paid ran]
      rfl
    · contradiction
  · contradiction

private theorem exit_grant (ok : resolve cfg ctx before id row i = some out)
    (ran : Ledger.run auth before.ledger (record cfg out.state id) = some z) :
    resolve cfg {ctx with auth} before id row i = some out := by
  cases i with
  | openEscrow | openIntent => contradiction
  | accept code => exact accept_grant (code := code) (triggered := false) ok ran
  | trigger =>
    obtain ⟨code,event,h⟩ := Option.bind_eq_some_iff.mp ok
    split at h
    · rename_i found
      simp [resolve,event,found]
      exact accept_grant h ran
    · contradiction
  | cancel =>
    rw [resolve] at ok
    split at ok
    · rename_i owner
      obtain ⟨_,paid,rfl⟩ := Option.map_eq_some_iff.mp ok
      simp only [record,finish,Escrow.write,ite_true,booked,owner] at ran
      simp [resolve,owner,last paid ran]
      rfl
    · contradiction
  | refund =>
    rw [resolve] at ok
    split at ok
    · rename_i taker code terms
      split at ok
      · rename_i valid
        obtain ⟨_,paid,rfl⟩ := Option.map_eq_some_iff.mp ok
        simp only [record,finish,Escrow.write,ite_true,booked] at ran
        simp [resolve,terms,valid.1,valid.2,last paid ran]
        rfl
      · contradiction
    · contradiction
  | fill amount =>
    simp only [resolve] at ok
    split at ok
    · rename_i output minimum bps nonce terms
      split at ok
      · rename_i valid
        obtain ⟨_,delivery,ok⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨_,net,ok⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨_,charge,rfl⟩ := Option.map_eq_some_iff.mp ok
        simp only [record,finish,Escrow.write,ite_true,booked,terms,List.append_assoc] at ran
        simp only [ne_eq,ite_not] at delivery
        obtain ⟨delivered,remaining⟩ := next delivery ran
        obtain ⟨settled,tail⟩ := next net remaining
        have charged := last charge tail
        simp only [resolve,terms]
        rw [ite_eq_left valid]
        simp only [ne_eq,ite_not,delivered,Option.bind_some,
          settled,charged,Option.map_some]
        rfl
      · contradiction
    · contradiction

theorem reauthorize (ok : execute venue cfg ctx before id i = some out)
    (ran : Ledger.run auth before.ledger (record cfg out.state id) = some z) :
    execute venue cfg {ctx with auth} before id i = some out := by
  obtain ⟨permission,valid,done⟩ := EscrowExecution.admitted ok
  rw [execute,ite_eq_left (show _ from And.intro permission valid)]
  by_cases close : closing i
  · obtain ⟨row,found,kind,empty,completed⟩ := EscrowExecution.selected close ok
    have paid := exit_grant completed ran
    cases i <;> first | contradiction |
      simp [perform,found,empty,EscrowExecution.Projection.status,kind,paid]
  · cases i with
    | openEscrow | openIntent =>
      rw [perform] at done
      split at done
      · rename_i good
        rw [perform,ite_eq_left good]
        exact open_grant rfl done ran
      · contradiction
    | _ => exact False.elim (close trivial)

end Grants

variable {d : Policy n} {s v start z : State n} {x : MultiSigner.Call n}
  {a : Approval n} {actor : Fin n} {out : Result n} {l : Ledger.State n}

structure Applied (d : Policy n) (c : Manager n) (s : State n) (x : MultiSigner.Call n)
    (v : State n) (a : Approval n) (r : Route) (actor : Fin n) (id : Nat)
    (i : Call n) (out : Result n) : Prop where
  approved : Approved d (batch x) a
  entry : x.inv.entry.name = r.name
  signature : a.ticket.signature = r.signature
  address : a.ticket.fields "contract_address" = some c.address
  authority : (a.ticket.fields "authority").bind d.resolve.account = some actor
  venue : r.venue = c.venue
  parsed : read c d.resolve a.ticket r = some (id,i)
  fields : Fields c d.resolve a.ticket id r i
  monotone : s.slot ≤ c.now a.ticket
  payments : x.inv.ops = record c.config out.state id
  executed : execute c.venue c.config (context c a.ticket actor x.inv.auth) s.book id i = some out
  result : v = ⟨out.state,c.now a.ticket⟩

theorem applied (ran : Ledger.run x.inv.auth s.ledger x.inv.ops = some l)
    (ok : step d c s (batch x) = some v) :
    v.ledger = l ∧ ∃ a r actor id i out, Applied d c s x v a r actor id i out := by
  obtain ⟨a,look,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,path,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨actor,who,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨id,i⟩,input,rest⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at rest
  split at rest
  · rename_i valid
    obtain ⟨out,exec,rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · rename_i matchOps
      cases rest
      have ops : x.inv.ops = record c.config out.state id := matchOps
      rw [ops] at ran
      have actual : execute c.venue c.config (context c a.ticket actor x.inv.auth)
          s.book id i = some out := reauthorize exec ran
      have eq := EscrowJournal.saved (EscrowExecution.refinement actual)
      obtain ⟨_,_,_,root,issued⟩ := lookup_iff.mp look
      unfold route at path
      have hit := List.find?_some path
      have name : (batch x).name = r.name := (of_decide_eq_true hit).symm
      exact ⟨Option.some.inj (eq.symm.trans ran),a,r,actor,id,i,out,lookup_iff.mp look,name,
        signature issued.valid.declared (root.trans name),by rw [issued.valid.address,valid.1],
        by rw [issued.valid.authority]; exact who,valid.2.1,input,fields input,valid.2.2,ops,actual,rfl⟩
    · contradiction
  · contradiction

theorem Applied.routed (app : Applied d c s x v a r actor id i out) :
    EscrowJournal.Route c.venue i x.inv.entry.name := by
  have name : EscrowJournal.name c.venue i = r.name := by
    rw [← app.venue]
    have args := app.fields
    cases r <;> cases i <;> first | rfl | contradiction
  rw [app.entry,← name]
  exact EscrowJournal.routed app.executed

def Ready (c : Manager n) (s : State n) : Prop :=
  Escrow.Sound c.config s.book ∧ Covered c.config s.book ∧ Separate c.config s.book

def At (c : Manager n) (start s : State n) (l : Ledger.State n) : Prop :=
  History c.venue c.config start.book s.book ∧ Ready c s ∧
  start.slot ≤ s.slot ∧ s.ledger.supply = start.ledger.supply ∧ s.ledger = l

theorem advance (d : Policy n) (c : Manager n) (start : State n) (initial : Ready c start)
    (s v : State n) (x : MultiSigner.Call n) (l t : Ledger.State n)
    (prior : At c start s l) (_ : x.inv.ops ≠ [])
    (ran : Ledger.run x.inv.auth l x.inv.ops = some t)
    (ok : step d c s (batch x) = some v) : At c start v t := by
  obtain ⟨hist,_,earlier,_,rfl⟩ := prior
  obtain ⟨same,a,_,actor,id,i,out,app⟩ := applied ran ok
  have next := hist.next (context c a.ticket actor x.inv.auth) id i
  simp only [EscrowExecution.Projection.applyCall,app.executed,Option.map_some,Option.getD_some] at next
  have run := EscrowExecution.run next
  obtain ⟨safe,supply⟩ := Escrow.conservation initial.1 run
  rw [app.result] at same ⊢
  exact ⟨next,⟨safe,EscrowExecution.custody initial.1 initial.2.1 initial.2.2 run⟩,
    Nat.le_trans earlier app.monotone,supply,same⟩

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
    ∃ u v a route actor id i out, scan (step d c) start (posted start.ledger l) = some u ∧
      step d c u (batch x) = some v ∧ scan (step d c) v (posted t r) = some z ∧
      At c start u (ledger start.ledger l) ∧ At c start v t ∧
      Applied d c u x v a route actor id i out ∧ History c.venue c.config v.book z.book

theorem verified (initial : Ready c start)
    (ok : scan (step d c) start (posted start.ledger xs) = some z) :
    Checked d c start xs z := by
  have keep := fun {ys : List (Step pop n)} {w : State n}
      (eq : scan (step d c) start (posted start.ledger ys) = some w) =>
    PostedHistory.preserves (At c start) (advance d c start initial)
      ⟨.start,initial,Nat.le_refl _,rfl,rfl⟩ eq
  refine ⟨keep ok,?_,?_⟩
  · intro l r split
    obtain ⟨v,first,last⟩ := PostedHistory.cut ok split
    exact ⟨v,first,last,keep first⟩
  · intro l x r t split ran active
    obtain ⟨u,v,first,one,last⟩ := PostedHistory.atCall ok split ran active
    have before := keep first
    have after := advance d c start initial _ _ _ _ _ before active ran one
    have ready := after.2.1
    have later := PostedHistory.preserves (At c v) (advance d c v ready)
      ⟨.start,ready,Nat.le_refl _,rfl,after.2.2.2.2⟩ last
    rw [← before.2.2.2.2] at ran
    obtain ⟨_,a,route,actor,id,i,out,app⟩ := applied ran one
    exact ⟨u,v,a,route,actor,id,i,out,first,one,last,before,after,app,later.1⟩

/-- Even a different caller and competing exit route cannot pay again.
    This excludes reuse of a completed ID for a new deposit as well. -/
theorem Applied.no_replay (app : Applied d c s x v a r actor id i out) (exit : closing i)
    (later : History c.venue c.config v.book z.book) (other : Context n) (action : Call n) :
    execute c.venue c.config other z.book id action = none := by
  rw [app.result] at later
  exact EscrowExecution.no_replay exit app.executed later other action

/-- A direct acceptance checks the taker's authority. A trigger instead
    uses the independently authenticated event but pays the recorded taker. -/
theorem Applied.trigger (app : Applied d c s x v a .trigger actor id .trigger out) :
    ∃ o opened taker, ∃ code : Nat,
      c.event a.ticket = some (c.name id,(code : Int)) ∧ c.identify (c.name id) = some id ∧
      s.book.book id = some ⟨o,opened,none⟩ ∧ o.kind = .escrow taker code ∧
      (o.expiry = 0 ∨ c.now a.ticket ≤ o.expiry) ∧
      v.book.book id = some ⟨o,opened,some ⟨actor,c.now a.ticket,.accepted code true⟩⟩ ∧
      x.inv.ops = leg o.asset c.config.custody taker o.amount := by
  obtain ⟨o,opened,taker,code,found,terms,_,event,live,stored,_⟩ :=
    EscrowExecution.trigger_payment app.executed
  obtain ⟨raw,seen,matched⟩ := app.fields
  have eq : raw = (code : Int) := by simpa [context,seen] using event
  subst raw
  rw [app.result]
  exact ⟨o,opened,taker,code,seen,matched,found,terms,live,stored,
    by simp only [app.payments,record,stored,EscrowJournal.booked,terms]⟩

/-- Output delivery is omitted on self-fill. Fees are rounded down
    to a multiple of the input asset's tick, with zero legs omitted. -/
theorem Applied.fill {q : Nat} (app : Applied d c s x v a .fill actor id (.fill q) out)
    (safe : Ready c s) :
    ∃ o opened output minimum bps nonce cost,
      s.book.book id = some ⟨o,opened,none⟩ ∧ o.kind = .intent output minimum bps nonce ∧
      v.book.book id = some ⟨o,opened,some ⟨actor,c.now a.ticket,.filled q cost⟩⟩ ∧
      actor ≠ c.config.custody ∧ minimum ≤ q ∧ c.now a.ticket ≤ o.expiry ∧ c.config.tick output ∣ q ∧
      cost = Escrow.fee c.config o bps ∧ cost ≤ o.amount ∧ o.amount - cost + cost = o.amount ∧
      c.config.tick o.asset ∣ cost ∧ c.config.tick o.asset ∣ (o.amount - cost) ∧
      x.inv.ops = leg output actor o.owner (if actor = o.owner then 0 else q) ++
        leg o.asset c.config.custody actor (o.amount - cost) ++
        leg o.asset c.config.custody c.config.fees cost ∧
      (∀ j, v.ledger.balance o.asset j + (if j = c.config.custody then o.amount else 0) =
        s.ledger.balance o.asset j + (if j = actor then o.amount - cost else 0) +
          (if j = c.config.fees then cost else 0)) ∧
      (∀ j, v.ledger.balance output j + (if j = actor then q else 0) =
        s.ledger.balance output j + (if j = o.owner then q else 0)) := by
  obtain ⟨o,opened,output,minimum,bps,nonce,cost,found,terms,stored,
      other,price,live,tick,fee,cap,total,fees,net,flows⟩ :=
    EscrowExecution.fill safe.1 app.executed
  rw [app.result]
  exact ⟨o,opened,output,minimum,bps,nonce,cost,found,terms,stored,
    other,price,live,tick,fee,cap,total,fees,net,
    by simp only [app.payments,record,stored,EscrowJournal.booked,terms]; rfl,flows⟩

end SoraSwap.EscrowPosted
