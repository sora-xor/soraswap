/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetScope
import SoraSwap.OperatorExecution

/-!
Public transfers for a fixed registry. Use an authenticated opening
book including pending withdrawals, previous heartbeats and every service
whose allocations share a vault. Unbond requests, heartbeat, registration
and delay changes end the interval. Heights and grants are supplied facts.
Deposits must not spend any existing allocations, including when the
payer also holds other services' fees or bonds.
-/
namespace SoraSwap.OperatorPosted
open OperatorExecution (Context Task Result Flow Receipt Right Service History Sound Solvent
  Preserved Stable available charged received owed paidBy paidTo forId increase paid collect)
open OperatorExecution.Projection (execute applyCall perform prepare move role)
open AssetIntent (Ticket)
open AssetPermit (Approval)
open AssetInstruction (Resolution)
open PostedHistory (Policy Batch Approved lookup lookup_iff batch posted scan)
open MultiSigner (Step ledger)

structure Manager (n m : Nat) where
  address : String
  tick : Ledger.Asset → Nat
  positive : ∀ a, 0 < tick a
  name : Fin m → String
  unique : ∀ i j, name i = name j → i = j
  now : Ticket → Nat
  assetOps : Ticket → Bool

structure State (n m : Nat) where
  book : OperatorExecution.State n m
  slot : Nat

variable {n m : Nat}

def State.ledger (s : State n m) := s.book.ledger

inductive Route
  | accrue | bond | claim | withdraw
  deriving DecidableEq

def Route.name : Route → String
  | .accrue => "operators.registry.accrue_fees"
  | .bond => "operators.registry.bond"
  | .claim => "operators.registry.claim_fees"
  | .withdraw => "operators.registry.withdraw_bond"

def Route.signature (r : Route) : AssetABI.Signature :=
  ⟨r.name, match r with
    | .accrue | .bond => [⟨"service",.name⟩,⟨"amount",.quantity⟩]
    | .claim | .withdraw => [⟨"service",.name⟩]⟩

def routes : List Route := [.accrue,.bond,.claim,.withdraw]

def route (name : String) : Option Route := routes.find? fun r => decide (r.name = name)

theorem named (r : Route) : route r.name = some r := by cases r <;> decide +kernel

theorem coverage :
    (AssetSignatures.all.filter fun s => s.root.startsWith "operators.") =
      routes.map Route.signature := by decide +kernel

theorem signature {r : Route} {sig : AssetABI.Signature} (mem : sig ∈ AssetSignatures.all)
    (name : sig.root = r.name) : sig = r.signature := by
  have hit : sig ∈ AssetSignatures.all.filter (fun s => decide (s.root = r.name)) :=
    List.mem_filter.mpr ⟨mem,decide_eq_true name⟩
  have only : AssetSignatures.all.filter (fun s => decide (s.root = r.name)) = [r.signature] := by
    cases r <;> decide +kernel
  rwa [only,List.mem_singleton] at hit

def identify (c : Manager n m) (t : Ticket) : Option (Fin m) := do
  let raw ← t.args.lookup "service"
  (List.finRange m).find? fun j => decide (c.name j = raw)

def quantity (t : Ticket) (field : String) := (t.args.lookup field).bind AssetNumber.quantity

def read (c : Manager n m) (t : Ticket) : Route → Option (Fin m × Task)
  | .accrue => do return (← identify c t,.accrue (← quantity t "amount"))
  | .bond => do return (← identify c t,.bond (← quantity t "amount"))
  | .claim => do return (← identify c t,.claim)
  | .withdraw => do return (← identify c t,.withdraw)

def context (c : Manager n m) (t : Ticket) (actor : Fin n) (auth : Ledger.Admit n) : Context n :=
  ⟨actor,c.now t,fun r => decide (r = .assetOps) && c.assetOps t,auth⟩

def payments : Flow n → List (Ledger.Op n)
  | .none => []
  | .deposit coin src dst q | .release coin src dst q => [⟨coin,.transfer src dst q⟩]

def free (s : State n m) : Flow n → Bool
  | .deposit coin src _ q => decide (owed s.book coin src + q ≤ s.ledger.balance coin src)
  | _ => true

def step (d : Policy n) (c : Manager n m) (s : State n m) (b : Batch n) : Option (State n m) := do
  let a ← lookup d b
  let r ← route b.name
  let actor ← d.resolve.account (d.users a.ticket.key).account
  let (id,i) ← read c a.ticket r
  if a.ticket.address = c.address ∧ s.slot ≤ c.now a.ticket then
    let out ← execute c.tick (context c a.ticket actor (fun _ _ => true)) s.book (.act id i)
    if b.ops = payments out.receipt.flow ∧ free s out.receipt.flow then
      some ⟨out.state,c.now a.ticket⟩
    else none
  else none

theorem scope {book : List (Approval n)} {users other : MultiSigner.Directory}
    (same : AssetScope.Agree book users other) (network : CanonicalRequest.Bytes) (ρ : Resolution n)
    (c : Manager n m) :
    step ⟨network,users,ρ,book⟩ c = step ⟨network,other,ρ,book⟩ c := by
  funext u b
  simp only [step,AssetScope.approval same network ρ]
  cases eq : lookup ⟨network,other,ρ,book⟩ b with
  | none => rfl
  | some y =>
    obtain ⟨_,_,_,_,issued⟩ := lookup_iff.mp eq
    simp only [Option.bind_eq_bind,Option.bind_some,(same y issued.record.1).1]

variable {c : Manager n m} {t : Ticket} {id : Fin m} {r : Route} {i : Task}

def Fields (t : Ticket) : Route → Task → Prop
  | .accrue,.accrue q | .bond,.bond q => t.args.lookup "amount" = some (AssetNumber.magnitude q)
  | .claim,.claim | .withdraw,.withdraw => True
  | _,_ => False

private theorem identified (ok : identify c t = some id) : t.args.lookup "service" = some (c.name id) := by
  obtain ⟨raw,found,parsed⟩ := Option.bind_eq_some_iff.mp ok
  have hit := List.find?_some parsed
  rwa [of_decide_eq_true hit]

private theorem qty {field : String} {q : Nat} (ok : quantity t field = some q) :
    t.args.lookup field = some (AssetNumber.magnitude q) := by
  obtain ⟨_,h,parse⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,_,_,_,_,eq⟩ := AssetNumber.quantity_exact parse
  rwa [eq]

theorem fields (ok : read c t r = some (id,i)) :
    t.args.lookup "service" = some (c.name id) ∧ Fields t r i := by
  cases r with
  | claim | withdraw =>
    obtain ⟨_,h,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact ⟨identified h,trivial⟩
  | bond | accrue =>
    obtain ⟨_,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,arg,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨identified h,qty arg⟩

variable {d : Policy n} {s v start z : State n m} {x : MultiSigner.Call n}
  {a : Approval n} {actor : Fin n} {out : Result n m} {l : Ledger.State n}

private theorem granted {other auth : Ledger.Admit n} {u v : Ledger.State n} {flow : Flow n}
    (paid : move other u flow = some v)
    (ran : Ledger.run auth u (payments flow) = some l) : v = l ∧ move auth u flow = some v := by
  cases flow with
  | none => cases paid; cases ran; exact ⟨rfl,rfl⟩
  | deposit coin src dst q | release coin src dst q =>
    rw [move] at paid ⊢
    split at paid
    · rename_i diff
      obtain ⟨mid,step,tail⟩ := Option.bind_eq_some_iff.mp ran
      have same : Ledger.step auth u ⟨coin,.transfer src dst q⟩ =
          Ledger.step other u ⟨coin,.transfer src dst q⟩ := by
        unfold Ledger.step
        rw [(Ledger.exact_step step).1,(Ledger.exact_step paid).1]
      have actual := same.trans paid
      cases Option.some.inj (actual.symm.trans step)
      exact ⟨Option.some.inj tail,by rw [ite_eq_left diff,actual]⟩
    · contradiction

theorem reauthorize {auth : Ledger.Admit n} {ctx : Context n}
    (ok : execute c.tick ctx s.book (.act id i) = some out)
    (ran : Ledger.run auth s.ledger (payments out.receipt.flow) = some l) :
    out.state.ledger = l ∧ execute c.tick {ctx with auth} s.book (.act id i) = some out := by
  obtain ⟨_,p,_,seen,plan,moved,rfl⟩ := OperatorExecution.acted ok
  obtain ⟨same,actual⟩ := granted moved ran
  have independent : prepare c.tick s.book.delay {ctx with auth} = prepare c.tick s.book.delay ctx := by
    funext y task
    cases task <;> rfl
  refine ⟨same,?_⟩
  simp only [execute,(OperatorExecution.authorized ok).1,ite_true,perform,seen,
    Option.bind_some,independent,plan,actual,Option.map_some]

structure Applied (d : Policy n) (c : Manager n m) (s : State n m) (x : MultiSigner.Call n)
    (v : State n m) (a : Approval n) (r : Route) (actor : Fin n) (id : Fin m)
    (i : Task) (out : Result n m) : Prop where
  approved : Approved d (batch x) a
  entry : x.inv.entry.name = r.name
  signature : a.ticket.signature = r.signature
  address : a.ticket.fields "contract_address" = some c.address
  authority : (a.ticket.fields "authority").bind d.resolve.account = some actor
  service : a.ticket.args.lookup "service" = some (c.name id)
  fields : Fields a.ticket r i
  monotone : s.slot ≤ c.now a.ticket
  payments : x.inv.ops = payments out.receipt.flow
  unallocated : free s out.receipt.flow = true
  executed : execute c.tick (context c a.ticket actor x.inv.auth) s.book (.act id i) = some out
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
      have ops : x.inv.ops = payments out.receipt.flow := matchOps.1
      rw [ops] at ran
      obtain ⟨same,actual⟩ := reauthorize (c := c) (s := s) exec ran
      obtain ⟨_,_,_,root,issued⟩ := lookup_iff.mp look
      unfold route at path
      have hit := List.find?_some path
      have name : (batch x).name = r.name := (of_decide_eq_true hit).symm
      exact ⟨same,a,r,actor,id,i,out,lookup_iff.mp look,name,
        signature issued.valid.declared (root.trans name),by rw [issued.valid.address,valid.1],
        by rw [issued.valid.authority]; exact who,(fields input).1,(fields input).2,valid.2,ops,
        matchOps.2,actual,rfl⟩
    · contradiction
  · contradiction

theorem Applied.unambiguous {y : MultiSigner.Call n} {w u : State n m} {b : Approval n}
    {j : Fin m} {who : Fin n} {f : Result n m} {route : Route} {task : Task} {other : Policy n}
    (first : Applied d c s x v a r actor id i out)
    (second : Applied other c w y u b route who j task f)
    (same : a.ticket.args.lookup "service" = b.ticket.args.lookup "service") :
    id = j :=
  c.unique _ _ (Option.some.inj (first.service.symm.trans (same.trans second.service)))

theorem Applied.no_request (app : Applied d c s x v a r actor id i out) (j : Fin m) :
    forId j (increase .pending) out.receipt = 0 := by
  obtain ⟨_,_,_,_,prep,_,rfl⟩ := OperatorExecution.acted app.executed
  have args := app.fields
  cases i with
  | request => cases r <;> contradiction
  | _ =>
    simp only [prepare] at prep
    split at prep
    · cases prep
      simp [forId,increase]
    · contradiction

/-- This guard concerns the actual incoming transfer only. It leaves
    the payer's own custodial obligations funded even with shared vaults. -/
theorem solvent {flow : Flow n} (held : Solvent s.book)
    (ok : free s flow = true)
    (net : ∀ a i, v.ledger.balance a i + owed s.book a i + charged a i flow =
      s.ledger.balance a i + owed v.book a i + received a i flow) :
    Solvent v.book := by
  intro coin wallet
  have prior := held coin wallet
  have margin : owed s.book coin wallet + charged coin wallet flow ≤ s.ledger.balance coin wallet := by
    cases flow with
    | none | release => exact prior
    | deposit a src dst q =>
      simp only [charged,OperatorExecution.amountAt]
      split
      · rename_i eq
        rw [eq.1,eq.2]
        exact of_decide_eq_true ok
      · exact prior
  have change := net coin wallet
  change owed v.book coin wallet ≤ v.ledger.balance coin wallet
  omega

def Ready (c : Manager n m) (s : State n m) : Prop :=
  Sound c.tick s.book ∧ Solvent s.book

/-- The operator model lists receipts newest first. No request can enter
    an interval, so pending rights only decrease on a withdrawal. -/
structure Segment (c : Manager n m) (s z : State n m) (rs : List (Receipt n m)) : Prop where
  history : History c.tick (fun _ _ => True) s.book rs z.book
  pending : ∀ j, (rs.map (forId j (increase .pending))).sum = 0

structure At (c : Manager n m) (start s : State n m) (l : Ledger.State n) : Prop where
  segment : ∃ rs, Segment c start s rs
  ready : Ready c s
  height : start.slot ≤ s.slot
  ledger : s.ledger = l

theorem advance (d : Policy n) (c : Manager n m) (start : State n m)
    (s v : State n m) (x : MultiSigner.Call n) (l t : Ledger.State n)
    (prior : At c start s l) (_ : x.inv.ops ≠ [])
    (ran : Ledger.run x.inv.auth l x.inv.ops = some t)
    (ok : step d c s (batch x) = some v) : At c start v t := by
  obtain ⟨⟨rs,hist,noNew⟩,⟨safe,held⟩,earlier,rfl⟩ := prior
  obtain ⟨same,a,_,actor,id,i,out,app⟩ := applied ran ok
  have next := hist.next (context c a.ticket actor x.inv.auth) (.act id i) trivial
  simp only [applyCall,app.executed,Option.getD_some] at next
  have kept := OperatorExecution.preserves c.positive safe app.executed
  have cash : Solvent v.book := solvent held app.unallocated (by rw [app.result]; exact kept.flow)
  rw [app.result] at same cash ⊢
  refine ⟨⟨out.receipt :: rs,next,?_⟩,⟨kept.sound,cash⟩,Nat.le_trans earlier app.monotone,same⟩
  intro j
  simp only [List.map_cons,List.sum_cons,app.no_request,noNew,Nat.add_zero]

variable {pop : SignerTimeline.Population} {xs : List (Step pop n)}

structure Checked (d : Policy n) (c : Manager n m) (start : State n m)
    (xs : List (Step pop n)) (z : State n m) : Prop where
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
      Applied d c u x v a route actor id i out ∧ (∃ rs, Segment c v z rs)

theorem verified (initial : Ready c start)
    (ok : scan (step d c) start (posted start.ledger xs) = some z) :
    Checked d c start xs z := by
  have keep := fun {ys : List (Step pop n)} {w : State n m}
      (eq : scan (step d c) start (posted start.ledger ys) = some w) =>
    PostedHistory.preserves (At c start) (advance d c start)
      ⟨⟨[],.start,fun _ => rfl⟩,initial,Nat.le_refl _,rfl⟩ eq
  refine ⟨keep ok,?_,?_⟩
  · intro l r split
    obtain ⟨v,first,last⟩ := PostedHistory.cut ok split
    exact ⟨v,first,last,keep first⟩
  · intro l x r t split ran active
    obtain ⟨u,v,first,one,last⟩ := PostedHistory.atCall ok split ran active
    have before := keep first
    have after := advance d c start _ _ _ _ _ before active ran one
    have ready := after.ready
    have later := PostedHistory.preserves (At c v) (advance d c v)
      ⟨⟨[],.start,fun _ => rfl⟩,ready,Nat.le_refl _,after.ledger⟩ last
    rw [← before.ledger] at ran
    obtain ⟨_,a,route,actor,id,i,out,app⟩ := applied ran one
    exact ⟨u,v,a,route,actor,id,i,out,first,one,last,before,after,app,later.segment⟩

/-- The independent pending and fee rights are reconciled at shared
    vaults as well as at distinct accounts. -/
theorem Segment.accounting {rs : List (Receipt n m)} (seg : Segment c s z rs) (initial : Ready c s) :
    Stable s.book z.book ∧ z.ledger.supply = s.ledger.supply ∧
    (∀ coin j, z.ledger.balance coin j + owed s.book coin j + paidBy coin j rs =
      s.ledger.balance coin j + owed z.book coin j + paidTo coin j rs) ∧
    (∀ j, available .pending z.book j + (rs.map (forId j (paid .pending))).sum =
      available .pending s.book j) ∧
    (∀ j, available .fees z.book j + (rs.map (forId j (paid .fees))).sum =
      available .fees s.book j + (rs.map (forId j (increase .fees))).sum) := by
  obtain ⟨_,stable,supply,flow⟩ := OperatorExecution.accounting c.positive initial.1 seg.history
  refine ⟨stable,supply,flow,?_,OperatorExecution.rights seg.history .fees⟩
  intro j
  simpa only [seg.pending,Nat.add_zero] using OperatorExecution.rights seg.history .pending j

theorem Applied.withdraw (app : Applied d c s x v a r actor id .withdraw out) (initial : Ready c s) :
    ∃ y, s.book.book id = some y ∧ actor = y.terms.owner ∧ y.funds.due ≤ c.now a.ticket ∧
      0 < y.funds.pending ∧ c.tick y.terms.bond ∣ y.funds.pending ∧
      available .pending v.book id = 0 ∧ y.terms.bondVault ≠ actor ∧
      x.inv.ops = [⟨y.terms.bond,.transfer y.terms.bondVault actor y.funds.pending⟩] := by
  obtain ⟨y,seen,who,due,pos,tick,zero,other,_⟩ := OperatorExecution.withdrawal initial.1 app.executed
  rw [app.result]
  refine ⟨y,seen,who,due,pos,tick,zero,other,?_⟩
  rw [app.payments]
  obtain ⟨_,_,_,old,prep,_,rfl⟩ := OperatorExecution.acted app.executed
  cases Option.some.inj (seen.symm.trans old)
  rw [prepare] at prep
  split at prep
  · cases prep; rfl
  · contradiction

theorem Applied.claim (app : Applied d c s x v a r actor id .claim out) (initial : Ready c s) :
    ∃ y, s.book.book id = some y ∧ actor = y.terms.owner ∧ y.funds.jailed = false ∧
      y.terms.minimum ≤ y.funds.bonded ∧ y.funds.healthy ∧ 0 < y.funds.fees ∧
      available .fees v.book id = 0 ∧ y.terms.feeVault ≠ actor ∧
      x.inv.ops = [⟨y.terms.fee,.transfer y.terms.feeVault actor y.funds.fees⟩] := by
  obtain ⟨y,seen,who,jail,min,healthy,pos,zero,other,_⟩ := OperatorExecution.fee_claim initial.1 app.executed
  rw [app.result]
  refine ⟨y,seen,who,jail,min,healthy,pos,zero,other,?_⟩
  rw [app.payments]
  obtain ⟨_,_,_,old,prep,_,rfl⟩ := OperatorExecution.acted app.executed
  cases Option.some.inj (seen.symm.trans old)
  rw [prepare] at prep
  split at prep
  · cases prep; rfl
  · contradiction

theorem Applied.bond {q : Nat} (app : Applied d c s x v a r actor id (.bond q) out) :
    ∃ y, s.book.book id = some y ∧ actor = y.terms.owner ∧ 0 < q ∧ actor ≠ y.terms.bondVault ∧
      (v.book.book id).map (fun y => y.funds.bonded) = some (y.funds.bonded + q) ∧
      x.inv.ops = [⟨y.terms.bond,.transfer actor y.terms.bondVault q⟩] ∧
      owed s.book y.terms.bond actor + q ≤ s.ledger.balance y.terms.bond actor := by
  obtain ⟨y,seen,who,pos,other,added,_⟩ := OperatorExecution.bonded app.executed
  rw [app.result]
  refine ⟨y,seen,who,pos,other,added,?_⟩
  rw [app.payments]
  obtain ⟨_,_,_,old,prep,_,rfl⟩ := OperatorExecution.acted app.executed
  cases Option.some.inj (seen.symm.trans old)
  rw [prepare] at prep
  split at prep
  · cases prep; exact ⟨rfl,of_decide_eq_true app.unallocated⟩
  · contradiction

theorem Applied.accrue {q : Nat} (app : Applied d c s x v a r actor id (.accrue q) out) :
    ∃ y, s.book.book id = some y ∧ 0 < q ∧ actor ≠ y.terms.feeVault ∧
      available .fees v.book id = y.funds.fees + q ∧
      x.inv.ops = [⟨y.terms.fee,.transfer actor y.terms.feeVault q⟩] ∧
      owed s.book y.terms.fee actor + q ≤ s.ledger.balance y.terms.fee actor := by
  obtain ⟨y,seen,pos,other,added,_⟩ := OperatorExecution.accrued app.executed
  rw [app.result]
  refine ⟨y,seen,pos,other,added,?_⟩
  rw [app.payments]
  obtain ⟨_,_,_,old,prep,_,rfl⟩ := OperatorExecution.acted app.executed
  cases Option.some.inj (seen.symm.trans old)
  rw [prepare] at prep
  split at prep
  · cases prep; exact ⟨rfl,of_decide_eq_true app.unallocated⟩
  · contradiction

/-- A fresh unbond request ends the interval, so a withdrawal can
    never recur. Fees can be collected again only after new accrual. -/
theorem Applied.no_withdrawal {rs : List (Receipt n m)}
    (app : Applied d c s x v a r actor id .withdraw out) (initial : Ready c s)
    (later : Segment c v z rs) (other : Context n) :
    execute c.tick other z.book (.act id .withdraw) = none := by
  rw [app.result] at later
  exact OperatorExecution.no_replay (r := .pending) c.positive initial.1 app.executed
    later.history (later.pending id) other

theorem Applied.no_claim {rs : List (Receipt n m)}
    (app : Applied d c s x v a r actor id .claim out) (initial : Ready c s)
    (later : Segment c v z rs) (nothing : (rs.map (forId id (increase .fees))).sum = 0)
    (other : Context n) : execute c.tick other z.book (.act id .claim) = none := by
  rw [app.result] at later
  exact OperatorExecution.no_replay (r := .fees) c.positive initial.1 app.executed
    later.history nothing other

end SoraSwap.OperatorPosted
