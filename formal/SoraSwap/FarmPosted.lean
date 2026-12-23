/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetScope
import SoraSwap.FarmCalls

/-!
Relate a closed interval of approved farm transfers to FarmCalls. The
checker computes the payment and the new position book. Its input need
not contain a grant or the old payment log. The proof restores both,
using the actual grants in the posted invocations in order.
-/
namespace SoraSwap.FarmPosted
open AssetIntent (Ticket)
open AssetPermit (Approval)
open PostedHistory (Policy Batch Approved lookup lookup_iff batch posted scan)
open MultiSigner (Step ledger)
open FarmJournal (Method Payment operation)
open FarmCalls (Action Request Snapshot attempt Traced Unique Change Extends rows)
open FarmCustody (Venue book heldBy)
open Staking.Farm (Position)

structure Manager (n : Nat) where
  address : String
  venue : Venue n
  origin : Ledger.State n
  now : Ticket → Nat

def signature (r : Method) : AssetABI.Signature :=
  ⟨r.name, match r with
    | .claim => [⟨"position",.name⟩]
    | .fund => [⟨"amount",.quantity⟩]
    | .stake | .unstake => [⟨"position",.name⟩,⟨"amount",.quantity⟩]⟩

def routes : List Method := [.claim,.fund,.stake,.unstake]

def route (name : String) := routes.find? fun r => decide (r.name = name)

theorem named (r : Method) : route r.name = some r := by cases r <;> decide +kernel

theorem coverage :
    (AssetSignatures.all.filter fun s => s.root.startsWith "farms.") =
      routes.map signature := by decide +kernel

theorem declared {r : Method} {sig : AssetABI.Signature} (mem : sig ∈ AssetSignatures.all)
    (name : sig.root = r.name) : sig = signature r := by
  have hit : sig ∈ AssetSignatures.all.filter (fun s => decide (s.root = r.name)) :=
    List.mem_filter.mpr ⟨mem,decide_eq_true name⟩
  have only : AssetSignatures.all.filter (fun s => decide (s.root = r.name)) = [signature r] := by
    cases r <;> decide +kernel
  rwa [only,List.mem_singleton] at hit

def quantity (t : Ticket) (field : String) := (t.args.lookup field).bind AssetNumber.quantity

def read (t : Ticket) : Method → Option Action
  | .fund => do return .fundRewards (← quantity t "amount")
  | .stake => do return .stake (← t.args.lookup "position") (← quantity t "amount")
  | .unstake => do return .unstake (← t.args.lookup "position") (← quantity t "amount")
  | .claim => do return .claim (← t.args.lookup "position")

def Fields (t : Ticket) : Method → Action → Prop
  | .fund,.fundRewards q => t.args.lookup "amount" = some (AssetNumber.magnitude q)
  | .stake,.stake key q | .unstake,.unstake key q =>
    t.args.lookup "position" = some key ∧ t.args.lookup "amount" = some (AssetNumber.magnitude q)
  | .claim,.claim key => t.args.lookup "position" = some key
  | _,_ => False

variable {n : Nat} {t : Ticket} {q : Nat} {r : Method} {i : Action} {h : Nat}
  {actor : Fin n} {d : Policy n} {c : Manager n} {s u v z start : Snapshot n}
  {a : Approval n} {x : MultiSigner.Call n} {out : Ledger.State n}
  {auth : Ledger.Admit n} {y : Payment n} {venue : Venue n}

private theorem qty (ok : quantity t "amount" = some q) :
    t.args.lookup "amount" = some (AssetNumber.magnitude q) := by
  obtain ⟨_,h,parse⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,_,_,_,_,eq⟩ := AssetNumber.quantity_exact parse
  rwa [eq]

theorem fields (ok : read t r = some i) : Fields t r i := by
  cases r with
  | fund =>
    obtain ⟨_,h,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact qty h
  | stake | unstake =>
    obtain ⟨_,key,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,h,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨key,qty h⟩
  | claim =>
    obtain ⟨_,h,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact h

def clean (s : Snapshot n) : Snapshot n := {s with payments := []}

/-- Compare the full reward obligation directly with available funds.
    This check also covers the stake when the two assets coincide. -/
def Reserve (c : Manager n) (s : Snapshot n) : Prop :=
  let w := c.venue
  c.origin.balance w.reward w.treasury + s.farm.budget +
    FarmLedger.unpaid s.farm.index (book (rows s.positions)) +
    (if w.reward = w.principal then Cohorts.total (book (rows s.positions)) else 0) ≤
    s.ledger.balance w.reward w.treasury

instance (c : Manager n) (s : Snapshot n) : Decidable (Reserve c s) := by
  unfold Reserve
  infer_instance

def Ready (c : Manager n) (s : Snapshot n) :=
  Traced c.venue c.origin s ∧ Unique s.positions ∧ Reserve c s

theorem reserve (trace : Traced c.venue c.origin s)
    (small : s.totals.resizes < Staking.Farm.scale) : Reserve c s := by
  obtain ⟨hist,_⟩ := trace
  exact FarmCustody.rewardReserve hist small

theorem initial (c : Manager n) (height : Nat) :
    Ready c (FarmCalls.initial c.origin height) := by
  have start := FarmCalls.traced c.venue c.origin height []
  exact ⟨start.1,start.2,reserve start.1 (by change 0 < Staking.Farm.scale; decide)⟩

def step (d : Policy n) (c : Manager n) (s : Snapshot n) (b : Batch n) : Option (Snapshot n) := do
  let a ← lookup d b
  let r ← route b.name
  let actor ← d.resolve.account (d.users a.ticket.key).account
  let i ← read a.ticket r
  let v ← attempt c.venue (clean s) ⟨c.now a.ticket,actor,fun _ _ => true,i⟩
  let [y] := v.payments | none
  if a.ticket.address = c.address ∧ y.method = r ∧ y.caller = actor ∧
      b.ops = [operation c.venue y] ∧ Reserve c v then some (clean v) else none

theorem scope {approvals : List (Approval n)} {users other : MultiSigner.Directory}
    (same : AssetScope.Agree approvals users other) (network : CanonicalRequest.Bytes)
    (ρ : AssetInstruction.Resolution n) (c : Manager n) :
    step ⟨network,users,ρ,approvals⟩ c = step ⟨network,other,ρ,approvals⟩ c := by
  funext u b
  simp only [step,AssetScope.approval same network ρ]
  cases eq : lookup ⟨network,other,ρ,approvals⟩ b with
  | none => rfl
  | some a =>
    obtain ⟨_,_,_,_,issued⟩ := lookup_iff.mp eq
    simp only [Option.bind_eq_bind,Option.bind_some,(same a issued.record.1).1]

def authorized (y : Payment n) (auth : Ledger.Admit n) := {y with auth}

theorem operation_authorized (v : Venue n) (y : Payment n) (auth : Ledger.Admit n) :
    operation v (authorized y auth) = operation v y := rfl

def restore (s : Snapshot n) (ys : List (Payment n)) (y : Payment n) (auth : Ledger.Admit n) :=
  {s with payments := ys ++ [authorized y auth]}

private theorem post {p : Payment n}
    (ok : FarmCalls.post venue u p = some v) (empty : u.payments = [])
    (one : v.payments = [y]) (ran : Ledger.run auth u.ledger [operation venue y] = some out)
    (ys : List (Payment n)) :
    v.ledger = out ∧ 0 < y.amount ∧ y.caller ≠ venue.treasury ∧
    FarmCalls.post venue {u with payments := ys} (authorized p auth) = some (restore v ys y auth) := by
  unfold FarmCalls.post at ok
  split at ok
  · rename_i positive
    obtain ⟨l,posted,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    change u.payments ++ [p] = [y] at one
    rw [empty,List.nil_append] at one
    have peq := (List.cons.inj one).1
    subst y
    obtain ⟨t,paid,done⟩ := Option.bind_eq_some_iff.mp ran
    have same := SwapPosted.same_run
      (show Ledger.run p.auth u.ledger [operation venue p] = some l by
        rw [Ledger.run,posted]; rfl)
      (show Ledger.run auth u.ledger [operation venue p] = some t by
        rw [Ledger.run,paid]; rfl)
    subst t
    refine ⟨Option.some.inj done,positive.2,positive.1,?_⟩
    rw [FarmCalls.post,ite_eq_left (show (authorized p auth).caller ≠ venue.treasury ∧
      0 < (authorized p auth).amount from positive)]
    simp only [authorized,operation,Option.map_eq_some_iff]
    exact ⟨l,paid,rfl⟩
  · contradiction

private theorem gate {P : Prop} [Decidable P] {a : Option (Snapshot n)}
    (ok : (if P then a else none) = some v) : P ∧ a = some v := by
  split at ok
  · exact ⟨by assumption,ok⟩
  · contradiction

/-- Restore the actual grant and all earlier payments. The intermediate
    synchronization, owner lookup, index update and claim rounding are
    those of the complete named call. -/
theorem reauthorize
    (ok : attempt venue (clean s) ⟨h,actor,fun _ _ => true,i⟩ = some v)
    (one : v.payments = [y])
    (ran : Ledger.run auth s.ledger [operation venue y] = some out) :
    v.ledger = out ∧ 0 < y.amount ∧ y.caller ≠ venue.treasury ∧
    attempt venue s ⟨h,actor,auth,i⟩ = some (restore v s.payments y auth) := by
  cases i <;> simp only [attempt,clean,FarmCalls.deposit,FarmCalls.payout] at ok ⊢
  case syncSlot =>
    obtain ⟨_,eq⟩ := gate ok
    cases eq
    contradiction
  case fundRewards =>
    obtain ⟨allowed,paid⟩ := gate ok
    rw [ite_eq_left allowed]
    exact post paid rfl one ran s.payments
  case stake key amount =>
    obtain ⟨allowed,paid⟩ := gate ok
    rw [ite_eq_left allowed]
    cases found : FarmCalls.find key s.positions with
    | none =>
      simp only [found] at paid
      exact post paid rfl one ran s.payments
    | some pair =>
      obtain ⟨owner,site⟩ := pair
      simp only [found] at paid
      obtain ⟨same,hit⟩ := gate paid
      simp only [same,ite_true]
      exact post hit rfl one ran s.payments
  case unstake key amount =>
    cases found : FarmCalls.find key s.positions with
    | none => simp [found] at ok
    | some pair =>
      obtain ⟨owner,site⟩ := pair
      simp only [found] at ok
      obtain ⟨allowed,paid⟩ := gate ok
      simp only [ite_eq_left allowed]
      exact post paid rfl one ran s.payments
  case claim key =>
    cases found : FarmCalls.find key s.positions with
    | none => simp [found] at ok
    | some pair =>
      obtain ⟨owner,site⟩ := pair
      simp only [found] at ok
      obtain ⟨allowed,paid⟩ := gate ok
      simp only [ite_eq_left allowed]
      exact post paid rfl one ran s.payments

structure Applied (d : Policy n) (c : Manager n) (s : Snapshot n) (x : MultiSigner.Call n)
    (v : Snapshot n) (a : Approval n) (r : Method) (actor : Fin n) (i : Action) (q : Nat) : Prop where
  approved : Approved d (batch x) a
  entry : x.inv.entry.name = r.name
  signature : a.ticket.signature = FarmPosted.signature r
  address : a.ticket.fields "contract_address" = some c.address
  authority : (a.ticket.fields "authority").bind d.resolve.account = some actor
  fields : Fields a.ticket r i
  positive : 0 < q
  distinct : actor ≠ c.venue.treasury
  payment : x.inv.ops = [operation c.venue ⟨r,actor,q,x.inv.auth⟩]
  journal : v.payments = s.payments ++ [⟨r,actor,q,x.inv.auth⟩]
  executed : attempt c.venue s ⟨c.now a.ticket,actor,x.inv.auth,i⟩ = some v
  reserve : Reserve c v

theorem applied (ran : Ledger.run x.inv.auth s.ledger x.inv.ops = some out)
    (ok : step d c (clean s) (batch x) = some u) :
    ∃ v a r actor i q, clean v = u ∧ v.ledger = out ∧ Applied d c s x v a r actor i q := by
  obtain ⟨a,look,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,path,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨actor,who,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨i,input,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨v,exec,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · rename_i y one
    obtain ⟨⟨addr,method,caller,ops,covered⟩,eq⟩ := gate rest
    cases eq
    change x.inv.ops = [operation c.venue y] at ops
    rw [ops] at ran
    have staged : attempt c.venue (clean s) ⟨c.now a.ticket,actor,fun _ _ => true,i⟩ = some v := exec
    obtain ⟨same,pos,diff,done⟩ := reauthorize staged one ran
    obtain ⟨_,_,_,root,issued⟩ := lookup_iff.mp look
    unfold route at path
    have hit := List.find?_some path
    have name : (batch x).name = r.name := (of_decide_eq_true hit).symm
    have pay : authorized y x.inv.auth = ⟨r,actor,y.amount,x.inv.auth⟩ := by rw [← method,← caller]; rfl
    refine ⟨restore v s.payments y x.inv.auth,a,r,actor,i,y.amount,rfl,same,lookup_iff.mp look,name,
      declared issued.valid.declared (root.trans name),by rw [issued.valid.address,addr],
      by rw [issued.valid.authority]; exact who,fields input,pos,by rwa [← caller],?_,?_,done,covered⟩
    · rw [← pay,operation_authorized,ops]
    · rw [← pay]; rfl
  · contradiction

inductive Follow (d : Policy n) (c : Manager n) :
    Snapshot n → List (MultiSigner.Call n) → Snapshot n → Prop where
  | nil (s : Snapshot n) : Follow d c s [] s
  | next {s v z : Snapshot n} {x xs a r actor i q}
      (first : Applied d c s x v a r actor i q) (rest : Follow d c v xs z) :
      Follow d c s (x :: xs) z

variable {pop : SignerTimeline.Population} {xs : List (Step pop n)}
  {calls : List (MultiSigner.Call n)}

def committed (l : Ledger.State n) (xs : List (Step pop n)) :=
  EffectAudit.batches l (SignerAudit.inputs xs)

theorem linked (ok : scan (step d c) (clean s) (posted s.ledger xs) = some z) :
    ∃ v, clean v = z ∧ v.ledger = ledger s.ledger xs ∧ Follow d c s (committed s.ledger xs) v := by
  induction xs generalizing s with
  | nil => exact ⟨s,Option.some.inj ok,rfl,.nil _⟩
  | cons y ys ih =>
    cases y with
    | observe e =>
      cases e with
      | send j event => cases event <;> exact ih ok
      | _ => exact ih ok
    | invoke x =>
      change scan _ _ ((EffectAudit.batches _ (.invoke x :: SignerAudit.inputs ys)).map batch) = _ at ok
      change ∃ v, clean v = z ∧ v.ledger = ledger (Ledger.commit x.inv.auth s.ledger x.inv.ops) ys ∧
        Follow d c s (EffectAudit.batches s.ledger (.invoke x :: SignerAudit.inputs ys)) v
      simp only [EffectAudit.batches,Ledger.commit] at ok ⊢
      cases ran : Ledger.run x.inv.auth s.ledger x.inv.ops with
      | none =>
        rw [ran] at ok
        exact ih ok
      | some t =>
        by_cases zero : x.inv.ops = []
        · have h := ran
          rw [zero,Ledger.run] at h
          cases h
          simp only [zero,Option.getD_some,List.isEmpty_nil,ite_true] at ok ⊢
          exact ih ok
        · simp only [ran,List.isEmpty_iff,zero,ite_false,List.map_cons,scan,Option.getD_some] at ok ⊢
          obtain ⟨u,one,rest⟩ := Option.bind_eq_some_iff.mp ok
          obtain ⟨v,a,r,actor,i,q,eq,paid,app⟩ := applied ran one
          rw [← paid,← eq] at rest
          obtain ⟨w,final,closing,tail⟩ := ih (s := v) rest
          rw [paid] at closing tail
          exact ⟨w,final,closing,.next app tail⟩

theorem Applied.preserved (app : Applied d c s x v a r actor i q) (good : Ready c s) :
    Ready c v ∧ Extends s.positions v.positions := by
  obtain ⟨trace,change⟩ := FarmCalls.successful good.1 app.executed
  exact ⟨⟨trace,change.names good.2.1,app.reserve⟩,change.retained⟩

theorem Follow.preserved (hist : Follow d c s calls v) (good : Ready c s) :
    Ready c v ∧ Extends s.positions v.positions := by
  induction hist with
  | nil => exact ⟨good,fun _ _ prior => prior⟩
  | next app _ ih =>
    obtain ⟨after,first⟩ := app.preserved good
    obtain ⟨safe,tail⟩ := ih after
    exact ⟨safe,fun k old prior => tail _ _ (first k old prior)⟩

/-- Even after withdrawing every token, a registered position remains
    bound to its original account. -/
theorem Applied.permanent {key : String} {amount : Nat}
    (app : Applied d c s x v a r actor (.stake key amount) q)
    (good : Ready c s) (later : Follow d c v calls z) :
    ∃ j, FarmCalls.address z.positions key = some (actor,j) ∧
      ∀ (other : Fin n), actor ≠ other → ∀ slot grant qty,
        attempt c.venue z ⟨slot,other,grant,.stake key qty⟩ = none ∧
        attempt c.venue z ⟨slot,other,grant,.unstake key qty⟩ = none ∧
        attempt c.venue z ⟨slot,other,grant,.claim key⟩ = none := by
  obtain ⟨j,atStake⟩ := FarmCalls.registered app.executed
  have owned := (later.preserved (app.preserved good).1).2 _ _ atStake
  exact ⟨j,owned,fun _ away slot grant qty => FarmCalls.nonOwner owned away _ slot qty grant⟩

def At (c : Manager n) (start s : Snapshot n) (l : Ledger.State n) : Prop :=
  Ready c s ∧ Extends start.positions s.positions ∧ s.ledger = l

theorem At.accounting {l : Ledger.State n} (current : At c start s l) :
    let w := c.venue
    FarmLedger.Valid s.farm (book (rows s.positions)) s.totals ∧
    c.origin.balance w.principal w.treasury + s.totals.stake ≤ l.balance w.principal w.treasury ∧
    (∀ asset, l.policy asset = c.origin.policy asset ∧ l.supply asset = c.origin.supply asset ∧
      (Ledger.Backed c.origin → Ledger.Backed l)) ∧
    ∀ asset who, who ≠ w.treasury →
      l.balance asset who +
        (if asset = w.principal then heldBy Position.stake who (rows s.positions) else 0) +
        (if asset = w.reward then s.funds who else 0) =
      c.origin.balance asset who +
        (if asset = w.reward then heldBy Position.claimed who (rows s.positions) else 0) := by
  obtain ⟨⟨⟨hist,_⟩,_,covered⟩,_,rfl⟩ := current
  have valid := FarmLedger.valid (FarmCustody.projection hist)
  refine ⟨valid,?_,FarmCustody.supply hist,FarmCustody.wallet hist⟩
  rw [valid.stake]
  by_cases eq : c.venue.reward = c.venue.principal
  · simp only [Reserve,eq,ite_true] at covered
    omega
  · exact Nat.le_of_eq (FarmCustody.principal hist (Ne.symm eq)).symm

structure Checked (d : Policy n) (c : Manager n) (start : Snapshot n)
    (xs : List (Step pop n)) (z : Snapshot n) : Prop where
  closing : ∃ t, clean t = z ∧ At c start t (ledger start.ledger xs) ∧
    Follow d c start (committed start.ledger xs) t
  every : ∀ l r, xs = l ++ r →
    ∃ u t, scan (step d c) (clean start) (posted start.ledger l) = some (clean u) ∧
      At c start u (ledger start.ledger l) ∧
      Follow d c start (committed start.ledger l) u ∧
      Follow d c u (committed u.ledger r) t ∧ clean t = z
  each : ∀ l x r t, xs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger start.ledger l) x.inv.ops = some t → x.inv.ops ≠ [] →
    ∃ u v w a route actor i q, At c start u (ledger start.ledger l) ∧ At c start v t ∧
      Follow d c start (committed start.ledger l) u ∧ Applied d c u x v a route actor i q ∧
      Follow d c v (committed t r) w ∧ clean w = z

theorem verified (initial : Ready c start)
    (ok : scan (step d c) (clean start) (posted start.ledger xs) = some z) :
    Checked d c start xs z := by
  obtain ⟨t,eq,paid,hist⟩ := linked ok
  obtain ⟨ready,retained⟩ := hist.preserved initial
  refine ⟨⟨t,eq,⟨ready,retained,paid⟩,hist⟩,?_,?_⟩
  · intro l r split
    obtain ⟨u,first,last⟩ := PostedHistory.cut ok split
    obtain ⟨v,rfl,done,before⟩ := linked first
    obtain ⟨valid,change⟩ := before.preserved initial
    rw [← done] at last
    obtain ⟨w,final,_,after⟩ := linked last
    exact ⟨v,w,first,⟨valid,change,done⟩,before,after,final⟩
  · intro l x r t split ran active
    obtain ⟨u,v,first,one,last⟩ := PostedHistory.atCall ok split ran active
    obtain ⟨b,rfl,done,before⟩ := linked first
    obtain ⟨valid,change⟩ := before.preserved initial
    rw [← done] at ran
    obtain ⟨mid,a,method,actor,i,q,rfl,payment,app⟩ := applied ran one
    obtain ⟨next,kept⟩ := app.preserved valid
    rw [← payment] at last
    obtain ⟨w,final,_,after⟩ := linked last
    rw [payment] at after
    exact ⟨b,mid,w,a,method,actor,i,q,⟨valid,change,done⟩,
      ⟨next,fun k old h => kept k old (change k old h),payment⟩,before,app,after,final⟩

open Staking.Farm (accrue earned claim)
open FarmCalls (Site find)
variable {key : String} {site : Site n}

/-- Rewriting a named row preserves its location and account. -/
private theorem rewritten {ps : FarmCalls.Store n} (hit : find key ps = some (actor,site)) (p : Position) :
    find key (site.write key actor p) = some (actor,{site with position := p}) := by
  induction ps generalizing site with
  | nil => contradiction
  | cons row ps ih =>
    obtain ⟨k,x,r⟩ := row
    by_cases same : key = k
    · subst k
      simp [find] at hit
      obtain ⟨rfl,rfl⟩ := hit
      simp [Site.write,find]
    simp only [find,ite_eq_right same,Option.map_eq_some_iff] at hit
    obtain ⟨⟨owner,t⟩,seen,eq⟩ := hit
    cases eq
    change find key ((k,x,r) :: t.write key owner p) = _
    simp only [find,ite_eq_right same,ih seen,Option.map_some]

def owed (c : Manager n) (s : Snapshot n) (height : Nat) (p : Position) :=
  Cohorts.updated (FarmCalls.advance c.venue s height).index s.totals.stake p p.stake

theorem Applied.claimed (app : Applied d c s x v a .claim actor (.claim key) q) :
    ∃ p, find key s.positions = some (actor,p) ∧
      let due := owed c s (c.now a.ticket) p.position
      let next := claim due c.venue.tick
      q = FarmCustody.reward c.venue due ∧
      v.totals.distributed = s.totals.distributed + q ∧
      v.farm.slot = c.now a.ticket ∧
      find key v.positions = some (actor,{p with position := next}) ∧
      next.claimed = p.position.claimed + q ∧
      next.accrued + q = p.position.accrued +
        earned (FarmCalls.advance c.venue s (c.now a.ticket)).index p.position ∧
      next.accrued < c.venue.tick ∧ earned v.farm.index next = 0 := by
  have exec := app.executed
  simp only [attempt] at exec
  cases hit : find key s.positions with
  | none => simp [hit] at exec
  | some pair =>
    obtain ⟨owner,p⟩ := pair
    simp only [hit] at exec
    obtain ⟨⟨same,_⟩,pay⟩ := gate exec
    subst owner
    unfold FarmCalls.payout at pay
    obtain ⟨_,paid⟩ := gate pay
    obtain ⟨l,_,eq⟩ := Option.map_eq_some_iff.mp paid
    cases eq
    have amounts := (List.cons.inj (List.append_cancel_left app.journal)).1
    let f := FarmCalls.advance c.venue s (c.now a.ticket)
    let due := owed c s (c.now a.ticket) p.position
    have amount : FarmCustody.reward c.venue due = q := congrArg Payment.amount amounts
    subst q
    have rem := Staking.Farm.claim_exact due c.venue.tick c.venue.positive
    refine ⟨p,rfl,rfl,rfl,rfl,rewritten hit _,rfl,?_,rem.2.2.1,?_⟩
    · change (claim due c.venue.tick).accrued + FarmCustody.reward c.venue due = due.accrued
      have eq : (claim due c.venue.tick).claimed = due.claimed + FarmCustody.reward c.venue due := rfl
      have bound := rem.1
      omega
    · change earned (accrue f.index s.totals.stake p.position).1 (claim due c.venue.tick) = 0
      simp [due,owed,f,Cohorts.updated,claim,Staking.Farm.reset,earned]

theorem Applied.no_repeat (app : Applied d c s x v a .claim actor (.claim key) q)
    (grant : Ledger.Admit n) (who : Fin n) :
    attempt c.venue v ⟨c.now a.ticket,who,grant,.claim key⟩ = none := by
  obtain ⟨p,_,_,_,slot,hit,_,_,small,zero⟩ := app.claimed
  let next := claim (owed c s (c.now a.ticket) p.position) c.venue.tick
  have sync : (FarmCalls.advance c.venue v (c.now a.ticket)).index = v.farm.index := by
    simp [FarmCalls.advance,Staking.Farm.sync,Staking.Farm.emission,slot,Staking.Farm.advance]
  have no : FarmCustody.reward c.venue
      (Cohorts.updated (FarmCalls.advance c.venue v (c.now a.ticket)).index
        v.totals.stake next next.stake) = 0 := by
    change earned v.farm.index next = 0 at zero
    change next.accrued < c.venue.tick at small
    simp [FarmCustody.reward,Cohorts.updated,Staking.Farm.reset,accrue,sync,zero,
      Pricing.down,Nat.div_eq_of_lt small]
  simp only [attempt,hit]
  split
  · change FarmCalls.post c.venue _ ⟨.claim,who,FarmCustody.reward c.venue
      (Cohorts.updated (FarmCalls.advance c.venue v (c.now a.ticket)).index
        v.totals.stake next next.stake),grant⟩ = none
    simp [FarmCalls.post,no]
  · rfl

end SoraSwap.FarmPosted
