/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmJournal

/-!
Whole public farm calls, including the name-based position store, synchronization
and accrual. Rejected attempts discard the staged updates. See FARM_CALLS.md
for the host inputs and the boundary of the source correspondence.
-/
namespace SoraSwap.FarmCalls

open Staking.Farm (Farm Position sync accrue claim)
open Cohorts (updated)
open FarmLedger (Totals fresh move)
open FarmCustody (Venue Rows Funds History put reward)
open FarmJournal (Payment Trace operation)
open Ledger (State Admit)

variable {n : Nat}

abbrev Store (n : Nat) := List (String × Fin n × Position)

def rows (t : Store n) : Rows n := t.map Prod.snd

structure Site (n : Nat) where
  left : Store n
  position : Position
  right : Store n

def Site.write (site : Site n) (key : String) (owner : Fin n) (p : Position) : Store n :=
  site.left ++ (key,owner,p) :: site.right

theorem rows_write (c : Site n) (key : String) (x : Fin n) (p : Position) :
    rows (c.write key x p) = rows c.left ++ (x,p) :: rows c.right := by
  simp [rows,Site.write]

def find (key : String) : Store n → Option (Fin n × Site n)
  | [] => none
  | (k,x,p) :: rest =>
    if key = k then some (x,⟨[],p,rest⟩) else
      (find key rest).map fun r => (r.1,{r.2 with left := (k,x,p) :: r.2.left})

/-- The stable address counts slots from the tail, since registration prepends. -/
def address (t : Store n) (key : String) :=
  (find key t).map fun r => (r.1,r.2.right.length)

variable {t : Store n} {key : String} {x : Fin n} {c : Site n}

theorem located (hit : find key t = some (x,c)) : t = c.write key x c.position := by
  induction t generalizing c with
  | nil => contradiction
  | cons a t ih =>
    obtain ⟨k,y,p⟩ := a
    by_cases same : key = k
    · subst k
      simp [find] at hit
      obtain ⟨rfl,rfl⟩ := hit
      rfl
    simp only [find,ite_eq_right same,Option.map_eq_some_iff] at hit
    obtain ⟨⟨z,d⟩,tail,e⟩ := hit
    cases e
    exact congrArg ((k,y,p) :: ·) (ih tail)

private theorem address_cons (key k : String) (x : Fin n) (p : Position) (t : Store n) :
    address ((k,x,p) :: t) key =
      if key = k then some (x,t.length) else address t key := by
  unfold address
  by_cases h : key = k <;> simp [find,h,Function.comp_def]

private theorem address_write (c : Site n) (key k : String) (x : Fin n) (p q : Position) :
    address (c.write key x p) k = address (c.write key x q) k := by
  unfold Site.write
  induction c.left with
  | nil => simp [address_cons]
  | cons a l ih =>
    obtain ⟨name,y,r⟩ := a
    simp [address_cons,ih]

def Extends (a b : Store n) : Prop :=
  ∀ k old, address a k = some old → address b k = some old

def Unique (t : Store n) := (t.map Prod.fst).Nodup

structure Change (a b : Store n) : Prop where
  retained : Extends a b
  names : Unique a → Unique b

private theorem unchanged (t : Store n) : Change t t :=
  ⟨fun _ _ h => h,id⟩

private theorem update (hit : find key t = some (x,c)) (p : Position) :
    Change t (c.write key x p) := by
  constructor
  · intro k old h
    rw [located hit] at h
    rw [address_write _ _ _ _ _ c.position]
    exact h
  · rw [located hit]
    simp [Unique,Site.write]

theorem absent (miss : find key t = none) : key ∉ t.map Prod.fst := by
  induction t with
  | nil => simp
  | cons a t ih =>
    obtain ⟨k,y,p⟩ := a
    by_cases eq : key = k
    · simp [find,eq] at miss
    simp [find,eq] at miss
    simp [eq,ih miss]

private theorem insert (miss : find key t = none) (p : Position) :
    Change t ((key,x,p) :: t) := by
  constructor
  · intro k old h
    rw [address_cons]
    split
    · rename_i eq
      subst k
      simp [address,miss] at h
    · exact h
  · simp [Unique,absent miss]

inductive Action where
  | syncSlot
  | fundRewards (amount : Nat)
  | stake (key : String) (amount : Nat)
  | unstake (key : String) (amount : Nat)
  | claim (key : String)

structure Request (n : Nat) where
  height : Nat
  caller : Fin n
  auth : Admit n
  action : Action

structure Snapshot (n : Nat) where
  ledger : State n
  farm : Farm
  positions : Store n
  totals : Totals
  funds : Funds n
  payments : List (Payment n)

def initial (s : State n) (height : Nat) : Snapshot n :=
  ⟨s,⟨height,0,⟨0,0,0⟩⟩,[],⟨0,0,0,0,0,0⟩,fun _ => 0,[]⟩

def advance (v : Venue n) (s : Snapshot n) (height : Nat) :=
  sync s.farm height v.rate s.totals.stake 0

/-- Publish the staged state only after the transfer succeeds. -/
def post (v : Venue n) (s : Snapshot n) (y : Payment n) : Option (Snapshot n) :=
  if y.caller ≠ v.treasury ∧ 0 < y.amount then
    (Ledger.step y.auth s.ledger (operation v y)).map fun ledger =>
      {s with ledger, payments := s.payments ++ [y]}
  else none

def resize (s : Snapshot n) (f : Farm) (key : String) (x : Fin n)
    (c : Site n) (next : Nat) : Snapshot n :=
  let p := c.position
  let total := s.totals.stake
  {s with
    farm := {f with index := (accrue f.index total p).1},
    positions := c.write key x (updated f.index total p next),
    totals := move s.totals p.stake next}

def deposit (v : Venue n) (s : Snapshot n) (r : Request n)
    (key : String) (q : Nat) (c : Site n) :=
  post v (resize s (advance v s r.height) key r.caller c (c.position.stake + q))
    ⟨.stake,r.caller,q,r.auth⟩

def payout (v : Venue n) (s : Snapshot n) (r : Request n) (key : String) (c : Site n) :=
  let f := advance v s r.height
  let p := c.position
  let total := s.totals.stake
  let owed := updated f.index total p p.stake
  let q := reward v owed
  post v {s with
    farm := {f with index := (accrue f.index total p).1},
    positions := c.write key r.caller (claim owed v.tick),
    totals := {s.totals with distributed := s.totals.distributed + q}}
    ⟨.claim,r.caller,q,r.auth⟩

/-- Execute a whole mutating entry. The reward tick comes from the fixed
    asset scale. A top-up must also be transferable at that scale. -/
def attempt (v : Venue n) (s : Snapshot n) (r : Request n) : Option (Snapshot n) :=
  match r.action with
  | .syncSlot =>
    if s.farm.slot ≤ r.height then some {s with farm := advance v s r.height} else none
  | .fundRewards q =>
    if 0 < q ∧ s.farm.slot ≤ r.height ∧ v.tick ∣ q then
      post v {s with
        farm := sync s.farm r.height v.rate s.totals.stake q,
        totals := {s.totals with funded := s.totals.funded + q},
        funds := put s.funds r.caller q} ⟨.fund,r.caller,q,r.auth⟩
    else none
  | .stake k q =>
    if 0 < q ∧ s.farm.slot ≤ r.height then
      match find k s.positions with
      | none => deposit v s r k q ⟨[],fresh (advance v s r.height).index,s.positions⟩
      | some (owner,site) => if owner = r.caller then deposit v s r k q site else none
    else none
  | .unstake k q =>
    match find k s.positions with
    | none => none
    | some (owner,site) =>
      if owner = r.caller ∧ 0 < q ∧ s.farm.slot ≤ r.height ∧ q ≤ site.position.stake then
        post v (resize s (advance v s r.height) k r.caller site (site.position.stake - q))
          ⟨.unstake,r.caller,q,r.auth⟩
      else none
  | .claim k =>
    match find k s.positions with
    | none => none
    | some (owner,site) =>
      if owner = r.caller ∧ s.farm.slot ≤ r.height then payout v s r k site else none

def commit (v : Venue n) (s : Snapshot n) (r : Request n) := (attempt v s r).getD s

def run (v : Venue n) (s : Snapshot n) (requests : List (Request n)) :=
  requests.foldl (commit v) s

variable {v : Venue n} {i : State n} {s z : Snapshot n} {r : Request n}

/-- A different caller is rejected on all three named methods, including
    stake. The result also applies to registered positions with zero stake. -/
theorem nonOwner {j : Nat} (owned : address s.positions key = some (x,j))
    {caller : Fin n} (other : x ≠ caller) (v : Venue n) (height q : Nat) (auth : Admit n) :
    attempt v s ⟨height,caller,auth,.stake key q⟩ = none ∧
    attempt v s ⟨height,caller,auth,.unstake key q⟩ = none ∧
    attempt v s ⟨height,caller,auth,.claim key⟩ = none := by
  obtain ⟨⟨owner,c⟩,hit,e⟩ := Option.map_eq_some_iff.mp owned
  cases e
  simp [attempt,hit,other]

theorem refused (no : attempt v s r = none) (later : List (Request n)) :
    commit v s r = s ∧ run v s (r :: later) = run v s later := by
  simp [run,commit,no]

private theorem gate {P : Prop} [Decidable P] {a : Option (Snapshot n)}
    (ok : (if P then a else none) = some z) : P ∧ a = some z := by
  split at ok
  · exact ⟨by assumption,ok⟩
  · contradiction

private theorem posted {y : Payment n} (ok : post v s y = some z) :
    y.caller ≠ v.treasury ∧ 0 < y.amount ∧
    ∃ ledger, Ledger.step y.auth s.ledger (operation v y) = some ledger ∧
      z = {s with ledger, payments := s.payments ++ [y]} := by
  obtain ⟨⟨away,pos⟩,paid⟩ := gate ok
  obtain ⟨ledger,yes,eq⟩ := Option.map_eq_some_iff.mp paid
  exact ⟨away,pos,ledger,yes,eq.symm⟩

/-- For an intermediate sync or checkpoint the non-ledger fields can change
    before the call has emitted its payment. -/
def Evidence (v : Venue n) (i : State n) (s : Snapshot n) (f : Farm) (xs : Rows n) :=
  ∃ h : History v i s.ledger f xs s.totals s.funds, Trace v i h s.payments

abbrev Traced (v : Venue n) (i : State n) (s : Snapshot n) :=
  Evidence v i s s.farm (rows s.positions)

private theorem synced (past : Traced v i s) {height} (forward : s.farm.slot ≤ height) :
    Evidence v i s (advance v s height) (rows s.positions) := by
  obtain ⟨_,trace⟩ := past
  exact ⟨_,.advance height forward trace⟩

private theorem witness {ledger : State n} {f : Farm} {xs : Rows n} {a : Totals}
    {u : Funds n} {h : History v i ledger f xs a u} {ys : List (Payment n)}
    (trace : Trace v i h ys) : ∃ h : History v i ledger f xs a u, Trace v i h ys := ⟨h,trace⟩

private theorem deposit_ok {q : Nat}
    (past : Evidence v i s (advance v s r.height)
      (rows c.left ++ (r.caller,c.position) :: rows c.right))
    (ok : deposit v s r key q c = some z) : Traced v i z := by
  obtain ⟨away,pos,l,yes,rfl⟩ := posted ok
  obtain ⟨_,trace⟩ := past
  unfold Traced Evidence
  simp only [resize,rows_write]
  exact witness (.stake (rows c.left) (rows c.right) r.caller away c.position q pos trace r.auth yes)

private theorem payout_ok (past : Traced v i s) (hit : find key s.positions = some (r.caller,c))
    (forward : s.farm.slot ≤ r.height) (ok : payout v s r key c = some z) :
    Traced v i z ∧ Change s.positions z.positions := by
  obtain ⟨away,pos,l,yes,rfl⟩ := posted ok
  refine ⟨?_,update hit _⟩
  have active := synced past forward
  rw [located hit,rows_write] at active
  obtain ⟨_,trace⟩ := active
  unfold Traced Evidence
  simp only [rows_write]
  have accrued := Trace.accrueOnly (rows c.left) (rows c.right) r.caller c.position trace
  exact witness (.pay (rows c.left) (rows c.right) r.caller away _ pos accrued r.auth yes)

theorem successful (past : Traced v i s) (ok : attempt v s r = some z) :
    Traced v i z ∧ Change s.positions z.positions := by
  unfold attempt at ok
  cases action : r.action with
  | syncSlot =>
    rw [action] at ok
    obtain ⟨forward,eq⟩ := gate ok
    cases eq
    obtain ⟨_,p⟩ := past
    exact ⟨⟨_,.advance r.height forward p⟩,unchanged _⟩
  | fundRewards q =>
    rw [action] at ok
    obtain ⟨⟨pos,forward,aligned⟩,paid⟩ := gate ok
    obtain ⟨away,_,l,yes,rfl⟩ := posted paid
    obtain ⟨_,p⟩ := past
    exact ⟨⟨_,.fund r.height forward r.caller away q pos aligned p r.auth yes⟩,unchanged _⟩
  | stake k q =>
    rw [action] at ok
    obtain ⟨⟨_,forward⟩,paid⟩ := gate ok
    have active := synced past forward
    cases hit : find k s.positions with
    | none =>
      simp only [hit] at paid
      obtain ⟨away,_,l,_,rfl⟩ := posted paid
      obtain ⟨_,p⟩ := active
      exact ⟨deposit_ok ⟨_,.register r.caller away p⟩ paid,insert hit _⟩
    | some pair =>
      obtain ⟨owner,c⟩ := pair
      simp only [hit] at paid
      obtain ⟨same,yes⟩ := gate paid
      subst owner
      obtain ⟨_,_,_,_,rfl⟩ := posted yes
      rw [located hit,rows_write] at active
      exact ⟨deposit_ok active yes,update hit _⟩
  | unstake k q =>
    rw [action] at ok
    cases hit : find k s.positions with
    | none => simp [hit] at ok
    | some pair =>
      obtain ⟨owner,c⟩ := pair
      simp only [hit] at ok
      obtain ⟨⟨same,pos,forward,enough⟩,paid⟩ := gate ok
      subst owner
      obtain ⟨away,_,l,yes,rfl⟩ := posted paid
      refine ⟨?_,update hit _⟩
      have active := synced past forward
      rw [located hit,rows_write] at active
      obtain ⟨_,p⟩ := active
      unfold Traced Evidence
      simp only [resize,rows_write]
      exact witness (.unstake (rows c.left) (rows c.right) r.caller away c.position q pos
        enough p r.auth yes)
  | claim k =>
    rw [action] at ok
    cases hit : find k s.positions with
    | none => simp [hit] at ok
    | some pair =>
      obtain ⟨owner,c⟩ := pair
      simp only [hit] at ok
      obtain ⟨⟨same,forward⟩,yes⟩ := gate ok
      subst owner
      exact payout_ok past hit forward yes

/-- A successful first stake creates the caller's slot. An existing one
    stays at its old offset. Both become discoverable by the supplied name. -/
theorem registered {q height : Nat} {auth : Admit n}
    (ok : attempt v s ⟨height,x,auth,.stake key q⟩ = some z) :
    ∃ j, address z.positions key = some (x,j) := by
  simp only [attempt] at ok
  obtain ⟨_,paid⟩ := gate ok
  cases hit : find key s.positions with
  | none =>
    simp only [hit] at paid
    obtain ⟨_,_,_,_,rfl⟩ := posted paid
    exact ⟨s.positions.length,by simp [resize,Site.write,address_cons]⟩
  | some pair =>
    obtain ⟨owner,site⟩ := pair
    simp only [hit] at paid
    obtain ⟨same,yes⟩ := gate paid
    subst owner
    obtain ⟨_,_,_,_,rfl⟩ := posted yes
    exact ⟨site.right.length,(update hit _).retained _ _ (by simp [address,hit])⟩

theorem history (past : Traced v i s) (requests : List (Request n)) :
    let t := run v s requests
    Traced v i t ∧ Change s.positions t.positions := by
  induction requests generalizing s with
  | nil => exact ⟨past,unchanged _⟩
  | cons r rest ih =>
    have moved : Traced v i (commit v s r) ∧ Change s.positions (commit v s r).positions := by
      unfold commit
      cases hit : attempt v s r with
      | none => exact ⟨past,unchanged _⟩
      | some z => exact successful past hit
    obtain ⟨after,more⟩ := ih moved.1
    exact ⟨after,fun k old h => more.retained k old (moved.2.retained k old h),
      fun u => more.names (moved.2.names u)⟩

/-- All committed steps are induced by full methods, from initialization.
    This applies at every prefix, even if some attempts failed. -/
theorem traced (v : Venue n) (i : State n) (height : Nat) (requests : List (Request n)) :
    let t := run v (initial i height) requests
    Traced v i t ∧ Unique t.positions := by
  have start : Traced v i (initial i height) := ⟨_,.start height⟩
  obtain ⟨after,more⟩ := history start requests
  exact ⟨after,more.names (by simp [initial,Unique])⟩

theorem permanent (v : Venue n) (i : State n) (height : Nat) (before after : List (Request n)) :
    Extends (run v (initial i height) before).positions
      (run v (initial i height) (before ++ after)).positions := by
  have prior := (traced v i height before).1
  simp only [run,List.foldl_append]
  exact (history prior after).2.retained

open AssetAccess (Entry approved origins)
open FarmJournal (Bound Labels Roots)
open FarmCustody (heldBy book)
open Ledger (Asset)

structure Result (entries : List Entry) (labels : Labels) (v : Venue n) (i : State n)
    (s : Snapshot n) : Prop where
  traced : Traced v i s
  unique : Unique s.positions
  journal : FarmJournal.Result entries labels v i s.ledger s.totals s.payments
  wallet : ∀ (asset : Asset) (who : Fin n), who ≠ v.treasury →
    s.ledger.balance asset who +
      (if asset = v.principal then heldBy Position.stake who (rows s.positions) else 0) +
      (if asset = v.reward then s.funds who else 0) =
    i.balance asset who +
      (if asset = v.reward then heldBy Position.claimed who (rows s.positions) else 0)
  treasury : ∀ asset, s.ledger.balance asset v.treasury +
      (if asset = v.principal then s.totals.returned else 0) +
      (if asset = v.reward then s.totals.distributed else 0) =
    i.balance asset v.treasury + (if asset = v.principal then s.totals.deposited else 0) +
      (if asset = v.reward then s.totals.funded else 0)
  supply : ∀ asset, s.ledger.policy asset = i.policy asset ∧
    s.ledger.supply asset = i.supply asset ∧ (Ledger.Backed i → Ledger.Backed s.ledger)
  principal : v.principal ≠ v.reward → s.ledger.balance v.principal v.treasury =
    i.balance v.principal v.treasury + Cohorts.total (book (rows s.positions))
  protectedStake : s.totals.resizes < v.tick * Staking.Farm.scale →
    i.balance v.principal v.treasury + Cohorts.total (book (rows s.positions)) ≤
      s.ledger.balance v.principal v.treasury
  rewardReserve : s.totals.resizes < Staking.Farm.scale →
    i.balance v.reward v.treasury + s.farm.budget +
      FarmLedger.unpaid s.farm.index (book (rows s.positions)) +
      (if v.reward = v.principal then Cohorts.total (book (rows s.positions)) else 0) ≤
      s.ledger.balance v.reward v.treasury

def Checked (entries : List Entry) : Prop :=
  ∃ labels, Bound entries labels ∧
  ∀ {n : Nat} (v : Venue n) (i : State n) (height : Nat) (requests : List (Request n)),
    Result entries labels v i (run v (initial i height) requests)

theorem checked {entries : List Entry} (pass : approved entries)
    (roots : Roots (origins entries .transfer)) : Checked entries := by
  obtain ⟨labels,binding⟩ := FarmJournal.bind pass roots
  refine ⟨labels,binding,?_⟩
  intro n v i height requests
  obtain ⟨⟨h,trace⟩,unique⟩ := traced v i height requests
  exact ⟨⟨h,trace⟩,unique,FarmJournal.reconcile pass binding trace,
    FarmCustody.wallet h,FarmCustody.treasury h,FarmCustody.supply h,
    FarmCustody.principal h,FarmCustody.protectedStake h,FarmCustody.rewardReserve h⟩

end SoraSwap.FarmCalls
