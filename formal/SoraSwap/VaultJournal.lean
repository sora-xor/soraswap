/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.VaultRelease
import SoraSwap.AssetReplay

/-!
Connect the three projected VaultManager entrypoints to the principal
journal. Attempts may have different callers, request tags, grants and
elapsed slots. The vault configuration and ledger are fixed between calls
except for time and the calls themselves. Tags record supplied associations.
They do not authenticate the caller or prove the user's intent.
-/
namespace SoraSwap.VaultJournal

open AssetAccess (Entry Reach approved origins origins_iff)
open SignedHistory (Row log)
open Vault (State Config Event)
open VaultExecution (Call commit)
open VaultExecution.Projection (execute)

variable {n m : Nat}

structure Roots where
  deposit : Entry
  request : Entry
  claim : Entry

structure Linked (bundle : List Entry) (r : Roots) : Prop where
  deposit : r.deposit ∈ bundle
  request : r.request ∈ bundle
  claim : r.claim ∈ bundle
  depositName : r.deposit.name = "vaults.manager.deposit"
  requestName : r.request.name = "vaults.manager.request_redeem"
  claimName : r.claim.name = "vaults.manager.claim_redeem"
  paid : Reach r.deposit.plan .transfer
  minted : Reach r.deposit.plan .mint
  burned : Reach r.request.plan .burn
  released : Reach r.claim.plan .transfer

def root (r : Roots) : Call m → Entry
  | .deposit .. => r.deposit
  | .request .. => r.request
  | .claim .. => r.claim

/-- Preserve proposed instructions even when a later ledger check fails.
    Rejection before reaching the ledger proposes no instructions. -/
def queue (c : Config n) (s : State n m) (a : Fin n) : Call m → List (Ledger.Op n)
  | .deposit q =>
    if q > 0 ∧ a ≠ c.custody then
      [⟨c.underlying, .transfer a c.custody q⟩, ⟨c.share, .mint a q⟩]
    else []
  | .request id q =>
    if (s.request id).isNone ∧ q > 0 ∧ s.shares ≥ q ∧ q % Vault.quantum c = 0 then
      [⟨c.share, .burn a q⟩]
    else []
  | .claim id =>
    match s.request id with
    | none => []
    | some r =>
      if r.owner = a ∧ ((s.status id = .waiting ∧ r.due ≤ s.slot) ∨ s.status id = .ready) then
        [⟨c.underlying, .transfer c.custody a r.amount⟩]
      else []

/-- Reconstruct the expected postings from successful vault events alone. -/
def postings (c : Config n) : Event n m → List (Ledger.Op n)
  | .deposit a q => [⟨c.underlying, .transfer a c.custody q⟩, ⟨c.share, .mint a q⟩]
  | .request a _ q => [⟨c.share, .burn a q⟩]
  | .claim a _ q => [⟨c.underlying, .transfer c.custody a q⟩]
  | _ => []

variable {bundle : List Entry} {r : Roots} {c : Config n} {s t : State n m}
  {a : Fin n} {k : Call m} {auth : Ledger.Admit n} {e : Event n m}

theorem proposed (link : Linked bundle r) (c : Config n) (s : State n m) (a : Fin n)
    (k : Call m) :
    root r k ∈ bundle ∧ ∀ op ∈ queue c s a k,
      Reach (root r k).plan (AssetTrace.kind op.action) := by
  cases k with
  | deposit =>
    refine ⟨link.deposit, ?_⟩
    simp only [queue,root]
    split
    · intro op mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · exact link.paid
      · exact link.minted
    · simp
  | request =>
    refine ⟨link.request, ?_⟩
    simp only [queue,root]
    split <;> simp [AssetTrace.kind,link.burned]
  | claim =>
    refine ⟨link.claim, ?_⟩
    simp only [queue,root]
    split
    · simp
    · split <;> simp [AssetTrace.kind,link.released]

theorem success (ok : execute c auth s a k = some (e,t)) :
    queue c s a k = postings c e ∧ Ledger.run auth s.ledger (queue c s a k) = some t.ledger := by
  obtain ⟨record,step⟩ := VaultExecution.sound ok
  cases record with
  | deposit => cases step with
    | deposit _ _ _ _ pos diff paid minted =>
      simp [queue,postings,pos,diff,Ledger.run,paid,minted]
  | request => cases step with
    | request _ _ _ _ fresh pos enough aligned burned =>
      simp [queue,postings,fresh,pos,enough,aligned,Ledger.run,burned]
  | claim => cases step with
    | claim _ _ _ _ found owner due paid =>
      simp [queue,postings,found,owner,due,Ledger.run,paid]

private theorem missing {α : Type} {x : Option α} (h : ∀ y, x ≠ some y) : x = none := by
  cases e : x with
  | none => rfl
  | some y => exact False.elim (h y e)

theorem failure (bad : execute c auth s a k = none) :
    queue c s a k = [] ∨ Ledger.run auth s.ledger (queue c s a k) = none := by
  cases k with
  | deposit q =>
    simp only [queue]
    split
    · rename_i ok
      simp [execute,guard,ok] at bad
      simp [Ledger.run]
      exact fun mid paid => missing (bad mid paid)
    · exact .inl rfl
  | request id q =>
    simp only [queue]
    split
    · rename_i ok
      obtain ⟨fresh,pos,enough,aligned⟩ := ok
      simp [execute,guard,fresh,pos,enough,VaultExecution.precision.mpr aligned] at bad
      simp [Ledger.run, missing bad]
    · exact .inl rfl
  | claim id =>
    simp only [queue]
    split
    · exact .inl rfl
    · rename_i request found
      split
      · rename_i ok
        have guardOk : request.owner = a ∧ (s.status id = .waiting ∨ s.status id = .ready) ∧
            (s.status id = .waiting → s.slot ≥ request.due) := by grind
        simp [execute,found,guard,guardOk.1,guardOk.2.1] at bad
        simp [Ledger.run, missing (bad guardOk.2.2)]
      · exact .inl rfl

structure Attempt (n m : Nat) where
  elapsed : Nat
  actor : Fin n
  auth : Ledger.Admit n
  tag : Option CanonicalRequest.Accepted
  input : Call m

def advance (s : State n m) (x : Attempt n m) := {s with slot := s.slot + x.elapsed}

def call (r : Roots) (c : Config n) (s : State n m) (x : Attempt n m) : SignedHistory.Call n :=
  ⟨⟨root r x.input, x.auth, queue c s x.actor x.input⟩,x.tag⟩

def rows (r : Roots) (c : Config n) (s : State n m) (x : Attempt n m) :=
  match execute c x.auth s x.actor x.input with
  | none => []
  | some (event,_) => (postings c event).map (Row.mk x.tag (root r x.input))

theorem one (r : Roots) (c : Config n) (s : State n m) (x : Attempt n m) :
    let inv := (call r c s x).inv
    let t := commit c x.auth s x.actor x.input
    Ledger.commit x.auth s.ledger inv.ops = t.ledger ∧
      ∀ tail, log s.ledger (call r c s x :: tail) = rows r c s x ++ log t.ledger tail := by
  dsimp only [call,rows,commit,Ledger.commit]
  cases h : execute c x.auth s x.actor x.input with
  | none =>
    rcases failure h with empty | denied
    · simp [empty,log,Ledger.run]
    · simp [denied,log]
  | some pair =>
    obtain ⟨event,t⟩ := pair
    obtain ⟨posts,ran⟩ := success h
    simp only [log,ran]
    simp [posts]

structure Report (n m : Nat) where
  state : State n m
  calls : List (SignedHistory.Call n)
  journal : List (Row n)

def process (r : Roots) (c : Config n) (s : State n m) : List (Attempt n m) → Report n m
  | [] => ⟨s, [], []⟩
  | x :: xs =>
    let u := advance s x
    let t := commit c x.auth u x.actor x.input
    let later := process r c t xs
    ⟨later.state, call r c u x :: later.calls, rows r c u x ++ later.journal⟩

theorem trace (link : Linked bundle r) (c : Config n) (s : State n m)
    (xs : List (Attempt n m)) :
    let y := process r c s xs
    AssetTrace.Mapped bundle (y.calls.map SignedHistory.Call.inv) ∧
      AssetTrace.execute s.ledger (y.calls.map SignedHistory.Call.inv) = y.state.ledger ∧
      log s.ledger y.calls = y.journal ∧
      ∀ start, VaultRelease.Later c start s → VaultRelease.Later c start y.state := by
  induction xs generalizing s with
  | nil => exact ⟨(fun _ h => by cases h), rfl, rfl, fun _ h => h⟩
  | cons x xs ih =>
    let u := advance s x
    let t := commit c x.auth u x.actor x.input
    let ys := process r c t xs
    obtain ⟨mapped,ledger,logged,valid⟩ := ih t
    obtain ⟨step,first⟩ := one r c u x
    dsimp only [process,List.map_cons]
    refine ⟨?_,?_,?_,?_⟩
    · intro inv mem
      rcases List.mem_cons.mp mem with eq | later
      · subst inv
        exact proposed link c u x.actor x.input
      · exact mapped inv later
    · change AssetTrace.execute (Ledger.commit x.auth u.ledger (call r c u x).inv.ops)
        (ys.calls.map SignedHistory.Call.inv) = ys.state.ledger
      rw [step]
      exact ledger
    · exact (first ys.calls).trans (congrArg (rows r c u x ++ ·) logged)
    · intro start before
      have tick : VaultRelease.Later c start u :=
        before.next (auth := x.auth) (.advance s (s.slot + x.elapsed) (by omega))
      exact valid start (tick.call x.auth x.actor x.input)

/-- The log from successful vault events replays to the same ledger.
    A repeated instruction needs its own grant at its own journal position. -/
def Checked (bundle : List Entry) : Prop :=
  ∃ r, Linked bundle r ∧ ∀ {n m : Nat} (c : Config n) (s : State n m)
    (xs : List (Attempt n m)),
    let y := process r c s xs
    AssetTrace.Mapped bundle (y.calls.map SignedHistory.Call.inv) ∧
      (VaultRelease.Valid c s → VaultRelease.Valid c y.state) ∧
      AssetTrace.execute s.ledger (y.calls.map SignedHistory.Call.inv) = y.state.ledger ∧
      log s.ledger y.calls = y.journal ∧
      AssetReplay.replay s.ledger (y.journal.map Row.drop) = some y.state.ledger ∧
      (∀ coin, AssetHistory.Reconciled coin s.ledger y.state.ledger (y.journal.map Row.drop)) ∧
      ∀ before row after, y.journal = before ++ row :: after →
        AssetTrace.Attributed bundle row.entry row.op ∧
          AssetReplay.AdmittedAt s.ledger y.calls before row after

/-- The same plan must have both a transfer path and a mint path. -/
def issuing (bundle : List Entry) :=
  bundle.filter fun e => !(e.plan.check (· != .mint))

theorem checked (policy : approved bundle = true)
    (both : "vaults.manager.deposit" ∈ origins (issuing bundle) .transfer)
    (burn : "vaults.manager.request_redeem" ∈ origins bundle .burn)
    (pay : "vaults.manager.claim_redeem" ∈ origins bundle .transfer) :
    Checked bundle := by
  obtain ⟨d,selected,nd,transfer⟩ := (origins_iff _).mp both
  obtain ⟨hd,mint⟩ := List.mem_filter.mp selected
  have hit : d.name ∈ origins [d] .mint := by simp [origins,mint]
  obtain ⟨e,mem,_,issued⟩ := (origins_iff _).mp hit
  have eq := List.mem_singleton.mp mem
  subst e
  obtain ⟨b,hb,nb,burned⟩ := (origins_iff _).mp burn
  obtain ⟨p,hp,np,paid⟩ := (origins_iff _).mp pay
  let roots : Roots := ⟨d,b,p⟩
  have link : Linked bundle roots := ⟨hd,hb,hp,nd,nb,np,transfer,issued,burned,paid⟩
  refine ⟨roots,link,?_⟩
  intro n m c s xs
  let y := process roots c s xs
  obtain ⟨mapped,ledger,logged,later⟩ := trace link c s xs
  obtain ⟨result,_,atRow⟩ := AssetReplay.checked policy s.ledger y.calls mapped
  have replay : AssetReplay.replay s.ledger (y.journal.map Row.drop) = some y.state.ledger := by
    rw [← logged, ← ledger]
    exact result
  exact ⟨mapped,fun valid => valid.later (later s (.refl _)), ledger, logged, replay,
    (AssetReplay.reconciles replay).2, fun pre row post split => atRow pre row post (logged.trans split)⟩

end SoraSwap.VaultJournal
