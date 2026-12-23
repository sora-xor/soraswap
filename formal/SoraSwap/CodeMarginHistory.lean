/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.MarginExecution

/-! One registered market, arbitrary chronological calls and changing
admission. An absent local account key used by a deposit is assumed
globally fresh. Only liquidation requires a definition lookup. -/
namespace SoraSwap.CodeMarginHistory
open MarginExecution (State Config Call Account Update Aligned Owners Sound History counted outstanding)
open MarginExecution.Projection (valid prepare move setPenalty initial put)
open Markets.Margin (S)
open Ledger (Asset Op Admit)

variable {n m : Nat}

inductive Role where
  | admin | assetOps | entry
  deriving DecidableEq

inductive Method where
  | penalty (value : Int)
  | account (call : Call)

structure Attempt (n m : Nat) where
  actor : Fin n
  id : Fin m
  method : Method
  granted : Role → Bool
  matchesMarket : Bool
  found : Bool
  auth : Admit n

def role : Method → Role
  | .penalty _ => .admin
  | .account (.lock _) | .account (.release _) => .entry
  | _ => .assetOps

def permitted (s : State n m) (a : Attempt n m) :=
  a.granted (role a.method) &&
    match a.method with
    | .account .liquidate => a.found
    | .account (.deposit _) => (s.account a.id).isNone || a.matchesMarket
    | .account (.approve _) | .account (.lock _) | .account (.release _) => a.matchesMarket
    | _ => true

def execute (c : Config n) (s : State n m) (a : Attempt n m) : Option (State n m) :=
  if permitted s a then
    match a.method with
    | .penalty value => if 0 ≤ value then setPenalty c s a.actor value.toNat else none
    | .account call => MarginExecution.Projection.execute c a.auth s a.id a.actor call
  else none

def commit (c : Config n) (s : State n m) (a : Attempt n m) := (execute c s a).getD s

def payment (c : Config n) (u : Update n) : List (Op n) :=
  if u.amount > 0 then [⟨c.asset,.transfer u.src u.dst u.amount⟩] else []

def packet (c : Config n) (s : State n m) (a : Attempt n m) : List (Op n) :=
  match a.method with
  | .penalty _ => []
  | .account call =>
    ((prepare c s.penalty a.actor (s.account a.id) call).map (payment c)).getD []

def posted (c : Config n) (s : State n m) (a : Attempt n m) :=
  if (execute c s a).isSome then packet c s a else []

def run (c : Config n) :
    State n m → List (Attempt n m) → State n m × List Bool
  | s,[] => (s,[])
  | s,a :: xs =>
    let tail := run c (commit c s a) xs
    (tail.1,(execute c s a).isSome :: tail.2)

def journal (c : Config n) : State n m → List (Attempt n m) → List (Op n)
  | _,[] => []
  | s,a :: xs => posted c s a ++ journal c (commit c s a) xs

def accepted : List (Attempt n m) → List Bool → List (Attempt n m)
  | a :: xs,true :: bits => a :: accepted xs bits
  | _ :: xs,false :: bits => accepted xs bits
  | _,_ => []

variable {s t : State n m} {c : Config n} {a : Attempt n m} {xs : List (Attempt n m)}
  {i : Fin m} {call : Call} {p : Int}

theorem authorized (ok : execute c s a = some t) : permitted s a = true := by
  unfold execute at ok
  split at ok
  · assumption
  · contradiction

theorem acted (meth : a.method = .account call) (ok : execute c s a = some t) :
    MarginExecution.Projection.execute c a.auth s a.id a.actor call = some t := by
  simpa only [execute,authorized ok,ite_true,meth] using ok

theorem penalty (meth : a.method = .penalty p) (ok : execute c s a = some t) :
    0 ≤ p ∧ setPenalty c s a.actor p.toNat = some t := by
  simp only [execute,authorized ok,ite_true,meth] at ok
  split at ok
  · exact ⟨by assumption,ok⟩
  · contradiction

theorem first (c : Config n) (s : State n m) (a : Attempt n m) (xs : List (Attempt n m)) :
    let hit := execute c s a
    let tail := run c (hit.getD s) xs
    run c s (a :: xs) = (tail.1,hit.isSome :: tail.2) := by rfl

theorem cut (c : Config n) (s : State n m) (xs ys : List (Attempt n m)) :
    let left := run c s xs
    let right := run c left.1 ys
    run c s (xs ++ ys) = (right.1,left.2 ++ right.2) ∧
      journal c s (xs ++ ys) = journal c s xs ++ journal c left.1 ys := by
  induction xs generalizing s with
  | nil => simp [run,journal]
  | cons a xs ih =>
    obtain ⟨eq,logs⟩ := ih (commit c s a)
    simp only [List.cons_append,run,journal,eq,logs,List.append_assoc,and_self]

theorem length (c : Config n) (s : State n m) (xs : List (Attempt n m)) :
    (run c s xs).2.length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp only [run,List.length_cons,ih]

theorem omitRejected (c : Config n) (s : State n m) (xs : List (Attempt n m)) :
    let result := run c s xs
    let kept := accepted xs result.2
    run c s kept = (result.1,List.replicate kept.length true) ∧
      journal c s kept = journal c s xs := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    cases h : execute c s a with
    | none => simpa [run,journal,posted,commit,h,accepted] using ih s
    | some t =>
      obtain ⟨eq,logs⟩ := ih t
      simp [run,journal,posted,commit,h,accepted,eq,logs,List.replicate_succ]

theorem grants (c : Config n) (s : State n m) (xs : List (Attempt n m)) :
    ∀ a ∈ accepted xs (run c s xs).2, a.granted (role a.method) = true := by
  induction xs generalizing s with
  | nil => simp [accepted]
  | cons a xs ih =>
    cases h : execute c s a with
    | none => simpa [run,commit,h,accepted] using ih s
    | some t =>
      simp only [run,h,Option.isSome_some,accepted,List.mem_cons]
      intro b hit
      rcases hit with rfl | inside
      · exact (Bool.and_eq_true_iff.mp (authorized h)).1
      · exact ih _ b inside

theorem paid {l u : Ledger.State n} {q : Update n} {auth : Admit n} :
    move c auth l q = some u ↔ Ledger.run auth l (payment c q) = some u := by
  unfold move payment
  split
  · rw [Ledger.run]
    cases Ledger.step auth l ⟨c.asset,.transfer q.src q.dst q.amount⟩ <;> rfl
  · rfl

theorem successful (ok : execute c s a = some t) :
    Ledger.run a.auth s.ledger (packet c s a) = some t.ledger := by
  cases meth : a.method with
  | penalty =>
    obtain ⟨_,_,rfl⟩ := MarginExecution.penalty_change (penalty meth ok).2
    rw [packet,meth]
    rfl
  | account call =>
    obtain ⟨u,prep,ran,_⟩ := MarginExecution.unpack (acted meth ok)
    simp only [packet,meth,prep,Option.map_some,Option.getD_some]
    exact paid.mp ran

theorem admitted (c : Config n) (s : State n m) (a : Attempt n m) :
    Ledger.run a.auth s.ledger (posted c s a) = some (commit c s a).ledger := by
  unfold commit posted
  cases h : execute c s a with
  | none => rfl
  | some t => exact successful h

def batches (c : Config n) :
    State n m → List (Attempt n m) → List (Admit n × List (Op n))
  | _,[] => []
  | s,a :: xs => (a.auth,posted c s a) :: batches c (commit c s a) xs

def replay : Ledger.State n → List (Admit n × List (Op n)) → Option (Ledger.State n)
  | l,[] => some l
  | l,(auth,ops) :: rest => (Ledger.run auth l ops).bind fun v => replay v rest

theorem replayExact (c : Config n) (s : State n m) (xs : List (Attempt n m)) :
    let log := batches c s xs
    replay s.ledger log = some (run c s xs).1.ledger ∧
      log.map Prod.fst = xs.map Attempt.auth ∧ log.flatMap Prod.snd = journal c s xs := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨result,policy,entries⟩ := ih (commit c s a)
    simp only [batches,replay,admitted,Option.bind_some,List.map_cons,List.flatMap_cons,
      run,journal,result,policy,entries,and_self]

theorem wallet (c : Config n) (s : State n m) (xs : List (Attempt n m))
    (coin : Asset) (who : Fin n) :
    let ops := journal c s xs
    (run c s xs).1.ledger.balance coin who + Accounting.sumFor coin (Ledger.debit who) ops =
      s.ledger.balance coin who + Accounting.sumFor coin (Ledger.credit who) ops := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    have now := (Accounting.exact_batch coin who (admitted c s a)).1
    have later := ih (commit c s a)
    simp only [run,journal,Accounting.sumFor,List.map_append,List.sum_append] at now later ⊢
    omega

def Precise (c : Config n) (a : Attempt n m) :=
  ∀ l src dst q, a.auth l ⟨c.asset,.transfer src dst q⟩ = true → c.tick ∣ q

theorem aligned (cfg : valid c) (precision : Precise c a)
    (hit : MarginExecution.Projection.execute c a.auth s a.id a.actor call = some t) :
    Aligned c call := by
  cases call with
  | deposit =>
    exact precision _ _ _ _ (Ledger.exact_step (MarginExecution.deposit hit).2.2.2.2).1
  | withdraw =>
    obtain ⟨_,_,_,_,_,_,_,paid⟩ := MarginExecution.withdrawn cfg hit
    exact precision _ _ _ _ (Ledger.exact_step paid).1
  | _ => trivial

theorem history (cfg : valid c) (s : State n m) (precision : ∀ a ∈ xs, Precise c a) :
    History c s (run c s xs).1 := by
  have append (t : State n m) (prior : History c s t) :
      History c s (run c t xs).1 := by
    induction xs generalizing t with
    | nil => exact prior
    | cons a xs ih =>
      rw [run]
      refine ih (fun x mem => precision x (List.mem_cons_of_mem a mem)) _ ?_
      have precise := precision a (by simp)
      unfold commit execute
      split
      · cases a.method with
        | penalty q =>
          change History c s ((if 0 ≤ q then setPenalty c t a.actor q.toNat else none).getD t)
          split
          · exact prior.reprice a.actor q.toNat
          · exact prior
        | account call =>
          exact prior.next a.auth a.id a.actor call (fun _ ok => aligned cfg precise ok)
      · exact prior
  exact append s .start

theorem accounting (cfg : valid c) (safe : Sound c s) (precision : ∀ a ∈ xs, Precise c a) :
    Sound c (run c s xs).1 ∧ (run c s xs).1.ledger.supply = s.ledger.supply ∧
      Owners s (run c s xs).1 := by
  exact MarginExecution.accounting cfg safe (history cfg s precision)

theorem preserves (cfg : valid c) (safe : Sound c s) (precision : Precise c a) :
    Sound c (commit c s a) := by
  exact (accounting (xs := [a]) cfg safe (by simpa using precision)).1

def free (c : Config n) (s : State n m) :=
  s.ledger.balance c.asset c.vault - outstanding s.account

/-- The sole source of new free funds is a liquidation with the market
controller itself acting as the vault. -/
def retired (c : Config n) (s : State n m) (a : Attempt n m) : Nat :=
  match a.method with
  | .account .liquidate => if c.vault = c.controller then counted (s.account a.id) else 0
  | _ => 0

def released (c : Config n) : State n m → List (Attempt n m) → Nat
  | _,[] => 0
  | s,a :: xs =>
    (if (execute c s a).isSome then retired c s a else 0) + released c (commit c s a) xs

theorem surplus (cfg : valid c) (safe : Sound c s) (ok : execute c s a = some t) :
    free c t = free c s + retired c s a := by
  cases meth : a.method with
  | penalty =>
    obtain ⟨_,_,rfl⟩ := MarginExecution.penalty_change (penalty meth ok).2
    simp [retired,meth,free]
  | account call =>
    have hit := acted meth ok
    obtain ⟨u,_,moved,records,_⟩ := MarginExecution.unpack hit
    have sums := Ledger.sum_change (fun j => counted (t.account j)) (fun j => counted (s.account j))
      a.id (fun j away => by simp [records,put,away]) _ (List.nodup_finRange m) (List.mem_finRange a.id)
    change outstanding t.account + counted (s.account a.id) =
      outstanding s.account + counted (t.account a.id) at sums
    have base := safe.custody
    simp only [retired,meth,free]
    cases call with
    | deposit q =>
      simp only [Nat.add_zero]
      obtain ⟨_,_,apart,next,ran⟩ := MarginExecution.deposit hit
      have net := ((Ledger.exact_step ran).2.1 c.vault).2
      simp [Ledger.credit,Ledger.debit,Ne.symm apart] at net
      rw [next] at sums
      cases row : s.account a.id <;>
        simp [row,counted,MarginExecution.Projection.refresh,MarginExecution.Projection.empty] at sums <;>
        omega
    | withdraw q =>
      simp only [Nat.add_zero]
      obtain ⟨x,old,who,_,funded,next,_,ran⟩ := MarginExecution.withdrawn cfg hit
      have apart : c.vault ≠ a.actor := who ▸ (safe.positions _ x old).separate.symm
      have net := ((Ledger.exact_step ran).2.1 c.vault).2
      simp [Ledger.credit,Ledger.debit,apart] at net
      simp [next,old,counted,MarginExecution.Projection.refresh] at sums
      omega
    | liquidate =>
      obtain ⟨x,old,_,_,_,next,ran⟩ := MarginExecution.liquidated cfg safe hit
      simp [next,old,counted] at sums
      simp only [old,counted,Option.map_some,Option.getD_some]
      split at ran
      · have net := ((Ledger.exact_step ran).2.1 c.vault).2
        simp [Ledger.credit,Ledger.debit] at net
        omega
      · rw [← Option.some.inj ran]
        split <;> omega
    | approve =>
      obtain ⟨_,old,_,_,next,fixed⟩ := MarginExecution.approved hit
      simp [next,old,counted] at sums
      simp [fixed,sums]
    | lock =>
      obtain ⟨_,old,_,_,_,next,fixed⟩ := MarginExecution.locked hit
      simp [next,old,counted,MarginExecution.Projection.refresh] at sums
      simp [fixed,sums]
    | release =>
      obtain ⟨_,old,_,_,_,next,fixed⟩ := MarginExecution.released hit
      simp [next,old,counted,MarginExecution.Projection.refresh] at sums
      simp [fixed,sums]

theorem custody (cfg : valid c) (safe : Sound c s) (precision : ∀ a ∈ xs, Precise c a) :
    let t := (run c s xs).1
    t.ledger.balance c.asset c.vault = outstanding t.account + free c s + released c s xs := by
  induction xs generalizing s with
  | nil =>
    have h := safe.custody
    simp only [run,released,free,Nat.add_zero]
    omega
  | cons a xs ih =>
    have rest := ih (preserves cfg safe (precision a (by simp)))
      (fun x mem => precision x (List.mem_cons_of_mem a mem))
    simp only [run,released]
    cases h : execute c s a with
    | none => simpa [commit,h] using rest
    | some t =>
      simp only [commit,h,Option.getD_some,surplus cfg safe h] at rest
      simpa [commit,h,Nat.add_assoc] using rest

theorem liquidation (cfg : valid c) (safe : Sound c s) (meth : a.method = .account .liquidate) :
    (∃ t, execute c s a = some t) ↔
      a.granted .assetOps ∧ a.found ∧ ∃ x, s.account a.id = some x ∧ x.healthBps < c.threshold ∧
        (x.collateral > 0 → ∃ l, Ledger.step a.auth s.ledger
          ⟨c.asset,.transfer c.vault c.controller x.collateral⟩ = some l) := by
  constructor
  · rintro ⟨t,ok⟩
    have allow := authorized ok
    simp [permitted,meth,role] at allow
    obtain ⟨x,seen,bad,_,_,_,paid⟩ := MarginExecution.liquidated cfg safe (acted meth ok)
    exact ⟨allow.1,allow.2,x,seen,bad,fun h => ⟨_,by rwa [ite_eq_left h] at paid⟩⟩
  · rintro ⟨grant,found,x,seen,bad,payment⟩
    have full := MarginExecution.full_seizure cfg (safe.positions _ _ seen) bad s.penalty
    have grantOK : permitted s a = true := by simp [permitted,meth,role,grant,found]
    simp only [execute,grantOK,ite_true,meth,MarginExecution.Projection.execute,prepare,seen,
      Option.bind_some,bad,full,move]
    by_cases pos : x.collateral > 0
    · obtain ⟨_,ran⟩ := payment pos
      rw [ite_eq_left pos,ran]
      exact ⟨_,rfl⟩
    · rw [ite_eq_right pos]
      exact ⟨_,rfl⟩

theorem liquidated (cfg : valid c) (safe : Sound c s) (meth : a.method = .account .liquidate)
    (ok : execute c s a = some t) :
    ∃ x, s.account a.id = some x ∧ x.healthBps < c.threshold ∧ x.collateral < x.exposure ∧
      t.account a.id = some { x with
        collateral := 0, exposure := 0, healthBps := 10000 * S, liquidations := x.liquidations + 1 } ∧
      packet c s a = (if x.collateral > 0 then
        [⟨c.asset,.transfer c.vault c.controller x.collateral⟩] else []) ∧
      (x.collateral = 0 → t.ledger = s.ledger) ∧
      (c.vault = c.controller → t.ledger.balance c.asset = s.ledger.balance c.asset) := by
  have ran := acted meth ok
  obtain ⟨x,seen,bad,debt,full,next,paid⟩ := MarginExecution.liquidated cfg safe ran
  refine ⟨x,seen,bad,debt,next,?_,?_,fun h => MarginExecution.vault_is_controller cfg safe h ran⟩
  · simp [packet,meth,prepare,seen,bad,full,payment]
  · intro zero
    simpa [zero,eq_comm] using paid

def locks (i : Fin m) (a : Attempt n m) :=
  match a.method with
  | .account (.lock _) => a.id == i
  | _ => false

def idle (s : State n m) (i : Fin m) :=
  ∃ x, s.account i = some x ∧ x.exposure = 0

theorem staysIdle (cfg : valid c) (before : idle s i) (ok : execute c s a = some t)
    (unlocked : locks i a = false) : idle t i := by
  obtain ⟨x,seen,zero⟩ := before
  cases meth : a.method with
  | penalty =>
    obtain ⟨_,_,rfl⟩ := MarginExecution.penalty_change (penalty meth ok).2
    exact ⟨x,seen,zero⟩
  | account call =>
    have hit := acted meth ok
    by_cases same : i = a.id
    · subst i
      cases call with
      | deposit =>
        refine ⟨_,(MarginExecution.deposit hit).2.2.2.1,?_⟩
        simp [MarginExecution.Projection.refresh,seen,zero]
      | withdraw =>
        obtain ⟨_,row,_,_,_,next,_⟩ := MarginExecution.withdrawn cfg hit
        cases Option.some.inj (row.symm.trans seen)
        exact ⟨_,next,zero⟩
      | approve =>
        obtain ⟨_,row,_,_,next,_⟩ := MarginExecution.approved hit
        cases Option.some.inj (row.symm.trans seen)
        exact ⟨_,next,zero⟩
      | lock => simp [locks,meth] at unlocked
      | release =>
        obtain ⟨_,row,_,_,_,next,_⟩ := MarginExecution.released hit
        cases Option.some.inj (row.symm.trans seen)
        refine ⟨_,next,?_⟩
        simp [MarginExecution.Projection.refresh,zero]
      | liquidate =>
        obtain ⟨u,plan,_,records,_⟩ := MarginExecution.unpack hit
        simp only [prepare,seen,Option.bind_some] at plan
        split at plan <;> cases plan
        rw [idle,records,put,ite_eq_left rfl]
        exact ⟨_,rfl,rfl⟩
    · obtain ⟨_,_,_,records,_⟩ := MarginExecution.unpack hit
      exact ⟨x,by simp [records,put,same,seen],zero⟩

theorem stillIdle (cfg : valid c) (before : idle s i)
    (unlocked : ∀ b ∈ accepted xs (run c s xs).2, locks i b = false) :
    idle (run c s xs).1 i := by
  induction xs generalizing s with
  | nil => exact before
  | cons a xs ih =>
    cases h : execute c s a with
    | none =>
      simp only [run,h,commit,Option.getD_none,Option.isSome_none,accepted] at unlocked ⊢
      exact ih before unlocked
    | some t =>
      simp only [run,h,commit,Option.getD_some,Option.isSome_some,accepted] at unlocked ⊢
      exact ih (staysIdle cfg before h (unlocked a (by simp)))
        (fun x mem => unlocked x (List.mem_cons_of_mem _ mem))

theorem noReplay (cfg : valid c) (safe : Sound c s) (meth : a.method = .account .liquidate)
    (ok : execute c s a = some t) (precision : ∀ b ∈ xs, Precise c b)
    (unlocked : ∀ b ∈ accepted xs (run c t xs).2, locks a.id b = false)
    (b : Attempt n m) (again : b.method = .account .liquidate) (same : b.id = a.id) :
    execute c (run c t xs).1 b = none := by
  obtain ⟨_,_,_,_,updated,_⟩ := liquidated cfg safe meth ok
  have start := (MarginExecution.preserves cfg safe (by trivial) (acted meth ok)).1
  have last := (accounting cfg start precision).1
  obtain ⟨x,seen,zero⟩ := stillIdle cfg (show idle t a.id from ⟨_,updated,rfl⟩) unlocked
  cases hit : execute c (run c t xs).1 b with
  | none => rfl
  | some u =>
    obtain ⟨y,row,_,debt,_⟩ := liquidated cfg last again hit
    rw [same,seen] at row
    cases Option.some.inj row
    omega

end SoraSwap.CodeMarginHistory
