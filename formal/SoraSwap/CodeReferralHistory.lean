/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ReferralExecution
import SoraSwap.Accounting

/-!
Referral registration and payments with separate role gates, an admission
policy for each attempt, and a journal of successful effects. Each line
retains the previous parent and pending amount for that name, so a later
claim or accrual cannot change the amount of an earlier payment.
-/
namespace SoraSwap.CodeReferralHistory
open ReferralExecution (Config Member Book Registry Call valid initial blank put cleared allocate
  parentOK creditTo Sound Rows History Fixed Ranked due)
open Ledger (Op Asset Admit)
open Accounting (sumFor)

variable {n m : Nat}

structure Attempt (n m : Nat) where
  actor : Fin n
  member : Fin m
  call : Call m
  entry : Bool
  assetOps : Bool
  auth : Admit n

def permitted (a : Attempt n m) :=
  match a.call with
  | .bind _ => a.entry
  | _ => a.assetOps

def execute (c : Config n) (s : Registry n m) (a : Attempt n m) :=
  if permitted a then ReferralExecution.execute c a.auth s a.member a.actor a.call else none

def run (c : Config n) : Registry n m → List (Attempt n m) → Registry n m × List Bool
  | s,[] => (s,[])
  | s,a :: xs =>
    match execute c s a with
    | none =>
      let later := run c s xs
      (later.1,false :: later.2)
    | some t =>
      let later := run c t xs
      (later.1,true :: later.2)

variable {c : Config n} {s t u : Registry n m} {a : Attempt n m} {xs : List (Attempt n m)}
  {i : Fin m} {base : Nat}

theorem executed (ok : execute c s a = some t) :
    permitted a ∧ ReferralExecution.execute c a.auth s a.member a.actor a.call = some t := by
  simp [execute] at ok
  exact ok

theorem cut (c : Config n) (s : Registry n m) (xs ys : List (Attempt n m)) :
    let left := run c s xs
    let right := run c left.1 ys
    run c s (xs ++ ys) = (right.1,left.2 ++ right.2) := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons a xs ih =>
    cases h : execute c s a <;> simp [run,h,ih]

theorem position (c : Config n) (s : Registry n m) (xs : List (Attempt n m)) (a : Attempt n m)
    (ys : List (Attempt n m)) :
    let first := run c s xs
    let result := execute c first.1 a
    let last := run c (result.getD first.1) ys
    run c s (xs ++ a :: ys) = (last.1,first.2 ++ result.isSome :: last.2) := by
  rw [cut]
  cases h : execute c (run c s xs).1 a <;> simp [run,h]

theorem length (c : Config n) (s : Registry n m) (xs : List (Attempt n m)) :
    (run c s xs).2.length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    cases h : execute c s a <;> simp [run,h,ih]

theorem history (c : Config n) (s : Registry n m) (xs : List (Attempt n m)) :
    History c s (run c s xs).1 := by
  have advance (ys : List (Attempt n m)) (t : Registry n m) (prior : History c s t) :
      History c s (run c t ys).1 := by
    induction ys generalizing t with
    | nil => exact prior
    | cons a ys ih =>
      cases step : execute c t a with
      | none => rw [run,step]; exact ih _ prior
      | some v =>
        have more := prior.next a.auth a.member a.actor a.call
        simp only [ReferralExecution.applyCall,(executed step).2,Option.getD_some] at more
        rw [run,step]; exact ih _ more
  exact advance xs s .start

theorem accounting (cfg : valid c) (safe : Sound c base s) (xs : List (Attempt n m)) :
    let result := run c s xs
    Sound c base result.1 ∧ Fixed s.book result.1.book ∧
    result.1.ledger.supply = s.ledger.supply ∧
    result.1.ledger.balance c.asset c.treasury = base + due result.1.book ∧
    result.2.length = xs.length := by
  obtain ⟨sound,fixed,supply⟩ := ReferralExecution.accounting cfg safe (history c s xs)
  exact ⟨sound,fixed,supply,sound.custody,length ..⟩

theorem deployed (cfg : valid c) {l : Ledger.State n} (safe : Ledger.Backed l)
    (xs : List (Attempt n m)) :
    let result := run c (initial l m) xs
    Sound c (l.balance c.asset c.treasury) result.1 ∧ Ranked result.1.book ∧
      result.1.ledger.supply = l.supply := by
  obtain ⟨sound,_,supply,_⟩ := accounting cfg (ReferralExecution.started m safe) xs
  exact ⟨sound,ReferralExecution.acyclic cfg l safe (history ..),supply⟩

structure Line (n m : Nat) where
  attempt : Attempt n m
  parent : Option (Fin m)
  pending : Nat

def line (s : Registry n m) (a : Attempt n m) : Line n m :=
  ⟨a,(s.book a.member).parent,(s.book a.member).pending⟩

def journal (c : Config n) : Registry n m → List (Attempt n m) → List (Line n m)
  | _,[] => []
  | s,a :: xs =>
    match execute c s a with
    | none => journal c s xs
    | some t => line s a :: journal c t xs

def accepted : List (Attempt n m) → List Bool → List (Attempt n m)
  | a :: xs,true :: bs => a :: accepted xs bs
  | _ :: xs,false :: bs => accepted xs bs
  | _,_ => []

theorem traced (c : Config n) (s : Registry n m) (xs : List (Attempt n m)) :
    (journal c s xs).map Line.attempt = accepted xs (run c s xs).2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => cases h : execute c s a <;> simp [journal,run,h,accepted,ih,line]

theorem omitRejected (c : Config n) (s : Registry n m) (xs : List (Attempt n m)) :
    let result := run c s xs
    let kept := accepted xs result.2
    run c s kept = (result.1,List.replicate kept.length true) ∧
      journal c s kept = journal c s xs := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    cases h : execute c s a with
    | none => simp only [run,h,accepted,journal]; exact ih s
    | some t =>
      obtain ⟨r,j⟩ := ih t
      simp [run,h,accepted,journal,List.replicate_succ,r,j]

theorem locate {l : Line n m} (hit : l ∈ journal c s xs) :
    ∃ pre post v, xs = pre ++ l.attempt :: post ∧
      line (run c s pre).1 l.attempt = l ∧ execute c (run c s pre).1 l.attempt = some v ∧
      (run c s xs).1 = (run c v post).1 := by
  induction xs generalizing s with
  | nil => simp [journal] at hit
  | cons a xs ih =>
    cases h : execute c s a with
    | none =>
      simp only [journal,h] at hit
      obtain ⟨pre,post,v,eq,row,ran,last⟩ := ih hit
      exact ⟨a :: pre,post,v,by rw [List.cons_append,eq],by simpa [run,h] using row,
        by simpa [run,h] using ran,by simpa [run,h] using last⟩
    | some t =>
      simp only [journal,h,List.mem_cons] at hit
      rcases hit with rfl | hit
      · exact ⟨[],xs,t,rfl,rfl,h,by simp [run,h]⟩
      obtain ⟨pre,post,v,eq,row,ran,last⟩ := ih hit
      exact ⟨a :: pre,post,v,by rw [List.cons_append,eq],by simpa [run,h] using row,
        by simpa [run,h] using ran,by simpa [run,h] using last⟩

def payment (c : Config n) (l : Line n m) : List (Op n) :=
  match l.attempt.call with
  | .bind _ => []
  | .accrue q _ => [⟨c.asset,.transfer l.attempt.actor c.treasury q⟩]
  | .claim => [⟨c.asset,.transfer c.treasury l.attempt.actor l.pending⟩]

def packets (c : Config n) (ls : List (Line n m)) := ls.flatMap (payment c)

def replay (c : Config n) : Ledger.State n → List (Line n m) → Option (Ledger.State n)
  | l,[] => some l
  | l,row :: ls => do
    let t ← Ledger.run row.attempt.auth l (payment c row)
    replay c t ls

theorem moved (ok : execute c s a = some t) :
    Ledger.run a.auth s.ledger (payment c (line s a)) = some t.ledger := by
  have done := (executed ok).2
  cases call : a.call with
  | bind =>
    rw [call,ReferralExecution.execute] at done
    split at done
    · cases done; simp [Ledger.run,payment,line,call]
    contradiction
  | accrue =>
    rw [call] at done
    simp [line,payment,call,Ledger.run,(ReferralExecution.accrued done).2.2.2.2.2.1]
  | claim =>
    rw [call] at done
    simp [line,payment,call,Ledger.run,(ReferralExecution.claimed done).2.2.2.2.1]

theorem replayExact (c : Config n) (s : Registry n m) (xs : List (Attempt n m)) :
    replay c s.ledger (journal c s xs) = some (run c s xs).1.ledger := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    cases h : execute c s a with
    | none => simp [journal,run,h,ih]
    | some t =>
      have ran : Ledger.run (line s a).attempt.auth s.ledger (payment c (line s a)) = some t.ledger :=
        moved h
      simp only [journal,run,h,replay,ran,Option.bind_eq_bind,Option.bind_some]
      exact ih t

private theorem deltas {l t : Ledger.State n} {ls : List (Line n m)}
    (ok : replay c l ls = some t) (coin : Asset) (who : Fin n) :
    t.balance coin who + sumFor coin (Ledger.debit who) (packets c ls) =
      l.balance coin who + sumFor coin (Ledger.credit who) (packets c ls) := by
  induction ls generalizing l with
  | nil => simp [replay] at ok; simp [packets,sumFor,ok]
  | cons a ls ih =>
    cases hit : Ledger.run a.attempt.auth l (payment c a) with
    | none => simp [replay,hit] at ok
    | some out =>
      have one := (Accounting.exact_batch coin who hit).1
      simp [replay,hit] at ok
      specialize ih ok
      simp only [packets,List.flatMap_cons,sumFor,List.map_append,List.sum_append] at one ih ⊢
      omega

theorem wallet (c : Config n) (s : Registry n m) (xs : List (Attempt n m)) (coin : Asset)
    (who : Fin n) :
    let ops := packets c (journal c s xs)
    (run c s xs).1.ledger.balance coin who + sumFor coin (Ledger.debit who) ops =
      s.ledger.balance coin who + sumFor coin (Ledger.credit who) ops :=
  deltas (replayExact c s xs) coin who

def contribution (who : Fin n) (l : Line n m) :=
  match l.attempt.call with
  | .accrue q _ => if who = l.attempt.actor then q else 0
  | _ => 0

def received (who : Fin n) (l : Line n m) :=
  match l.attempt.call with
  | .claim => if who = l.attempt.actor then l.pending else 0
  | _ => 0

/-- For each non-treasury wallet, the gross debit is exactly the sum of
that actor's admitted accruals, even if it also owns several members. -/
theorem gross (c : Config n) (ls : List (Line n m)) (who : Fin n) (away : who ≠ c.treasury) :
    sumFor c.asset (Ledger.debit who) (packets c ls) = (ls.map (contribution who)).sum ∧
    sumFor c.asset (Ledger.credit who) (packets c ls) = (ls.map (received who)).sum := by
  induction ls with
  | nil => exact ⟨rfl,rfl⟩
  | cons l ls ih =>
    cases call : l.attempt.call <;>
      simp [sumFor,packets,payment,call,Ledger.credit,Ledger.debit,contribution,
        received,away] at ih ⊢ <;> exact ih

theorem userBalance (c : Config n) (s : Registry n m) (xs : List (Attempt n m))
    (who : Fin n) (away : who ≠ c.treasury) :
    let ls := journal c s xs
    (run c s xs).1.ledger.balance c.asset who + (ls.map (contribution who)).sum =
      s.ledger.balance c.asset who + (ls.map (received who)).sum := by
  have eq := wallet c s xs c.asset who
  obtain ⟨spent,got⟩ := gross c (journal c s xs) who away
  simp only [spent,got] at eq
  exact eq

def reward (c : Config n) (i : Fin m) (l : Line n m) :=
  match l.attempt.call with
  | .accrue q _ =>
    match l.parent with
    | none => if i = l.attempt.member then q else 0
    | some p =>
      let direct := ReferralExecution.split c q
      (if i = l.attempt.member then direct else 0) + (if i = p then q - direct else 0)
  | _ => 0

def claiming (i : Fin m) (l : Line n m) :=
  match l.attempt.call with
  | .claim => decide (i = l.attempt.member)
  | _ => false

def payout (i : Fin m) (l : Line n m) := if claiming i l then l.pending else 0

private theorem addCredit (b : Book n m) (i j : Fin m) (q : Nat) :
    (creditTo b j q i).earned = (b i).earned + (if i = j then q else 0) ∧
    (creditTo b j q i).paid = (b i).paid ∧ (creditTo b j q i).count = (b i).count := by
  by_cases hit : i = j
  · subst j
    unfold creditTo
    split <;> simp [put] <;> omega
  simp [ReferralExecution.unaffected _ _ _ _ hit,hit]

private theorem single (safe : Rows c s.book) (ok : execute c s a = some t) (i : Fin m) :
    (t.book i).earned = (s.book i).earned + reward c i (line s a) ∧
    (t.book i).paid = (s.book i).paid + payout i (line s a) ∧
    (t.book i).count = (s.book i).count + (claiming i (line s a)).toNat := by
  have done := (executed ok).2
  cases call : a.call with
  | bind =>
    rw [call,ReferralExecution.execute] at done
    split at done
    · rename_i fresh
      cases done
      by_cases hit : i = a.member
      · subst i
        simp [line,reward,payout,claiming,put,call,safe.absent _ fresh.1,blank]
      simp [line,reward,payout,claiming,put,call,hit]
    contradiction
  | claim =>
    rw [call] at done
    rw [(ReferralExecution.claimed done).2.2.2.2.2]
    by_cases hit : i = a.member <;> simp [line,reward,payout,claiming,put,cleared,hit,call]
  | accrue q found =>
    rw [call] at done
    rw [(ReferralExecution.accrued done).2.2.2.2.2.2]
    have all (b : Book n m) (j : Fin m) (y : Nat) := addCredit b i j y
    cases h : (s.book a.member).parent <;>
      simp [line,reward,payout,claiming,call,allocate,h,(all _ _ _).1,
        (all _ _ _).2.1,(all _ _ _).2.2,Nat.add_assoc]

theorem memberTotals (cfg : valid c) (safe : Sound c base s)
    (xs : List (Attempt n m)) (i : Fin m) :
    let ls := journal c s xs
    let row := (run c s xs).1.book i
    row.earned = (s.book i).earned + (ls.map (reward c i)).sum ∧
    row.paid = (s.book i).paid + (ls.map (payout i)).sum ∧
    row.count = (s.book i).count + (ls.map (fun l => (claiming i l).toNat)).sum ∧
    row.pending + (ls.map (payout i)).sum = (s.book i).pending + (ls.map (reward c i)).sum := by
  induction xs generalizing s with
  | nil => simp [run,journal]
  | cons a xs ih =>
    cases h : execute c s a with
    | none => simp only [journal,run,h]; exact ih safe
    | some t =>
      obtain ⟨sound,_,_⟩ := ReferralExecution.preserves cfg safe (executed h).2
      obtain ⟨added,sent,count⟩ := single safe.rows h i
      obtain ⟨given,got,number,total⟩ := ih sound
      have before := safe.rows.exact i
      have after := sound.rows.exact i
      simp only [journal,run,h,List.map_cons,List.sum_cons]
      omega

/-- An intervening sequence must credit at least the next payout. Both
claims pay the originally bound actor regardless of intervening binds. -/
theorem again {b : Attempt n m} (cfg : valid c) (safe : Sound c base s)
    (first : execute c s a = some t) (claim : a.call = .claim)
    (xs : List (Attempt n m)) (next : execute c (run c t xs).1 b = some u)
    (repeatClaim : b.call = .claim) (same : a.member = b.member) :
    let r := (run c t xs).1.book a.member
    a.actor = b.actor ∧ 0 < r.pending ∧
    r.pending + ((journal c t xs).map (payout a.member)).sum =
      ((journal c t xs).map (reward c a.member)).sum := by
  have one := (executed first).2
  have two := (executed next).2
  rw [claim] at one
  rw [repeatClaim,← same] at two
  obtain ⟨actor,_,_,_,_,book⟩ := ReferralExecution.claimed one
  obtain ⟨later,pos,_⟩ := ReferralExecution.claimed two
  obtain ⟨sound,fixed,_⟩ := ReferralExecution.preserves cfg safe one
  have stable := fixed.trans (accounting cfg sound xs).2.1
  have retained := (stable a.member (by simp [actor])).1
  have total := (memberTotals cfg sound xs a.member).2.2.2
  have empty : (t.book a.member).pending = 0 := by simp [book,put,cleared]
  rw [empty,Nat.zero_add] at total
  exact ⟨Option.some.inj (actor.symm.trans (retained.symm.trans later)),pos,total⟩

/-- A positive liability has an existing asset definition. This is
automatic after deployment even when the initial treasury is empty. -/
def Funded (c : Config n) (s : Registry n m) :=
  ∀ i, 0 < (s.book i).pending → s.ledger.policy c.asset ≠ .absent

private theorem present {l out : Ledger.State n} {auth : Admit n} {coin : Asset}
    {src dst : Fin n} {q : Nat}
    (ok : Ledger.step auth l ⟨coin,.transfer src dst q⟩ = some out) :
    out.policy coin ≠ .absent := by
  rw [Ledger.transfer_policy ok]
  simp [Ledger.step,Ledger.allowed] at ok
  exact ok.1.2.1

theorem fundedStep (prior : Funded c s) (ok : execute c s a = some t) : Funded c t := by
  have done := (executed ok).2
  intro i positive
  cases call : a.call with
  | bind =>
    rw [call,ReferralExecution.execute] at done
    split at done
    · cases done
      by_cases same : i = a.member
      · simp [put,same,blank] at positive
      exact prior i (by simpa [put,same] using positive)
    contradiction
  | claim =>
    rw [call] at done
    exact present (ReferralExecution.claimed done).2.2.2.2.1
  | accrue =>
    rw [call] at done
    exact present (ReferralExecution.accrued done).2.2.2.2.2.1

theorem funded (prior : Funded c s) (xs : List (Attempt n m)) : Funded c (run c s xs).1 := by
  induction xs generalizing s with
  | nil => exact prior
  | cons a xs ih =>
    cases ok : execute c s a with
    | none => rw [run,ok]; exact ih prior
    | some t => rw [run,ok]; exact ih (fundedStep prior ok)

theorem backedMember (safe : Sound c base s) (i : Fin m) :
    (s.book i).pending ≤ s.ledger.balance c.asset c.treasury := by
  rw [safe.custody,due]
  have mem : (s.book i).pending ∈ (List.finRange m).map fun j => (s.book j).pending :=
    List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
  obtain ⟨l,r,eq⟩ := List.append_of_mem mem
  rw [eq,List.sum_append,List.sum_cons]
  omega

theorem available (safe : Sound c base s) (cash : Funded c s) (claim : a.call = .claim) :
    (∃ t, execute c s a = some t) ↔
    a.assetOps ∧ (s.book a.member).owner = some a.actor ∧ 0 < (s.book a.member).pending ∧
    c.threshold ≤ (s.book a.member).pending ∧ c.treasury ≠ a.actor ∧
    a.auth s.ledger ⟨c.asset,.transfer c.treasury a.actor (s.book a.member).pending⟩ := by
  constructor
  · rintro ⟨t,ok⟩
    obtain ⟨grant,h⟩ := executed ok
    rw [claim] at h
    obtain ⟨owner,pos,amount,apart,moved,_⟩ := ReferralExecution.claimed h
    exact ⟨by simpa [permitted,claim] using grant,owner,pos,amount,apart,(Ledger.exact_step moved).1⟩
  · rintro ⟨grant,owner,pos,amount,apart,auth⟩
    simp [execute,permitted,claim,grant,ReferralExecution.execute,owner,pos,amount,apart,
      Ledger.step,auth,Ledger.allowed,cash _ pos,backedMember safe]

end SoraSwap.CodeReferralHistory
