/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OperatorExecution
import SoraSwap.Accounting

/-! Chronological execution of arbitrary operator attempts with changing
roles and ledger admission. The ledger journal retains every successful
payment in order. A rejected attempt contributes a silent receipt. -/
namespace SoraSwap.CodeOperatorHistory
open OperatorExecution (Context Call Result Receipt Task Flow State Service Right Stable
  Sound Solvent History owed paidBy paidTo received charged forId increase paid available)
open OperatorExecution.Projection (initial execute applyCall silent role move delaySlots)
open Ledger (Asset Op Admit)

variable {n m : Nat}

structure Attempt (n m : Nat) where
  ctx : Context n
  call : Call n m

def run (tick : Asset → Nat) :
    State n m → List (Attempt n m) → State n m × List Bool
  | s,[] => (s,[])
  | s,a :: xs =>
    match execute tick a.ctx s a.call with
    | none =>
      let later := run tick s xs
      (later.1,false :: later.2)
    | some out =>
      let later := run tick out.state xs
      (later.1,true :: later.2)

def journal (tick : Asset → Nat) :
    State n m → List (Attempt n m) → List (Receipt n m)
  | _,[] => []
  | s,a :: xs =>
    let first := applyCall tick a.ctx s a.call
    first.receipt :: journal tick first.state xs

def payments : Flow n → List (Op n)
  | .none => []
  | .deposit coin src dst q | .release coin src dst q => [⟨coin,.transfer src dst q⟩]

def packets (rs : List (Receipt n m)) := rs.flatMap (fun r => payments r.flow)

def accepted : List (Attempt n m) → List Bool → List (Attempt n m)
  | a :: xs,true :: bits => a :: accepted xs bits
  | _ :: xs,false :: bits => accepted xs bits
  | _,_ => []

variable {tick : Asset → Nat} {s t : State n m} {xs : List (Attempt n m)}
  {a : Attempt n m} {out : Result n m} {i : Fin m}

theorem first (tick : Asset → Nat) (s : State n m) (a : Attempt n m) (xs : List (Attempt n m)) :
    let hit := execute tick a.ctx s a.call
    let t := applyCall tick a.ctx s a.call
    let later := run tick t.state xs
    run tick s (a :: xs) = (later.1,hit.isSome :: later.2) := by
  cases h : execute tick a.ctx s a.call <;> simp [run,applyCall,h]

theorem cut (tick : Asset → Nat) (s : State n m) (xs ys : List (Attempt n m)) :
    let left := run tick s xs
    let right := run tick left.1 ys
    run tick s (xs ++ ys) = (right.1,left.2 ++ right.2) ∧
      journal tick s (xs ++ ys) = journal tick s xs ++ journal tick left.1 ys := by
  induction xs generalizing s with
  | nil => simp [run,journal]
  | cons a xs ih =>
    obtain ⟨eq,logs⟩ := ih (applyCall tick a.ctx s a.call).state
    simp only [List.cons_append,first,journal,eq,logs,and_self]

theorem position (tick : Asset → Nat) (s : State n m) (xs : List (Attempt n m))
    (a : Attempt n m) (ys : List (Attempt n m)) :
    let pre := run tick s xs
    let mid := applyCall tick a.ctx pre.1 a.call
    let tail := run tick mid.state ys
    run tick s (xs ++ a :: ys) =
      (tail.1,pre.2 ++ (execute tick a.ctx pre.1 a.call).isSome :: tail.2) ∧
    journal tick s (xs ++ a :: ys) =
      journal tick s xs ++ mid.receipt :: journal tick mid.state ys := by
  simpa only [first,journal] using cut tick s xs (a :: ys)

theorem lengths (tick : Asset → Nat) (s : State n m) (xs : List (Attempt n m)) :
    (run tick s xs).2.length = xs.length ∧ (journal tick s xs).length = xs.length := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨one,two⟩ := ih (applyCall tick a.ctx s a.call).state
    simp only [first,journal,List.length_cons,one,two,and_self]

theorem omitRejected (tick : Asset → Nat) (s : State n m) (xs : List (Attempt n m)) :
    let result := run tick s xs
    let kept := accepted xs result.2
    run tick s kept = (result.1,List.replicate kept.length true) ∧
      packets (journal tick s kept) = packets (journal tick s xs) := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    cases h : execute tick a.ctx s a.call with
    | none =>
      simpa [run,journal,applyCall,h,accepted,silent,packets,payments] using ih s
    | some t =>
      obtain ⟨eq,logs⟩ := ih t.state
      simp only [packets] at logs
      simp [run,journal,applyCall,h,accepted,eq,packets,logs,List.replicate_succ]

theorem grants (tick : Asset → Nat) (s : State n m) (xs : List (Attempt n m)) :
    ∀ a ∈ accepted xs (run tick s xs).2, a.ctx.granted (role a.call) = true := by
  induction xs generalizing s with
  | nil => simp [accepted]
  | cons a xs ih =>
    cases h : execute tick a.ctx s a.call with
    | none => simpa [run,h,accepted] using ih s
    | some t =>
      simp only [run,h,accepted,List.mem_cons]
      intro b hit
      rcases hit with rfl | inside
      · exact (OperatorExecution.authorized h).1
      · exact ih _ b inside

theorem history (tick : Asset → Nat) (s : State n m) (xs : List (Attempt n m)) :
    History tick (fun _ _ => True) s (journal tick s xs).reverse (run tick s xs).1 := by
  have append (t : State n m) (ys : List (Attempt n m)) (rs : List (Receipt n m))
      (prior : History tick (fun _ _ => True) s rs t) :
      History tick (fun _ _ => True) s ((journal tick t ys).reverse ++ rs)
        (run tick t ys).1 := by
    induction ys generalizing t rs with
    | nil => exact prior
    | cons a ys ih =>
      simp only [first,journal,List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ih _ _ (prior.next a.ctx a.call trivial)
  simpa using append s xs [] .start

theorem accounting (scales : ∀ a, 0 < tick a) (safe : Sound tick s) (xs : List (Attempt n m)) :
    let result := run tick s xs
    let rs := journal tick s xs
    Sound tick result.1 ∧ Stable s result.1 ∧ result.1.ledger.supply = s.ledger.supply ∧
      (∀ a i, result.1.ledger.balance a i + owed s a i + paidBy a i rs =
        s.ledger.balance a i + owed result.1 a i + paidTo a i rs) ∧
      result.2.length = xs.length := by
  obtain ⟨sound,stable,supply,flow⟩ := OperatorExecution.accounting scales safe (history tick s xs)
  exact ⟨sound,stable,supply,by simpa [paidBy,paidTo] using flow,(lengths ..).1⟩

theorem solvent (scales : ∀ a, 0 < tick a) (safe : Sound tick s) (xs : List (Attempt n m)) :
    let rs := journal tick s xs
    Solvent (run tick s xs).1 ↔
      ∀ a i, owed s a i + paidBy a i rs ≤ s.ledger.balance a i + paidTo a i rs := by
  simpa [paidBy,paidTo] using OperatorExecution.solvency_iff scales safe (history tick s xs)

theorem rights (tick : Asset → Nat) (s : State n m) (xs : List (Attempt n m))
    (r : Right) (i : Fin m) :
    let rs := journal tick s xs
    available r (run tick s xs).1 i + (rs.map (forId i (paid r))).sum =
      available r s i + (rs.map (forId i (increase r))).sum := by
  simpa using OperatorExecution.rights (history tick s xs) r i

theorem noReplay (scales : ∀ a, 0 < tick a) (safe : Sound tick s) (ctx : Context n)
    (r : Right) (ok : execute tick ctx s (.act i (OperatorExecution.collect r)) = some out)
    (xs : List (Attempt n m))
    (nothing : ((journal tick out.state xs).map (forId i (increase r))).sum = 0)
    (other : Context n) :
    execute tick other (run tick out.state xs).1 (.act i (OperatorExecution.collect r)) = none :=
  OperatorExecution.no_replay scales safe ok (history tick out.state xs) (by simpa using nothing) other

theorem moved {ctx : Context n} {call : Call n m}
    (ok : execute tick ctx s call = some out) :
    move ctx.auth s.ledger out.receipt.flow = some out.state.ledger := by
  cases call with
  | register =>
    obtain ⟨_,_,_,rfl⟩ := OperatorExecution.registered ok
    rfl
  | setDelay =>
    obtain ⟨_,_,_,rfl⟩ := OperatorExecution.delay_change ok
    rfl
  | act =>
    obtain ⟨_,_,_,_,_,payment,rfl⟩ := OperatorExecution.acted ok
    exact payment

theorem posted {ctx : Context n} {call : Call n m}
    (ok : execute tick ctx s call = some out) :
    Ledger.run ctx.auth s.ledger (payments out.receipt.flow) = some out.state.ledger := by
  have ran := moved ok
  cases h : out.receipt.flow <;> rw [h,move] at ran
  · exact ran
  all_goals
    split at ran
    · rw [payments,Ledger.run,ran]; rfl
    · contradiction

def replay : Ledger.State n → List (Attempt n m) → List (Receipt n m) → Option (Ledger.State n)
  | l,[],[] => some l
  | l,a :: rest,r :: rs =>
    (Ledger.run a.ctx.auth l (payments r.flow)).bind fun u => replay u rest rs
  | _,_,_ => none

theorem replayExact (tick : Asset → Nat) (s : State n m) (xs : List (Attempt n m)) :
    replay s.ledger xs (journal tick s xs) = some (run tick s xs).1.ledger := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simp only [journal,applyCall,run]
    cases hit : execute tick a.ctx s a.call with
    | none => exact ih s
    | some result =>
      simp only [Option.getD_some,replay,posted hit,Option.bind_some]
      exact ih result.state

theorem wallet (tick : Asset → Nat) (s : State n m) (xs : List (Attempt n m))
    (coin : Asset) (who : Fin n) :
    let ops := packets (journal tick s xs)
    (run tick s xs).1.ledger.balance coin who + Accounting.sumFor coin (Ledger.debit who) ops =
      s.ledger.balance coin who + Accounting.sumFor coin (Ledger.credit who) ops := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    cases h : execute tick a.ctx s a.call with
    | none => simpa [run,journal,applyCall,silent,payments,packets,h] using ih s
    | some result =>
      have now := (Accounting.exact_batch coin who (posted h)).1
      have later := ih result.state
      simp only [run,journal,applyCall,h,Option.getD_some,packets,List.flatMap_cons,Accounting.sumFor,
        List.map_append,List.sum_append] at now later ⊢
      omega

def free (s : State n m) (coin : Asset) (who : Fin n) :=
  s.ledger.balance coin who - owed s coin who

def affordable (s : State n m) : Flow n → Bool
  | .deposit coin src _ q => decide (q ≤ free s coin src)
  | _ => true

theorem localBudget (scales : ∀ a, 0 < tick a) (safe : Sound tick s) (held : Solvent s)
    (ok : execute tick a.ctx s a.call = some out) :
    Solvent out.state ↔ affordable s out.receipt.flow = true := by
  have flow := (OperatorExecution.preserves scales safe ok).flow
  cases h : out.receipt.flow with
  | none | release =>
    refine ⟨fun _ => rfl,fun _ coin who => ?_⟩
    have change := flow coin who
    have prior := held coin who
    simp only [h,charged] at change
    omega
  | deposit coin src dst q =>
    rw [affordable,decide_eq_true_eq,free]
    constructor
    · intro last
      have change := flow coin src
      have after := last coin src
      simp only [h,charged,received,OperatorExecution.amountAt,and_self,ite_true] at change
      omega
    · intro budget a i
      have prior := held a i
      have change := flow a i
      simp only [h,charged,received,OperatorExecution.amountAt] at change
      split at change
      · rename_i same
        rw [same.1,same.2] at change prior ⊢
        omega
      · omega

def funded (tick : Asset → Nat) : State n m → List (Attempt n m) → Prop
  | _,[] => True
  | s,a :: xs =>
    let next := applyCall tick a.ctx s a.call
    affordable s next.receipt.flow = true ∧ funded tick next.state xs

def Every (tick : Asset → Nat) (s : State n m) (xs : List (Attempt n m)) :=
  ∀ left right, xs = left ++ right → Solvent (run tick s left).1

theorem each (scales : ∀ a, 0 < tick a) (safe : Sound tick s) (held : Solvent s)
    (xs : List (Attempt n m)) :
    Every tick s xs ↔ funded tick s xs := by
  induction xs generalizing s with
  | nil =>
    constructor
    · exact fun _ => trivial
    · intro _ left right eq
      cases left <;> first | exact held | contradiction
  | cons a xs ih =>
    let next := applyCall tick a.ctx s a.call
    have eq : Solvent next.state ↔ affordable s next.receipt.flow = true := by
      unfold next applyCall
      cases h : execute tick a.ctx s a.call with
      | none => exact ⟨fun _ => rfl,fun _ => held⟩
      | some out => exact localBudget scales safe held h
    have sound := (OperatorExecution.attempted scales safe a.ctx a.call).sound
    constructor
    · intro all
      have now : Solvent next.state := by
        have sol := all [a] xs rfl
        rw [first] at sol
        exact sol
      refine ⟨eq.mp now,(ih sound now).mp ?_⟩
      intro left right e
      simpa only [first] using all (a :: left) right (by rw [e]; rfl)
    · rintro ⟨budget,rest⟩ left right e
      cases left with
      | nil => exact held
      | cons head tail =>
        simp only [List.cons_append,List.cons.injEq] at e
        rw [← e.1,first]
        exact (ih sound (eq.mpr budget)).mpr rest tail right e.2

/-- Example host policy. Guard only a debit of the actor, so an owner
who is also a vault can still receive funds from a different vault. -/
def protect (s : State n m) (a : Attempt n m) : Attempt n m :=
  {a with ctx := {a.ctx with
    auth := fun l op => a.ctx.auth l op && decide (Ledger.debit a.ctx.actor op.action ≤ free s op.asset a.ctx.actor)}}

theorem noRaid (s : State n m) (a : Attempt n m) :
    OperatorExecution.FreeFunds s (protect s a).ctx := by
  intro coin dst q grant
  simpa [protect,Ledger.debit,free] using (Bool.and_eq_true_iff.mp grant).2

def restrict (tick : Asset → Nat) :
    State n m → List (Attempt n m) → List (Attempt n m)
  | _,[] => []
  | s,a :: xs =>
    let checked := protect s a
    checked :: restrict tick (applyCall tick checked.ctx s checked.call).state xs

theorem protectedHistory (tick : Asset → Nat) (s : State n m) (xs : List (Attempt n m)) :
    let acts := restrict tick s xs
    History tick OperatorExecution.FreeFunds s (journal tick s acts).reverse (run tick s acts).1 := by
  have append (t : State n m) (ys : List (Attempt n m)) (rs : List (Receipt n m))
      (prior : History tick OperatorExecution.FreeFunds s rs t) :
      let acts := restrict tick t ys
      History tick OperatorExecution.FreeFunds s ((journal tick t acts).reverse ++ rs)
        (run tick t acts).1 := by
    induction ys generalizing t rs with
    | nil => exact prior
    | cons a ys ih =>
      simp only [restrict,first,journal,List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ih _ _ (prior.next _ _ (noRaid t a))
  simpa using append s xs [] .start

theorem protectedRun (scales : ∀ a, 0 < tick a) (safe : Sound tick s) (held : Solvent s)
    (xs : List (Attempt n m)) :
    let t := (run tick s (restrict tick s xs)).1
    Solvent t ∧ Sound tick t ∧ Stable s t ∧ t.ledger.supply = s.ledger.supply := by
  have hist := protectedHistory tick s xs
  obtain ⟨sound,stable,supply,_⟩ := OperatorExecution.accounting scales safe hist
  exact ⟨OperatorExecution.solvent scales safe held hist,sound,stable,supply⟩

def due (s : State n m) (i : Fin m) :=
  ((s.book i).map fun x => x.funds.due).getD 0

/-- A second successful request replaces the release slot for *all*
pending bonds. Reading a new global delay cannot reset it retroactively. -/
def scheduled (i : Fin m) :
    Nat → Option Nat → List (Attempt n m) → List Bool → Nat
  | current,_,[],_ => current
  | current,_,_,[] => current
  | current,delay,_ :: xs,false :: bits => scheduled i current delay xs bits
  | current,delay,a :: xs,true :: bits =>
    match a.call with
    | .setDelay slots => scheduled i current (some slots) xs bits
    | .act j (.request _) =>
      scheduled i (if i = j then a.ctx.now + delaySlots delay else current) delay xs bits
    | _ => scheduled i current delay xs bits

theorem schedule (tick : Asset → Nat) (s : State n m) (xs : List (Attempt n m)) (i : Fin m) :
    due (run tick s xs).1 i = scheduled i (due s i) s.delay xs (run tick s xs).2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [run]
    cases hit : execute tick a.ctx s a.call with
    | none => exact ih s
    | some out =>
      simp only [ih,scheduled]
      cases h : a.call <;> rw [h] at hit
      case register j terms =>
        obtain ⟨_,empty,_,rfl⟩ := OperatorExecution.registered hit
        by_cases eq : i = j
        · simp [due,OperatorExecution.Projection.put,eq,empty,Staking.Operator.initial]
        · simp [due,OperatorExecution.Projection.put,eq]
      case setDelay =>
        obtain ⟨_,_,_,rfl⟩ := OperatorExecution.delay_change hit
        rfl
      case act j task =>
        obtain ⟨x,p,l,seen,plan,_,rfl⟩ := OperatorExecution.acted hit
        cases task <;> simp only [OperatorExecution.Projection.prepare] at plan <;>
          split at plan <;> try contradiction
        all_goals
          cases plan
          by_cases eq : i = j <;> simp [due,OperatorExecution.Projection.put,eq,seen]

end SoraSwap.CodeOperatorHistory
