/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EscrowCash

/-!
Intent settlement over a fixed custody account. Every attempt has its own
actor, slot and admission policy. Each produces one bit,
including failures. Successful attempts alone change balances or records.
-/
namespace SoraSwap.CodeIntentHistory
open Escrow (Config Offer State Row Sound Move write)
open EscrowExecution (Context Call Result History Covered Separate reserved due units closing)
open EscrowExecution.Projection (execute perform fund applyCall)
open EscrowJournal (record leg)
open Ledger (Asset Op Admit)
open Accounting (sumFor)

variable {n : Nat}

def Local (s : State n) :=
  ∀ i r, s.book i = some r → ∃ output minimum bps nonce,
    r.terms.kind = .intent output minimum bps nonce

structure Attempt (n : Nat) where
  ctx : Context n
  id : Nat
  call : Call n

def run (c : Config n) : State n → List (Attempt n) → State n × List Bool
  | s,[] => (s,[])
  | s,a :: xs =>
    match execute .router c a.ctx s a.id a.call with
    | none =>
      let rest := run c s xs
      (rest.1,false :: rest.2)
    | some out =>
      let rest := run c out.state xs
      (rest.1,true :: rest.2)

variable {c : Config n} {s t : State n} {ctx : Context n} {id : Nat}
  {i : Call n} {out : Result n} {a : Attempt n} {xs : List (Attempt n)}

private theorem opened {coin output q minimum : Nat} {bps expiry nonce : Int}
    (ok : execute .router c ctx s id (.openIntent coin output q minimum bps expiry nonce) = some out) :
    s.book id = none ∧ out.receipt = none ∧
    out.state.book id =
      some ⟨⟨ctx.actor,coin,q,expiry.toNat,.intent output minimum bps.toNat nonce.toNat⟩,ctx.slot,none⟩ := by
  have admission := (EscrowExecution.admitted ok).2.2
  rw [perform] at admission
  split at admission
  · rw [fund] at admission
    split at admission
    · rename_i fresh
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp admission
      exact ⟨Option.isNone_iff_eq_none.mp fresh,rfl,by simp [write]⟩
    contradiction
  contradiction

private theorem kind (ok : execute .router c ctx s id i = some out) :
    (∃ coin output q minimum bps expiry nonce, i = .openIntent coin output q minimum bps expiry nonce) ∨ closing i := by
  cases i with
  | openIntent => exact .inl ⟨_,_,_,_,_,_,_,rfl⟩
  | openEscrow =>
    have h := (EscrowExecution.admitted ok).2.2
    simp [perform] at h
  | _ => exact .inr trivial

theorem localStep (localBook : Local s)
    (ok : execute .router c ctx s id i = some out) : Local out.state := by
  intro j r seen
  by_cases eq : j = id
  · subst j
    rcases kind ok with ⟨coin,output,q,minimum,bps,expiry,nonce,rfl⟩ | close
    · rw [(opened ok).2.2] at seen
      cases seen
      exact ⟨_,_,_,_,rfl⟩
    · obtain ⟨step,_,_,receipt⟩ := EscrowExecution.resolved close ok
      rw [receipt] at step
      obtain ⟨o,slot,fresh,stored,_⟩ := Escrow.receipt_binding step
      rw [stored] at seen
      cases seen
      exact localBook id ⟨o,slot,none⟩ fresh
  · have other : out.state.book j = s.book j := by
      have step := EscrowExecution.refinement ok
      generalize out.state = u at step ⊢
      generalize out.receipt = rc at step
      cases step <;> simp [write,eq]
    exact localBook j r (other ▸ seen)

theorem cut (c : Config n) (s : State n) (xs ys : List (Attempt n)) :
    let left := run c s xs
    let right := run c left.1 ys
    run c s (xs ++ ys) = (right.1,left.2 ++ right.2) := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons a xs ih =>
    cases hit : execute .router c a.ctx s a.id a.call <;> simp [run,hit,ih]

theorem length (c : Config n) (s : State n) (xs : List (Attempt n)) :
    (run c s xs).2.length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    cases hit : execute .router c a.ctx s a.id a.call <;> simp [run,hit,ih]

theorem history (c : Config n) (s : State n) (xs : List (Attempt n)) :
    History .router c s (run c s xs).1 := by
  have go (ys : List (Attempt n)) (u : State n) (prior : History .router c s u) :
      History .router c s (run c u ys).1 := by
    induction ys generalizing u with
    | nil => exact prior
    | cons a ys ih =>
      have step := prior.next a.ctx a.id a.call
      cases hit : execute .router c a.ctx u a.id a.call <;>
        simp only [run,applyCall,hit,Option.map_some,Option.getD_some,Option.map_none,
          Option.getD_none] at step ⊢ <;> exact ih _ step
  exact go xs s .start

theorem localRun (localBook : Local s) (c : Config n) (xs : List (Attempt n)) :
    Local (run c s xs).1 := by
  induction xs generalizing s with
  | nil => exact localBook
  | cons a xs ih =>
    cases hit : execute .router c a.ctx s a.id a.call with
    | none => rw [run,hit]; exact ih localBook
    | some out => rw [run,hit]; exact ih (localStep localBook hit)

theorem protectedRun (safe : Sound c s) (held : Covered c s) (separate : Separate c s)
    (xs : List (Attempt n)) :
    let t := (run c s xs).1
    Sound c t ∧ t.ledger.supply = s.ledger.supply ∧ Covered c t ∧ Separate c t := by
  have steps := EscrowExecution.run (history c s xs)
  have eq := Escrow.conservation safe steps
  exact ⟨eq.1,eq.2,EscrowExecution.custody safe held separate steps⟩

/-- Accepted attempts keep their original positions relative to one another. -/
def accepted : List (Attempt n) → List Bool → List (Attempt n)
  | a :: ys, true :: bs => a :: accepted ys bs
  | _ :: ys, false :: bs => accepted ys bs
  | _,_ => []

/-- A true bit gives a successful execution at the state immediately before
its attempt, and the rest of the history starts at that execution's result. -/
theorem locate (hit : a ∈ accepted xs (run c s xs).2) :
    ∃ pre post out, xs = pre ++ a :: post ∧
      execute .router c a.ctx (run c s pre).1 a.id a.call = some out ∧
      (run c s xs).1 = (run c out.state post).1 := by
  induction xs generalizing s with
  | nil => simp [accepted] at hit
  | cons b xs ih =>
    cases h : execute .router c b.ctx s b.id b.call with
    | none =>
      simp only [run,h,accepted] at hit
      obtain ⟨pre,post,out,eq,done,last⟩ := ih hit
      exact ⟨b :: pre,post,out,by rw [List.cons_append,eq],
        by simpa [run,h] using done,by simpa [run,h] using last⟩
    | some u =>
      simp only [run,h,accepted,List.mem_cons] at hit
      rcases hit with rfl | tail
      · exact ⟨[],xs,u,rfl,h,by simp [run,h]⟩
      obtain ⟨pre,post,out,eq,done,last⟩ := ih tail
      exact ⟨b :: pre,post,out,by rw [List.cons_append,eq],
        by simpa [run,h] using done,by simpa [run,h] using last⟩

def exit : Call n → Bool
  | .openEscrow .. | .openIntent .. => false
  | _ => true

def key (a : Attempt n) := (a.id,exit a.call)

private theorem closes (i : Call n) : exit i = true ↔ closing i := by
  cases i <;> simp [exit,closing]

private theorem blocked (ok : execute .router c ctx s id i = some out)
    (later : History .router c out.state t) (other : Context n) (action : Call n)
    (same : exit action = exit i) : execute .router c other t id action = none := by
  rcases kind ok with ⟨coin,output,q,minimum,bps,expiry,nonce,rfl⟩ | close
  · have stored := (opened ok).2.2
    have seen := EscrowCash.retained (EscrowExecution.run later)
      (congrArg (Option.map Row.terms) stored)
    cases h : execute .router c other t id action with
    | none => rfl
    | some u =>
      rcases kind h with ⟨_,_,_,_,_,_,_,rfl⟩ | close
      · rw [(opened h).1] at seen
        contradiction
      rw [(closes action).mpr close] at same
      contradiction
  exact EscrowExecution.no_replay close ok later other action

/-- A successful exit permanently blocks every method on the same ID,
even if actor, slot and admission change. -/
theorem final (hit : a ∈ accepted xs (run c s xs).2) (close : closing a.call)
    (other : Context n) (action : Call n) :
    execute .router c other (run c s xs).1 a.id action = none := by
  obtain ⟨pre,post,out,_,ok,last⟩ := locate hit
  rw [last]
  exact EscrowExecution.no_replay close ok (history c out.state post) other action

/-- Every ID occurs at most once as an opening and at most once as an
exit across fill and cancellation. -/
theorem unique (c : Config n) (s : State n) (xs : List (Attempt n)) :
    ((accepted xs (run c s xs).2).map key).Nodup := by
  induction xs generalizing s with
  | nil => simp [accepted]
  | cons a xs ih =>
    cases h : execute .router c a.ctx s a.id a.call with
    | none => simp only [run,h,accepted]; exact ih s
    | some out =>
      simp only [run,h,accepted,List.map_cons,List.nodup_cons]
      refine ⟨?_,ih out.state⟩
      intro mem
      obtain ⟨b,hit,eq⟩ := List.mem_map.mp mem
      obtain ⟨pre,_,_,_,ok,_⟩ := locate hit
      obtain ⟨same,phase⟩ := Prod.mk.inj eq
      rw [same,blocked h (history c out.state pre) b.ctx b.call phase] at ok
      contradiction

private theorem reserveUpdate (s : State n) (id : Nat) (r : Row n) (l : Ledger.State n)
    (coin : Asset) (ids : List Nat) (distinct : ids.Nodup) (mem : id ∈ ids) :
    reserved (write s id r l) coin ids + due coin (s.book id) =
      reserved s coin ids + due coin (some r) := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem mem
  have old (js : List Nat) (fresh : id ∉ js) :
      js.map (fun j => due coin ((write s id r l).book j)) =
      js.map (fun j => due coin (s.book j)) := by
    apply List.map_congr_left
    intro j hit
    have diff : j ≠ id := by rintro rfl; contradiction
    simp [write,diff]
  obtain ⟨_,rest,separate⟩ := List.nodup_append.mp distinct
  have first := old pre (fun h => separate id h id (by simp) rfl)
  have last := old post (List.nodup_cons.mp rest).1
  simp only [reserved,List.map_append,List.map_cons,List.sum_append,List.sum_cons,first,last]
  have updated : (write s id r l).book id = some r := by simp [write]
  rw [updated]
  omega

private theorem balances {auth : Admit n} {l u : Ledger.State n}
    {currency q : Nat} {src dst : Fin n} (paid : Move auth l currency src dst q u) (coin : Asset) :
    u.balance coin src + units coin currency q = l.balance coin src ∧
    u.balance coin dst = l.balance coin dst + units coin currency q := by
  have facts := Escrow.transfer_exact paid
  by_cases same : coin = currency
  · subst coin
    unfold Move at paid
    split at paid
    · rename_i zero
      simp [paid,zero,units]
    simpa [units,paid.1,Ne.symm paid.1] using And.intro (facts.1 src) (facts.1 dst)
  simp [facts.2.1 coin same,units,same]

private theorem apart {auth : Admit n} {result : Option (Escrow.Receipt n)}
    (distinct : Separate c s) (step : Escrow.Step c auth s id result t) : Separate c t := by
  intro i row found
  cases step with
  | fund o slot out fresh terms moved =>
    by_cases same : i = id
    · simp [write, same] at found
      subst row
      unfold Move at moved
      rw [ite_eq_right (Nat.ne_of_gt terms.1)] at moved
      exact moved.1
    exact distinct i row (by simpa [write, same] using found)
  | finish o slot receipt out seen settled =>
    by_cases same : i = id
    · simp [write, same] at found
      subst row
      exact (distinct _ _ seen : o.owner ≠ c.custody)
    exact distinct i row (by simpa [write, same] using found)

private theorem preserve {auth : Admit n} {receipt : Option (Escrow.Receipt n)}
    (safe : Sound c s) (separate : Separate c s)
    (step : Escrow.Step c auth s id receipt t)
    (coin : Asset) (ids : List Nat) (distinct : ids.Nodup) (mem : id ∈ ids) :
    t.ledger.balance coin c.custody + reserved s coin ids =
      s.ledger.balance coin c.custody + reserved t coin ids := by
  cases step with
  | fund o slot l fresh _ moved =>
    have change := reserveUpdate s id ⟨o,slot,none⟩ l coin ids distinct mem
    simp only [fresh,due,Nat.add_zero] at change
    rw [change]
    change l.balance coin c.custody + _ = _
    rw [(balances moved coin).2]
    omega
  | finish o slot r l found paid =>
    have moved := EscrowExecution.release_exact (o := o) (safe.2 id _ found)
      (separate id _ found) paid coin
    have change := reserveUpdate s id ⟨o,slot,some r⟩ l coin ids distinct mem
    simp only [found,due,Nat.add_zero] at change
    change l.balance coin c.custody + _ = _
    rw [← change,← moved]
    omega

/-- The surplus above open obligations is exactly preserved for every
asset and every finite scope including all attempted identifiers. This
also works when the scope has inactive or previously closed rows. -/
theorem surplus (safe : Sound c s) (separate : Separate c s) (xs : List (Attempt n))
    (coin : Asset) (ids : List Nat) (distinct : ids.Nodup)
    (all : ∀ a ∈ xs, a.id ∈ ids) :
    let t := (run c s xs).1
    t.ledger.balance coin c.custody + reserved s coin ids =
      s.ledger.balance coin c.custody + reserved t coin ids := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    have tail : ∀ b ∈ xs, b.id ∈ ids := fun b h => all b (List.mem_cons_of_mem _ h)
    cases hit : execute .router c a.ctx s a.id a.call with
    | none => rw [run,hit]; exact ih safe separate tail
    | some out =>
      have ref := EscrowExecution.refinement hit
      have one := preserve safe separate ref coin ids distinct (all a (by simp))
      specialize ih (Escrow.conservation safe (.next (.refl s) ref)).1 (apart separate ref) tail
      simp only [run,hit] at ih ⊢
      omega

/-- Reconstruct funding from the call and exits from the final stored offer.
A later status change can never substitute a new recipient or amount. -/
def payment (c : Config n) (t : State n) (id : Nat) (actor : Fin n) : Call n → List (Op n)
  | .openIntent coin _ q .. => leg coin actor c.custody q
  | .openEscrow .. | .accept .. | .trigger | .refund => []
  | call => match (t.book id).map Row.terms with
    | some o => EscrowCash.plan c o actor call
    | none => []

theorem recover (ok : execute .router c ctx s id i = some out)
    (later : History .router c out.state t) :
    payment c t id ctx.actor i = record c out.state id := by
  obtain ⟨_,stored,eq⟩ := EscrowCash.recorded ok
  have seen := EscrowCash.retained (EscrowExecution.run later) stored
  have legal := EscrowJournal.routed ok
  generalize EscrowJournal.name .router i = name at legal
  rw [eq]
  cases legal <;> simp [payment,seen,EscrowCash.plan]

def packets (c : Config n) (t : State n) (xs : List (Attempt n)) :=
  xs.flatMap fun a => payment c t a.id a.ctx.actor a.call

def replay (c : Config n) (t : State n) : Ledger.State n → List (Attempt n) →
    Option (Ledger.State n)
  | l,[] => some l
  | l,a :: ys => do
    let next ← Ledger.run a.ctx.auth l (payment c t a.id a.ctx.actor a.call)
    replay c t next ys

/-- Even when admission depends on the intermediate ledger, the accepted
positions and the final offer book reproduce the exact ledger in order. -/
theorem replayExact (c : Config n) (s : State n) (xs : List (Attempt n)) :
    let result := run c s xs
    replay c result.1 s.ledger (accepted xs result.2) = some result.1.ledger := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    cases hit : execute .router c a.ctx s a.id a.call with
    | none => simp only [run,hit,accepted]; exact ih s
    | some out =>
      simp only [run,hit,accepted,replay,recover hit (history c out.state xs),
        EscrowJournal.saved (EscrowExecution.refinement hit)]
      exact ih out.state

private theorem deltas {l u : Ledger.State n} (ok : replay c t l xs = some u)
    (coin : Asset) (who : Fin n) :
    u.balance coin who + sumFor coin (Ledger.debit who) (packets c t xs) =
      l.balance coin who + sumFor coin (Ledger.credit who) (packets c t xs) := by
  induction xs generalizing l with
  | nil => simp [replay] at ok; simp [packets,sumFor,ok]
  | cons a xs ih =>
    cases hit : Ledger.run a.ctx.auth l (payment c t a.id a.ctx.actor a.call) with
    | none => simp [replay,hit] at ok
    | some out =>
      have one := (Accounting.exact_batch coin who hit).1
      simp [replay,hit] at ok
      specialize ih ok
      simp only [packets,List.flatMap_cons,sumFor,List.map_append,List.sum_append] at one ih ⊢
      omega

theorem wallet (c : Config n) (s : State n) (xs : List (Attempt n)) (coin : Asset) (who : Fin n) :
    let result := run c s xs
    let ops := packets c result.1 (accepted xs result.2)
    result.1.ledger.balance coin who + sumFor coin (Ledger.debit who) ops =
      s.ledger.balance coin who + sumFor coin (Ledger.credit who) ops :=
  deltas (replayExact c s xs) coin who

/-- Outside custody, only funding and non-self solver deliveries can debit a wallet. -/
def principal (t : State n) (id : Nat) (coin : Asset) (who actor : Fin n) : Call n → Nat
  | .openIntent currency _ q .. => if who = actor ∧ coin = currency then q else 0
  | .fill q => match (t.book id).map Row.terms with
    | some o => match o.kind with
      | .intent output .. => if who = actor ∧ coin = output ∧ actor ≠ o.owner then q else 0
      | _ => 0
    | none => 0
  | _ => 0

def funded (t : State n) (coin : Asset) (who : Fin n) (xs : List (Attempt n)) :=
  (xs.map (fun a => principal t a.id coin who a.ctx.actor a.call)).sum

private theorem debit (coin currency : Asset) (who src dst : Fin n) (q : Nat) :
    sumFor coin (Ledger.debit who) (leg currency src dst q) =
      if who = src ∧ coin = currency then q else 0 := by
  by_cases zero : q = 0
  · simp [leg,zero,sumFor]
  by_cases owner : who = src <;>
    simp [leg,zero,sumFor,Ledger.debit,owner,eq_comm (a := currency)]

private theorem add (coin : Asset) (f : Ledger.Action n → Nat) (xs ys : List (Op n)) :
    sumFor coin f (xs ++ ys) = sumFor coin f xs + sumFor coin f ys := by
  simp [sumFor]

private theorem charge (c : Config n) (t : State n) (id : Nat) (coin : Asset)
    (who actor : Fin n) (away : who ≠ c.custody) (i : Call n) :
    sumFor coin (Ledger.debit who) (payment c t id actor i) =
      principal t id coin who actor i := by
  cases i with
  | openIntent => exact debit _ _ _ _ _ _
  | fill | cancel =>
    cases stored : (t.book id).map Row.terms with
    | none => simp [payment,stored,principal,sumFor]
    | some o =>
      cases h : o.kind <;> by_cases same : actor = o.owner <;>
        simp [payment,stored,EscrowCash.plan,h,principal,add,debit,away,same] <;> rfl
  | _ => rfl

/-- For every non-custody wallet the gross debit consists exactly of the
actor's accepted deposits and output deliveries in the requested asset. -/
theorem gross (c : Config n) (t : State n) (xs : List (Attempt n)) (coin : Asset)
    (who : Fin n) (away : who ≠ c.custody) :
    sumFor coin (Ledger.debit who) (packets c t xs) = funded t coin who xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have h := charge c t a.id coin who a.ctx.actor away a.call
    simp only [sumFor,packets,funded,List.flatMap_cons,List.map_cons,
      List.sum_cons,List.map_append,List.sum_append] at h ih ⊢
    rw [h,ih]

theorem userBalance (c : Config n) (s : State n) (xs : List (Attempt n)) (coin : Asset)
    (who : Fin n) (away : who ≠ c.custody) :
    let result := run c s xs
    let positions := accepted xs result.2
    result.1.ledger.balance coin who + funded result.1 coin who positions =
      s.ledger.balance coin who +
        sumFor coin (Ledger.credit who) (packets c result.1 positions) := by
  have eq := wallet c s xs coin who
  simp only [gross _ _ _ _ _ away] at eq
  exact eq

/-- At any position the bit describes execution against exactly the preceding
state. A rejection contributes no change, even with later attempts. -/
theorem position (c : Config n) (s : State n) (pre : List (Attempt n)) (a : Attempt n)
    (post : List (Attempt n)) :
    let prior := run c s pre
    let result := execute .router c a.ctx prior.1 a.id a.call
    let tail := run c ((result.map Result.state).getD prior.1) post
    run c s (pre ++ a :: post) = (tail.1,prior.2 ++ result.isSome :: tail.2) := by
  rw [cut]
  cases h : execute .router c a.ctx (run c s pre).1 a.id a.call <;> simp [run,h]

theorem omitRejected (c : Config n) (s : State n) (xs : List (Attempt n)) :
    let result := run c s xs
    let kept := accepted xs result.2
    run c s kept = (result.1,List.replicate kept.length true) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    cases h : execute .router c a.ctx s a.id a.call with
    | none => simp only [run,h,accepted]; exact ih s
    | some out =>
      specialize ih out.state
      simp only [run,h,accepted,List.length_cons,List.replicate_succ] at ih ⊢
      rw [ih]

end SoraSwap.CodeIntentHistory
