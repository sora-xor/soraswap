/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeCustody
import SoraSwap.Accounting

/-!
Local bridge settlement over a fixed registry. Each attempt supplies
its own controls, authenticated actor and ledger admission function.
A rejected attempt contributes neither an event nor a state change.

The registry binds a route to an immutable asset key, home domain,
asset and vault. Release authorization assumes a faithful proof
authority and canonical message IDs. This history concerns only the
contract's own maps and payments, excluding native escrow.
-/
namespace SoraSwap.CodeBridgeHistory
open Settlement (Key Route Registry Controls State Call Run settle permitted operation
  record effect localFlow foreignFlow)
open BridgeCustody (Group Protected allocated)
open Ledger (Admit Asset Op Backed)

variable {n : Nat}

structure Attempt (n : Nat) where
  controls : Controls n
  auth : Admit n
  call : Call n

def run (c : Registry n) : State n → List (Attempt n) → State n × List (Call n)
  | s,[] => (s,[])
  | s,a :: xs =>
    match settle c a.controls a.auth s a.call with
    | none => run c s xs
    | some t =>
      let rest := run c t xs
      (rest.1,a.call :: rest.2)

variable {c : Registry n} {s t : State n} {xs : List (Attempt n)}
  {es : List (Call n)} {e f : Call n} {a : Attempt n}
  {p : Controls n} {auth : Admit n}

theorem rejected (fail : settle c a.controls a.auth s a.call = none) :
    run c s (a :: xs) = run c s xs := by
  rw [run,fail]

theorem cut (c : Registry n) (s : State n) (xs ys : List (Attempt n)) :
    let before := run c s xs
    let after := run c before.1 ys
    run c s (xs ++ ys) = (after.1,before.2 ++ after.2) := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons a xs ih =>
    cases h : settle c a.controls a.auth s a.call <;>
      simp [run,h,ih]

theorem accepted (c : Registry n) (s : State n) (xs : List (Attempt n)) :
    Run c s (run c s xs).2 (run c s xs).1 := by
  induction xs generalizing s with
  | nil => exact .nil _
  | cons a xs ih =>
    cases h : settle c a.controls a.auth s a.call with
    | none => rw [rejected h]; exact ih s
    | some t => rw [run,h]; exact .cons h (ih t)

/-- For every occurrence recover the actual attempt, not just some
possible signer, controls and permission for this call. -/
theorem locate {left right : List (Call n)}
    (split : (run c s xs).2 = left ++ e :: right) :
    ∃ pre a post t u, xs = pre ++ a :: post ∧ a.call = e ∧ run c s pre = (t,left) ∧
      settle c a.controls a.auth t e = some u ∧ run c u post = ((run c s xs).1,right) := by
  induction xs generalizing s left with
  | nil => simp [run] at split
  | cons a xs ih =>
    cases h : settle c a.controls a.auth s a.call with
    | none =>
      rw [rejected h] at split ⊢
      obtain ⟨pre,b,post,t,u,eq,call,prev,paid,next⟩ := ih split
      exact ⟨a :: pre,b,post,t,u,by simp [eq],call,by rw [rejected h,prev],paid,next⟩
    | some t =>
      rw [run,h] at split ⊢
      cases left with
      | nil =>
        obtain ⟨rfl,rest⟩ := List.cons.inj split
        exact ⟨[],a,xs,s,t,rfl,rfl,rfl,h,by rw [← rest]⟩
      | cons l tail =>
        obtain ⟨rfl,rest⟩ := List.cons.inj split
        obtain ⟨pre,b,post,v,u,eq,call,prev,paid,next⟩ := ih rest
        exact ⟨a :: pre,b,post,v,u,by simp [eq],call,by simp [run,h,prev],paid,next⟩

/-- Replay only the ledger packets, with admission already checked at
the original step. Retirements to the vault have no packet. -/
def packets (c : Registry n) (es : List (Call n)) := es.filterMap (operation c)

theorem replay (history : Run c s es t) :
    Ledger.run (fun _ _ => true) s.ledger (packets c es) = some t.ledger := by
  induction history with
  | nil => rfl
  | @cons s t u e rest p auth paid _ ih =>
    have moved := Settlement.ledger_effect paid
    cases h : operation c e with
    | none =>
      simp [effect,h] at moved
      simpa [packets,h,moved] using ih
    | some o =>
      simp only [h,effect] at moved
      have grant := (Ledger.exact_step moved).1
      have step : Ledger.step (fun _ _ => true) s.ledger o = some t.ledger := by
        simpa [Ledger.step,grant] using moved
      simpa [packets,h,Ledger.run,step] using ih

theorem summary (c : Registry n) (s : State n) (xs : List (Attempt n))
    (backed : Backed s.ledger) (k : Key) (coin : Asset) (who : Fin n) :
    let t := (run c s xs).1
    let calls := (run c s xs).2
    let ops := packets c calls
    Backed t.ledger ∧
    t.locked k + (calls.map (localFlow c k false)).sum =
      s.locked k + (calls.map (localFlow c k true)).sum ∧
    t.ledger.supply coin + (calls.map (foreignFlow c coin true)).sum =
      s.ledger.supply coin + (calls.map (foreignFlow c coin false)).sum ∧
    t.ledger.balance coin who + Accounting.sumFor coin (Ledger.debit who) ops =
      s.ledger.balance coin who + Accounting.sumFor coin (Ledger.credit who) ops := by
  have history := accepted c s xs
  obtain ⟨last,locked,supply⟩ := Settlement.conservation history backed k coin
  exact ⟨last,locked,supply,(Accounting.exact_batch coin who (replay history)).1⟩

def sequence (r : Route) (es : List (Call n)) :=
  es.countP (fun e => e.outgoing && e.route == r)

/-- Every successful send contributes one to the nonce of exactly
one route. Pauses, failed admissions and incoming calls create no gaps. -/
theorem nonce (history : Run c s es t) (r : Route) :
    t.nextNonce r = s.nextNonce r + sequence r es := by
  induction history with
  | nil => rfl
  | @cons s t u e rest p auth paid _ ih =>
    rw [ih]
    unfold settle at paid
    split at paid
    · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp paid
      cases dir : e.direction <;> by_cases same : e.route = r <;>
        simp [record,dir,sequence,Call.outgoing,same,Ne.symm] <;> omega
    · contradiction

def sent (r : Route) (es : List (Call n)) :=
  es.filterMap fun e => if e.outgoing && e.route == r then some e.id else none

/-- Reading the final outbound map for each route's accepted IDs in
order gives exactly the consecutive nonce interval from the opening
state, even if other routes or rejected attempts intervened. -/
theorem numbered (history : Run c s es t) (r : Route) :
    ((sent r es).map fun i => (t.outbound i).map (·.nonce)) =
      (List.range' (s.nextNonce r) (sequence r es)).map some := by
  induction history with
  | nil => rfl
  | @cons s t u e rest p auth paid later ih =>
    have step := nonce (.cons paid (.nil _)) r
    by_cases send : (e.outgoing && e.route == r) = true
    · obtain ⟨mode,eq⟩ := Bool.and_eq_true_iff.mp send
      have route : e.route = r := eq_of_beq eq
      cases dir : e.direction with
      | receive caller dst => simp [dir,Call.outgoing] at mode
      | send sender dst =>
        have receipt := (Settlement.outgoing_guard paid dir).2.2.1
        have keep := (Settlement.monotone later e.id r).2.1 _ receipt
        simp [sequence,send] at step
        simp only [sent,sequence,List.filterMap_cons,List.countP_cons,send,↓reduceIte,
          List.range'_succ,List.map_cons,keep,Option.map_some]
        rw [route,← step]
        exact congrArg (List.cons _) ih
    · simp [sequence,send] at step
      simp only [sent,sequence,List.filterMap_cons,List.countP_cons,send]
      rw [← step]
      exact ih

/-- At every accepted position the route controls are checked against
the exact intermediate state. The nonce saved in the last state equals
the opening nonce plus the number of preceding sends on that route. -/
theorem saved {left right : List (Call n)}
    (split : (run c s xs).2 = left ++ e :: right) :
    let t := (run c s xs).1
    ∃ a ∈ xs, a.call = e ∧ a.controls.registered e.route ∧ a.controls.enabled e.route ∧
      a.controls.paused (c.asset (c.key e.route)) = false ∧ 0 < e.amount ∧
      match e.direction with
      | .send sender recipient =>
        t.outbound e.id = some ⟨e.route,sender,recipient,e.amount,
          s.nextNonce e.route + sequence e.route left⟩
      | .receive caller _ => caller = a.controls.proofAuthority ∧ t.consumed e.id := by
  obtain ⟨pre,a,post,u,v,list,call,before,paid,after⟩ := locate split
  have head := accepted c s pre
  have tail := accepted c v post
  rw [before] at head
  rw [after] at tail
  obtain ⟨reg,on,clear,positive⟩ := Settlement.route_guard paid
  have keep := Settlement.monotone tail e.id e.route
  refine ⟨a,by rw [list]; simp,call,reg,on,clear,positive,?_⟩
  cases dir : e.direction with
  | send sender recipient =>
    have seq : u.nextNonce e.route = s.nextNonce e.route + sequence e.route left := nonce head e.route
    rw [← seq]
    exact keep.2.1 _ (Settlement.outgoing_guard paid dir).2.2.1
  | receive caller recipient =>
    obtain ⟨who,_,used,_⟩ := Settlement.incoming_guard paid dir
    exact ⟨who,keep.1 used⟩

/-- IDs are unique within each direction across all routes. A change
of proof authority or ledger policy cannot enable a replay. -/
theorem noReplay (mem : e ∈ (run c s xs).2)
    (same : f.id = e.id) (dir : f.outgoing = e.outgoing) (p : Controls n) (auth : Admit n) :
    settle c p auth (run c s xs).1 f = none := by
  obtain ⟨left,right,split⟩ := List.append_of_mem mem
  obtain ⟨_,_,_,_,_,_,_,rest⟩ := saved split
  cases first : e.direction <;> cases second : f.direction <;>
    simp [Call.outgoing,first,second] at dir rest
  · simp [settle,permitted,second,same,rest]
  · simp [settle,permitted,second,same,rest.2]

theorem unique (c : Registry n) (s : State n) (xs : List (Attempt n)) :
    ((run c s xs).2.map fun e => (e.outgoing,e.id)).Nodup := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons a xs ih =>
    cases paid : settle c a.controls a.auth s a.call with
    | none => rw [rejected paid]; exact ih s
    | some t =>
      simp only [run,paid,List.map_cons,List.nodup_cons]
      refine ⟨?_,ih t⟩
      intro mem
      obtain ⟨f,member,eq⟩ := List.mem_map.mp mem
      obtain ⟨left,right,split⟩ := List.append_of_mem member
      obtain ⟨pre,b,_,u,_,_,_,before,again,_⟩ := locate split
      have history := accepted c t pre
      rw [before] at history
      obtain ⟨dir,same⟩ := Prod.mk.inj eq
      cases first : a.call.direction <;> cases second : f.direction <;>
        simp [Call.outgoing,first,second] at dir
      · have deny := (Settlement.outbound_unique paid first history second
          b.controls b.auth).1 same
        rw [deny] at again
        contradiction
      · have deny := Settlement.no_repeat_inbound paid first history second same b.controls b.auth
        rw [deny] at again
        contradiction

variable {coin : Asset} {wallet : Fin n} {keys : List Key}

/-- A release to its own vault retires a liability without moving funds.
A release from another vault, or a foreign mint to this account, credits
funds without creating a liability. All three increase surplus exactly. -/
def extra (c : Registry n) (coin : Asset) (vault : Fin n) (e : Call n) :=
  match e.direction with
  | .send .. => 0
  | .receive _ dst => if c.asset (c.key e.route) = coin ∧ dst = vault then e.amount else 0

private theorem group_delta (ok : settle c p auth s e = some t)
    (group : Group c coin wallet keys) :
    let amount := if c.key e.route ∈ keys then e.amount else 0
    if e.outgoing then allocated keys t = allocated keys s + amount
    else allocated keys t + amount = allocated keys s := by
  induction keys with
  | nil => simp [allocated]
  | cons k keys ih =>
    obtain ⟨unused,unique⟩ := List.nodup_cons.mp group.unique
    have head := Settlement.locked_delta ok k
    have tail := ih ⟨unique,fun j h => group.localKeys j (List.mem_cons_of_mem _ h)⟩
    have home := (group.localKeys k (by simp)).1
    simp only [localFlow,home,true_and] at head
    simp only [allocated,List.map_cons,List.sum_cons,List.mem_cons] at tail ⊢
    by_cases same : c.key e.route = k
    · cases dir : e.outgoing <;> simp [same,unused,dir] at head tail ⊢ <;> omega
    · cases dir : e.outgoing <;> simp [same,Ne.symm same,dir] at head tail ⊢ <;> omega

private theorem surplus_step (ok : settle c p auth s e = some t)
    (group : Group c coin wallet keys) (protect : Protected c coin wallet keys e) :
    allocated keys t + s.ledger.balance coin wallet + extra c coin wallet e =
      allocated keys s + t.ledger.balance coin wallet := by
  have lock := group_delta ok group
  by_cases same : c.asset (c.key e.route) = coin
  · obtain ⟨cover,away⟩ := protect same
    have member : c.key e.route ∈ keys ↔
        c.homeDomain (c.key e.route) = 0 ∧ c.vault (c.key e.route) = wallet :=
      ⟨fun mem =>
        let hit := group.localKeys _ mem
        ⟨hit.1,hit.2.2⟩,fun h => cover h.1 h.2⟩
    have paid := Settlement.ledger_effect ok
    cases dir : e.direction with
    | send sender dst =>
      have separate := Ne.symm (away sender dst dir)
      by_cases home : c.homeDomain (c.key e.route) = 0
      · simp [operation,dir,home,same,effect] at paid
        have delta := ((Ledger.exact_step paid).2.1 wallet).2
        by_cases store : c.vault (c.key e.route) = wallet <;>
          simp [Call.outgoing,dir,member,home,store,Ledger.credit,Ledger.debit,separate,
            Ne.symm,extra] at delta lock ⊢ <;> omega
      · simp [operation,dir,home,same,effect] at paid
        have delta := ((Ledger.exact_step paid).2.1 wallet).2
        simp [Call.outgoing,dir,member,home,Ledger.credit,Ledger.debit,separate,
          extra] at delta lock ⊢
        omega
    | receive caller dst =>
      by_cases home : c.homeDomain (c.key e.route) = 0
      · by_cases self : dst = c.vault (c.key e.route)
        · simp [operation,dir,home,self,effect] at paid
          by_cases store : c.vault (c.key e.route) = wallet <;>
            simp [Call.outgoing,dir,member,home,self,store,extra,same,paid] at lock ⊢ <;> omega
        · simp [operation,dir,home,self,same,effect] at paid
          have delta := ((Ledger.exact_step paid).2.1 wallet).2
          by_cases store : c.vault (c.key e.route) = wallet <;>
            by_cases recv : dst = wallet <;>
            simp [Call.outgoing,dir,member,home,store,recv,Ledger.credit,Ledger.debit,
              Ne.symm,extra,same] at delta lock ⊢ <;> omega
      · simp [operation,dir,home,same,effect] at paid
        have delta := ((Ledger.exact_step paid).2.1 wallet).2
        by_cases recv : dst = wallet <;>
          simp [Call.outgoing,dir,member,home,recv,Ledger.credit,Ledger.debit,
            Ne.symm,extra,same] at delta lock ⊢ <;> omega
  · have absent : c.key e.route ∉ keys := fun mem => same (group.localKeys _ mem).2.1
    have other := (Settlement.other_asset ok (Ne.symm same)).2
    cases dir : e.direction <;>
      simp [Call.outgoing,dir,absent,other,extra,same] at lock ⊢ <;> omega

theorem vault (history : Run c s es t) (group : Group c coin wallet keys)
    (protect : ∀ e ∈ es, Protected c coin wallet keys e) :
    allocated keys t + s.ledger.balance coin wallet + (es.map (extra c coin wallet)).sum =
      allocated keys s + t.ledger.balance coin wallet := by
  induction history with
  | nil => simp
  | cons ok _ ih =>
    have first := surplus_step ok group (protect _ (.head _))
    have rest := ih (fun e mem => protect e (.tail _ mem))
    simp only [List.map_cons,List.sum_cons]
    omega

/-- At any accepted local release the opening liability and previous
locks of this key alone cover every previous release plus this amount.
Self-addressed retirements consume the same liability budget. -/
theorem funded {left right : List (Call n)} {caller dst : Fin n}
    (split : (run c s xs).2 = left ++ e :: right)
    (home : c.homeDomain (c.key e.route) = 0) (dir : e.direction = .receive caller dst)
    (backed : Backed s.ledger) :
    let k := c.key e.route
    (left.map (localFlow c k false)).sum + e.amount ≤
      s.locked k + (left.map (localFlow c k true)).sum := by
  obtain ⟨pre,_,_,_,_,_,_,before,paid,_⟩ := locate split
  have prior := accepted c s pre
  rw [before] at prior
  have locks := (Settlement.conservation prior backed (c.key e.route) 0).2.1
  have enough := (Settlement.incoming_guard paid dir).2.2.2 home
  dsimp only at locks ⊢
  omega

end SoraSwap.CodeBridgeHistory
