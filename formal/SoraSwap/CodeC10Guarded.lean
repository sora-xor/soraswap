/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10GuardedExecution
import SoraSwap.CodeMoveLedger

/-!
From captured arguments to committed transfers. A returned unit and an
empty payment log mean skip. A single well-formed payment still needs
ledger authorization, an existing asset and sufficient funds. An abort
or refusal cancels the entire batch. The caller supplies the four actual
arguments and truthful replies for the comparisons that occur.
-/
namespace SoraSwap.CodeC10Guarded
open CodeC10Policy (Loaded)
open CodeEpochMachine (Event Cell Result Host)
open Ledger (Op Asset State Admit)
open CodeMoveLedger (Agree)

structure Call (n : Nat) where
  kind : Kind
  source : Fin n
  destination : Fin n
  asset : Asset
  quantity : Nat

variable {n : Nat} {files : List Loaded} {c : Call n} {host other : Host}

def Call.request (c : Call n) : CodeMoveSpec.Call n :=
  ⟨c.kind.source,c.source,c.destination,c.asset,c.quantity,"",0⟩

def Call.payment (c : Call n) : Op n := ⟨c.asset,.transfer c.source c.destination c.quantity⟩

def Call.result (c : Call n) :=
  expected c.kind (decide (0 < c.quantity)) (decide (c.source = c.destination))

def Answers (c : Call n) (h : Host) :=
  h (positive c.kind) = some (decide (0 < c.quantity)) ∧
  (0 < c.quantity → h (equal c.kind) = some (decide (c.source = c.destination)))

def select (files : List Loaded) (k : Kind) :=
  files.find? fun x => x.file.owner == (site k).owner

def observe (files : List Loaded) (c : Call n) (h : Host) : Option Result := do
  let x ← select files c.kind
  interpret x.file c.kind h

theorem chosen (ok : Bundle files) (k : Kind) :
    ∃ x ∈ files, select files k = some x ∧ Verified x.file k := by
  obtain ⟨y,mem,image⟩ := ok.present k
  cases e : select files k with
  | none => exact False.elim (List.find?_eq_none.mp e y mem (beq_iff_eq.mpr image.owner))
  | some x =>
    have hit := List.mem_of_find?_eq_some e
    have name := List.find?_some e
    exact ⟨x,hit,rfl,ok.all k x hit (beq_iff_eq.mp name)⟩

theorem observed (ok : Bundle files) (a : Answers c host) :
    observe files c host = some c.result := by
  obtain ⟨x,_,found,image⟩ := chosen ok c.kind
  rw [observe,found]
  exact executed image a.1 (fun yes => a.2 (of_decide_eq_true yes))

/-- All host answers outside the observed comparisons may vary. In
    particular, a zero quantity requires no account comparison. -/
theorem independent (ok : Bundle files) (a : Answers c host) (b : Answers c other) :
    observe files c host = observe files c other := by
  rw [observed ok a,observed ok b]

def payments (r : Result) := r.log.filter fun e => match e with
  | .payment .. => true
  | _ => false

def exposed (r : Result) := r.log.filterMap fun e => match e with
  | .publish v => some v
  | _ => none

/-- Abort discloses both accounts to the host and the error literal.
    A successful positive payment additionally publishes all five fields.
    The comparison itself observes the quantity even on a skipped call. -/
theorem publication (ok : Bundle files) (a : Answers c host) {r : Result}
    (ran : observe files c host = some r) :
    (exposed r = if 0 < c.quantity then
      if c.source = c.destination then [.src,.dst,.lit (site c.kind).table]
      else [.src,.dst,.src,.dst,.asset,.qty,.raw 0]
    else []) ∧
    (payments r = if 0 < c.quantity ∧ c.source ≠ c.destination then [packet c.kind] else []) ∧
    (r.final = if 0 < c.quantity ∧ c.source = c.destination then
      .aborted (site c.kind).table c.kind.source.error else .returned [.raw 0]) := by
  rw [observed ok a] at ran
  cases Option.some.inj ran
  by_cases pos : 0 < c.quantity <;> by_cases same : c.source = c.destination <;>
    simp [Call.result,expected,exposed,payments,positive,equal,packet,pos,same]

/-- Decode the actual symbolic argument vector at this helper's sole
    transfer site. A different scope, order or extra payment fails. -/
def effects (c : Call n) (r : Result) : Option (List (Op n)) := do
  guard (r.final = .returned [.raw 0])
  match payments r with
  | [] => return []
  | [.payment pc 0x2c [.src,.dst,.asset,.qty,.raw 0]] =>
    guard (pc = (card c.kind).pc)
    return [c.payment]
  | _ => none

def dispatch (files : List Loaded) (c : Call n) (host : Host) :=
  (observe files c host).bind (effects c)

theorem dispatched (ok : Bundle files) (a : Answers c host) :
    dispatch files c host =
      if 0 < c.quantity then
        if c.source = c.destination then none else some [c.payment]
      else some [] := by
  have view := publication ok a (observed ok a)
  rw [dispatch,observed ok a,Option.bind_some]
  by_cases pos : 0 < c.quantity <;> by_cases same : c.source = c.destination <;>
    simp [effects,view.2.1,view.2.2,packet,pos,same,guard]

/-- The source projection is independent of all storage and conversion
    responses for these nine helpers. -/
theorem source (c : Call n) (h : CodeMoveSpec.Host) :
    CodeMoveSpec.outcome h c.request =
      (if 0 < c.quantity then
        if c.source = c.destination then .reject c.kind.source.error else .send
      else .skip) ∧
    CodeMoveSpec.op h c.request = c.payment := by
  cases e : c.kind <;>
    simp [Call.request,Call.payment,CodeMoveSpec.outcome,CodeMoveSpec.flags,CodeMoveSpec.expected,
      CodeMoveSpec.op,CodeMoveSpec.selected,CodeMoveSpec.amount,e,Kind.source]

/-- Each occurrence can receive a different set of unobserved answers. -/
structure Invocation (n : Nat) where
  call : Call n
  host : Host

def Ready (xs : List (Invocation n)) := ∀ x ∈ xs, Answers x.call x.host
def requests (xs : List (Invocation n)) := xs.map fun x => x.call.request

def applyCall (files : List Loaded) (auth : Admit n) (s : State n) (x : Invocation n) :=
  (dispatch files x.call x.host).bind (Ledger.run auth s)

def settle (files : List Loaded) (auth : Admit n) (s : State n) :
    List (Invocation n) → Option (State n)
  | [] => some s
  | x :: xs => (applyCall files auth s x).bind fun t => settle files auth t xs

def commit (files : List Loaded) (auth : Admit n) (s : State n) (xs : List (Invocation n)) :=
  (settle files auth s xs).getD s

variable {x : Invocation n} {xs first last : List (Invocation n)} {auth otherAuth : Admit n}
  {s t u : State n}

theorem admission (ok : Bundle files) (a : Answers x.call x.host) :
    applyCall files auth s x =
      if 0 < x.call.quantity then
        if x.call.source = x.call.destination then none else Ledger.step auth s x.call.payment
      else some s := by
  rw [applyCall,dispatched ok a]
  by_cases pos : 0 < x.call.quantity <;> by_cases same : x.call.source = x.call.destination <;>
    simp [pos,same,Ledger.run]

theorem matched (ok : Bundle files) (a : Answers x.call x.host) (h : CodeMoveSpec.Host) :
    applyCall files auth s x = CodeMoveLedger.step auth h s x.call.request := by
  rw [admission ok a,CodeMoveLedger.step,(source x.call h).1,(source x.call h).2]
  split
  · split <;> rfl
  · rfl

theorem realized (ok : Bundle files) (ready : Ready xs) (h : CodeMoveSpec.Host) :
    settle files auth s xs = CodeMoveLedger.run auth h s (requests xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [settle,matched ok (ready x (.head _)) h]
    simp only [requests,List.map_cons,CodeMoveLedger.run]
    exact congrArg (Option.bind _) (funext fun t => ih (s := t) (fun y m => ready y (.tail _ m)))

theorem exact_commit (ok : Bundle files) (ready : Ready xs) (h : CodeMoveSpec.Host) :
    commit files auth s xs = CodeMoveLedger.commit auth h s (requests xs) := by
  rw [commit,realized ok ready h,CodeMoveLedger.commit]

/-- Rollback applies at every position, even with a later missing image
    or unavailable comparison. No condition is needed on the suffix. -/
theorem rollback (pre : settle files auth s first = some u)
    (bad : applyCall files auth u x = none) :
    settle files auth s (first ++ x :: last) = none ∧
      commit files auth s (first ++ x :: last) = s := by
  suffices failed : settle files auth s (first ++ x :: last) = none by
    exact ⟨failed,by rw [commit,failed]; rfl⟩
  induction first generalizing s with
  | nil => simp [settle] at pre; subst u; simp [settle,bad]
  | cons y ys ih =>
    rw [settle,Option.bind_eq_some_iff] at pre
    obtain ⟨v,accepted,tail⟩ := pre
    simp [settle,accepted,ih tail]

theorem conserved (ok : Bundle files) (ready : Ready xs) (auth : Admit n) (s : State n) :
    (commit files auth s xs).policy = s.policy ∧ (commit files auth s xs).supply = s.supply ∧
    (Ledger.Backed s → Ledger.Backed (commit files auth s xs)) := by
  let h : CodeMoveSpec.Host := ⟨0,0,fun _ => false,fun _ => false,fun _ => none,fun _ => none⟩
  rw [exact_commit ok ready h]
  exact CodeMoveLedger.conserved auth h s (requests xs)

theorem accounting (ok : Bundle files) (ready : Ready xs) (paid : settle files auth s xs = some t)
    (h : CodeMoveSpec.Host) (a : Asset) (i : Fin n) :
    t.balance a i + CodeMoveLedger.volume CodeMoveSpec.Call.source h (requests xs) a i =
    s.balance a i + CodeMoveLedger.volume CodeMoveSpec.Call.destination h (requests xs) a i := by
  rw [realized ok ready h] at paid
  exact CodeMoveLedger.wallets paid a i

theorem send_iff (c : Call n) (h : CodeMoveSpec.Host) :
    CodeMoveSpec.outcome h c.request = .send ↔
      0 < c.quantity ∧ c.source ≠ c.destination := by
  rw [(source c h).1]
  by_cases pos : 0 < c.quantity <;> by_cases same : c.source = c.destination <;>
    simp [pos,same]

/-- The full input sequence is fixed. Unobserved balances, supplies and
    unqueried host replies may differ. Equal visible state must induce
    the same grant for each proposed transfer. Every debited account
    belongs to the view, so funding checks agree at each position. -/
theorem private_wallets {ys : List (Invocation n)} {view : Asset → Fin n → Prop}
    (ok : Bundle files) (left : Ready xs) (right : Ready ys)
    (calls : xs.map Invocation.call = ys.map Invocation.call)
    (initial : Agree view s t)
    (sources : ∀ x ∈ xs, 0 < x.call.quantity → x.call.source ≠ x.call.destination →
      view x.call.asset x.call.source)
    (grants : ∀ x ∈ xs, 0 < x.call.quantity → x.call.source ≠ x.call.destination →
      ∀ u v, Agree view u v → auth u x.call.payment = otherAuth v x.call.payment) :
    (settle files auth s xs).isSome = (settle files otherAuth t ys).isSome ∧
    Agree view (commit files auth s xs) (commit files otherAuth t ys) := by
  let h : CodeMoveSpec.Host := ⟨0,0,fun _ => false,fun _ => false,fun _ => none,fun _ => none⟩
  have same : requests xs = requests ys := by
    simpa only [requests,List.map_map,Function.comp_def] using congrArg (List.map Call.request) calls
  rw [realized ok left h,realized ok right h,exact_commit ok left h,exact_commit ok right h,← same]
  apply CodeMoveLedger.private_wallets initial
  · intro c _
    cases e : c.kind <;> simp [CodeMoveLedger.Reads,e]
  · intro c mem send
    obtain ⟨y,hit,rfl⟩ := List.mem_map.mp mem
    obtain ⟨pos,diff⟩ := (send_iff y.call h).mp send
    have coin := congrArg Op.asset (source y.call h).2
    change CodeMoveSpec.selected h y.call.request = y.call.asset at coin
    rw [coin]
    exact sources y hit pos diff
  · intro c mem send
    obtain ⟨y,hit,rfl⟩ := List.mem_map.mp mem
    obtain ⟨pos,diff⟩ := (send_iff y.call h).mp send
    rw [(source y.call h).2]
    exact grants y hit pos diff

end SoraSwap.CodeC10Guarded
