/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Escrow

/-!
Executable guards for ConditionalEscrow and IntentSettlementRouter, using
separate books and custody allocations. Assume complete and faithful
registration records, an injective name encoding, authenticated AssetOps
admission and trigger-event decoding, stable positive scales, representable
arithmetic and atomic ledger execution. Receipt slots and callers include
observations of the call, even for fields absent from storage. Fees and
quantities are integer counts of units of 10⁻²⁸.
-/
namespace SoraSwap.EscrowExecution
open Escrow
variable {n : Nat}

inductive Venue
  | escrow | router
  deriving DecidableEq

structure Context (n : Nat) where
  actor : Fin n
  slot : Nat
  assetOps : Bool
  eventId : Option Nat
  eventCode : Option Int
  auth : Ledger.Admit n

inductive Call (n : Nat)
  | openEscrow (taker : Fin n) (asset : Ledger.Asset) (amount : Nat) (expiry code : Int)
  | openIntent (input output : Ledger.Asset) (amount minimum : Nat) (bps deadline nonce : Int)
  | accept (code : Int)
  | trigger
  | refund
  | cancel
  | fill (amount : Nat)

structure Result (n : Nat) where
  state : State n
  receipt : Option (Receipt n)

namespace Projection

def initial (l : L n) : State n := ⟨l, fun _ => none⟩

def status (r : Option (Receipt n)) :=
  match r with
  | none => 1
  | some ⟨_, _, .accepted ..⟩ | some ⟨_, _, .filled ..⟩ => 2
  | some ⟨_, _, .cancelled⟩ => 3
  | some ⟨_, _, .refunded⟩ => 4

def venue (k : Kind n) : Venue :=
  match k with
  | .escrow .. => .escrow
  | .intent .. => .router

def move (auth : Ledger.Admit n) (l : L n) (asset : Ledger.Asset) (src dst : Fin n) (q : Nat) :=
  if q > 0 then
    if src ≠ dst then Ledger.step auth l ⟨asset, .transfer src dst q⟩ else none
  else some l

abbrev precise (c : Config n) (asset : Ledger.Asset) (q : Nat) :=
  q / c.tick asset * c.tick asset = q

def fund (c : Config n) (ctx : Context n) (s : State n) (id : Nat) (o : Offer n) :=
  if (s.book id).isNone then
    (move ctx.auth s.ledger o.asset ctx.actor c.custody o.amount).map fun l =>
      Result.mk (write s id ⟨o, ctx.slot, none⟩ l) none
  else none

def finish (ctx : Context n) (s : State n) (id : Nat) (r : Row n) (outcome : Outcome) (l : L n) :=
  let receipt := some (Receipt.mk ctx.actor ctx.slot outcome)
  Result.mk (write s id { r with result := receipt } l) receipt

def accept (c : Config n) (ctx : Context n) (s : State n) (id : Nat) (r : Row n)
    (code : Int) (triggered : Bool) :=
  match r.terms.kind with
  | .escrow taker stored =>
    if (stored : Int) = code ∧ (r.terms.expiry = 0 ∨ ctx.slot ≤ r.terms.expiry) ∧
        (triggered ∨ taker = ctx.actor) then
      (move ctx.auth s.ledger r.terms.asset c.custody taker r.terms.amount).map
        (finish ctx s id r (.accepted stored triggered))
    else none
  | _ => none

def resolve (c : Config n) (ctx : Context n) (s : State n) (id : Nat) (r : Row n) :
    Call n → Option (Result n)
  | .accept code => accept c ctx s id r code false
  | .trigger => ctx.eventCode.bind fun code =>
    if ctx.eventId = some id then accept c ctx s id r code true else none
  | .cancel =>
    if r.terms.owner = ctx.actor then
      (move ctx.auth s.ledger r.terms.asset c.custody ctx.actor r.terms.amount).map
        (finish ctx s id r .cancelled)
    else none
  | .refund =>
    match r.terms.kind with
    | .escrow .. =>
      if r.terms.expiry > 0 ∧ ctx.slot > r.terms.expiry then
        (move ctx.auth s.ledger r.terms.asset c.custody r.terms.owner r.terms.amount).map
          (finish ctx s id r .refunded)
      else none
    | _ => none
  | .fill q =>
    let o := r.terms
    match o.kind with
    | .intent output minimum bps _ =>
      if q ≥ minimum ∧ ctx.slot ≤ o.expiry ∧ ctx.actor ≠ c.custody ∧
          precise c o.asset o.amount ∧ precise c output q then
        let cost := o.amount * bps / (c.tick o.asset * 10000) * c.tick o.asset
        let delivery := if ctx.actor ≠ o.owner then q else 0
        (move ctx.auth s.ledger output ctx.actor o.owner delivery).bind fun a =>
          (move ctx.auth a o.asset c.custody ctx.actor (o.amount - cost)).bind fun b =>
            (move ctx.auth b o.asset c.custody c.fees cost).map
              (finish ctx s id r (.filled q cost))
      else none
    | _ => none
  | _ => none

def perform (v : Venue) (c : Config n) (ctx : Context n) (s : State n) (id : Nat) :
    Call n → Option (Result n)
  | .openEscrow taker asset amount expiry code =>
    if v = .escrow ∧ amount > 0 ∧ (expiry = 0 ∨ expiry ≥ ctx.slot) ∧ code > 0 then
      fund c ctx s id ⟨ctx.actor, asset, amount, expiry.toNat, .escrow taker code.toNat⟩
    else none
  | .openIntent input output amount minimum bps deadline nonce =>
    if v = .router ∧ input ≠ output ∧ amount > 0 ∧ minimum > 0 ∧ bps ≥ 0 ∧ bps ≤ 10000 ∧
        deadline ≥ ctx.slot ∧ nonce ≥ 0 ∧ precise c input amount then
      fund c ctx s id ⟨ctx.actor, input, amount, deadline.toNat, .intent output minimum bps.toNat nonce.toNat⟩
    else none
  | call => (s.book id).bind fun r =>
    if venue r.terms.kind = v ∧ status r.result = 1 then resolve c ctx s id r call else none

def execute (v : Venue) (c : Config n) (ctx : Context n) (s : State n) (id : Nat) (call : Call n) :=
  if ctx.assetOps ∧ (v = .escrow ∨ c.custody ≠ c.fees) then perform v c ctx s id call else none

def applyCall (v : Venue) (c : Config n) (ctx : Context n) (s : State n) (id : Nat) (call : Call n) :=
  ((execute v c ctx s id call).map Result.state).getD s

end Projection

open Projection
variable {v : Venue} {c : Config n} {ctx : Context n} {s t u : State n} {id : Nat}
  {call : Call n} {out : Result n} {r : Row n} {o : Offer n} {l l' : L n} {a : Ledger.Asset}
  {auth : Ledger.Admit n} {src dst : Fin n} {q : Nat} {receipt : Receipt n}

theorem move_iff : move auth l a src dst q = some l' ↔ Move auth l a src dst q l' := by
  by_cases zero : q = 0
  · simp [move, Move, zero, eq_comm]
  · simp only [move, Move, Nat.pos_of_ne_zero zero, ite_true, ite_eq_right zero]
    split <;> simp_all

theorem precision (h : precise c a q) : c.tick a ∣ q :=
  ⟨q / c.tick a, h.symm.trans (Nat.mul_comm _ _)⟩

theorem admitted (ok : execute v c ctx s id call = some out) :
    ctx.assetOps ∧ (v = .escrow ∨ c.custody ≠ c.fees) ∧ perform v c ctx s id call = some out := by
  unfold execute at ok
  split at ok
  · rename_i guard
    exact ⟨guard.1, guard.2, ok⟩
  · contradiction

theorem rollback (failed : execute v c ctx s id call = none) : applyCall v c ctx s id call = s := by
  simp [applyCall, failed]

theorem funded (owner : o.owner = ctx.actor) (valid : Valid c o ctx.slot)
    (ok : fund c ctx s id o = some out) :
    out.receipt = none ∧ Step c ctx.auth s id out.receipt out.state := by
  unfold fund at ok
  split at ok
  · rename_i fresh
    obtain ⟨l, paid, rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [← owner] at paid
    exact ⟨rfl, .fund o ctx.slot l (Option.isNone_iff_eq_none.mp fresh) valid (move_iff.mp paid)⟩
  · contradiction

/-- Direct and native acceptance both check the stored code. Only the
    native route uses a decoded ID and code in place of taker authority. -/
theorem accepted {code : Int} {triggered : Bool} (ok : accept c ctx s id r code triggered = some out) :
    ∃ (stored : Nat) (l : L n), (stored : Int) = code ∧
      Resolve c ctx.auth r.terms s.ledger ⟨ctx.actor, ctx.slot, .accepted stored triggered⟩ l ∧
      out = finish ctx s id r (.accepted stored triggered) l := by
  unfold accept at ok
  split at ok
  · rename_i taker stored terms
    split at ok
    · rename_i guard
      obtain ⟨l, paid, rfl⟩ := Option.map_eq_some_iff.mp ok
      exact ⟨stored, l, guard.1, .accept _ taker _ _ _ _ terms
        (guard.2.2.imp_right Eq.symm) guard.2.1 (move_iff.mp paid), rfl⟩
    · contradiction
  · contradiction

def Binding (ctx : Context n) (id : Nat) : Call n → Outcome → Prop
  | .accept supplied, .accepted code false => (code : Int) = supplied
  | .trigger, .accepted code true => ctx.eventId = some id ∧ ctx.eventCode = some (code : Int)
  | .cancel, .cancelled | .refund, .refunded => True
  | .fill q, .filled amount _ => q = amount
  | _, _ => False

theorem completion (ok : resolve c ctx s id r call = some out) :
    ∃ outcome l, Binding ctx id call outcome ∧
      Resolve c ctx.auth r.terms s.ledger ⟨ctx.actor, ctx.slot, outcome⟩ l ∧
      out = finish ctx s id r outcome l := by
  cases call with
  | openEscrow | openIntent => contradiction
  | accept code =>
    obtain ⟨stored, l, same, done, result⟩ := accepted ok
    exact ⟨.accepted stored false, l, same, done, result⟩
  | trigger =>
    obtain ⟨code, input, h⟩ := Option.bind_eq_some_iff.mp ok
    split at h
    · rename_i key
      obtain ⟨stored, l, same, done, result⟩ := accepted h
      exact ⟨.accepted stored true, l, ⟨key, same.symm ▸ input⟩, done, result⟩
    · contradiction
  | cancel =>
    rw [resolve] at ok
    split at ok
    · rename_i owner
      obtain ⟨l, paid, rfl⟩ := Option.map_eq_some_iff.mp ok
      refine ⟨.cancelled, l, trivial, ?_, rfl⟩
      rw [← owner] at paid ⊢
      exact .cancel ctx.slot l (move_iff.mp paid)
    · contradiction
  | refund =>
    rw [resolve] at ok
    split at ok
    · rename_i taker code terms
      split at ok
      · rename_i timing
        obtain ⟨l, paid, rfl⟩ := Option.map_eq_some_iff.mp ok
        exact ⟨.refunded, l, trivial, .refund _ taker _ code _ terms timing (move_iff.mp paid), rfl⟩
      · contradiction
    · contradiction
  | fill q =>
    simp only [resolve] at ok
    split at ok
    · rename_i output minimum bps nonce terms
      split at ok
      · rename_i guard
        obtain ⟨a, delivery, rest⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨b, net, rest⟩ := Option.bind_eq_some_iff.mp rest
        obtain ⟨l, charge, rfl⟩ := Option.map_eq_some_iff.mp rest
        refine ⟨.filled q (fee c r.terms bps), l, rfl,
          .fill _ _ _ _ _ nonce _ a b _ terms guard.1 guard.2.1 guard.2.2.1
            (precision guard.2.2.2.2) ?_ (move_iff.mp net) (move_iff.mp charge), rfl⟩
        apply move_iff.mp
        simpa only [ne_eq, ite_not] using delivery
      · contradiction
    · contradiction

def closing : Call n → Prop
  | .openEscrow .. | .openIntent .. => False
  | _ => True

theorem selected (close : closing call) (ok : execute v c ctx s id call = some out) :
    ∃ r, s.book id = some r ∧ venue r.terms.kind = v ∧ r.result = none ∧
      resolve c ctx s id r call = some out := by
  have h := (admitted ok).2.2
  have finish : ((s.book id).bind fun r =>
      if venue r.terms.kind = v ∧ status r.result = 1 then resolve c ctx s id r call else none) = some out := by
    cases call <;> first | contradiction | exact h
  obtain ⟨r, found, result⟩ := Option.bind_eq_some_iff.mp finish
  split at result
  · rename_i guard
    refine ⟨r, found, guard.1, ?_, result⟩
    have openStatus := guard.2
    cases e : r.result with
    | none => rfl
    | some receipt =>
      obtain ⟨_, _, outcome⟩ := receipt
      cases outcome <;> simp [status, e] at openStatus
  · contradiction

theorem resolved (close : closing call) (ok : execute v c ctx s id call = some out) :
    Step c ctx.auth s id out.receipt out.state ∧
      ∃ outcome, Binding ctx id call outcome ∧ out.receipt = some ⟨ctx.actor, ctx.slot, outcome⟩ := by
  obtain ⟨⟨terms, opened, previous⟩, found, _, empty, done⟩ := selected close ok
  obtain ⟨outcome, l, binding, paid, rfl⟩ := completion done
  cases empty
  exact ⟨.finish terms opened _ _ found paid, outcome, binding, rfl⟩

theorem refinement (ok : execute v c ctx s id call = some out) :
    Step c ctx.auth s id out.receipt out.state := by
  have h := (admitted ok).2.2
  cases call with
  | openEscrow taker asset amount expiry code =>
    rw [perform] at h
    split at h
    · rename_i guard
      apply (funded rfl _ h).2
      simp only [Valid]
      exact ⟨guard.2.1, by omega, by omega⟩
    · contradiction
  | openIntent input output amount minimum bps deadline nonce =>
    rw [perform] at h
    split at h
    · rename_i guard
      obtain ⟨_, distinct, pos, enough, _, rate, timing, _, aligned⟩ := guard
      apply (funded rfl _ h).2
      simp only [Valid]
      exact ⟨pos, distinct, enough, by omega, by omega, precision aligned⟩
    · contradiction
  | _ => exact (resolved (by trivial) ok).1

theorem trigger_payment (ok : execute v c ctx s id .trigger = some out) :
    ∃ o opened taker code,
      s.book id = some ⟨o, opened, none⟩ ∧ o.kind = .escrow taker code ∧
      ctx.eventId = some id ∧ ctx.eventCode = some (code : Int) ∧
      (o.expiry = 0 ∨ ctx.slot ≤ o.expiry) ∧
      out.state.book id = some ⟨o, opened, some ⟨ctx.actor, ctx.slot, .accepted code true⟩⟩ ∧
      Move ctx.auth s.ledger o.asset c.custody taker o.amount out.state.ledger := by
  obtain ⟨step, outcome, binding, saved⟩ := resolved (by trivial) ok
  rw [saved] at step
  obtain ⟨o, opened, seen, stored, paid⟩ := receipt_binding step
  cases outcome with
  | accepted code triggered =>
    cases triggered
    · contradiction
    · have terms : ∃ taker, o.kind = .escrow taker code := by
        generalize ctx.actor = caller at paid
        cases paid with
        | accept _ taker _ _ _ _ terms _ _ _ => exact ⟨taker, terms⟩
      obtain ⟨taker, terms⟩ := terms
      have exactRoute := escrow_exact terms paid
      exact ⟨o, opened, taker, code, seen, terms, binding.1, binding.2,
        exactRoute.2.2.2, stored, exactRoute.1⟩
  | _ => contradiction

theorem fill (safe : Sound c s) (ok : execute v c ctx s id (.fill q) = some out) :
    ∃ o opened output minimum bps nonce cost,
      s.book id = some ⟨o, opened, none⟩ ∧ o.kind = .intent output minimum bps nonce ∧
      out.state.book id = some ⟨o, opened, some ⟨ctx.actor, ctx.slot, .filled q cost⟩⟩ ∧
      ctx.actor ≠ c.custody ∧ minimum ≤ q ∧ ctx.slot ≤ o.expiry ∧ c.tick output ∣ q ∧
      cost = fee c o bps ∧ cost ≤ o.amount ∧ o.amount - cost + cost = o.amount ∧
      c.tick o.asset ∣ cost ∧ c.tick o.asset ∣ (o.amount - cost) ∧
      (∀ i, out.state.ledger.balance o.asset i + (if i = c.custody then o.amount else 0) =
        s.ledger.balance o.asset i + (if i = ctx.actor then o.amount - cost else 0) +
          (if i = c.fees then cost else 0)) ∧
      (∀ i, out.state.ledger.balance output i + (if i = ctx.actor then q else 0) =
        s.ledger.balance output i + (if i = o.owner then q else 0)) := by
  obtain ⟨step, outcome, binding, saved⟩ := resolved (by trivial) ok
  rw [saved] at step
  obtain ⟨o, opened, seen, stored, paid⟩ := receipt_binding step
  have valid : Valid c o opened := safe.2 _ _ seen
  cases outcome with
  | filled amount cost =>
    change q = amount at binding
    subst amount
    have terms : ∃ output minimum bps nonce, o.kind = .intent output minimum bps nonce := by
      generalize ctx.actor = caller at paid
      cases paid with
      | fill _ _ _ _ _ _ _ _ _ _ terms _ _ _ _ _ _ _ => exact ⟨_, _, _, _, terms⟩
    obtain ⟨output, minimum, bps, nonce, terms⟩ := terms
    exact ⟨o, opened, output, minimum, bps, nonce, cost, seen, terms, stored,
      fill_exact valid terms paid⟩
  | _ => contradiction

/-- A failed fee leg cannot preserve a successful output and net payment.
    When the solver owns the intent the output leg deliberately pays zero. -/
theorem failed_fee {output minimum bps nonce opened : Nat} {first second : L n}
    (seen : s.book id = some ⟨o, opened, none⟩) (terms : o.kind = .intent output minimum bps nonce)
    (delivery : move ctx.auth s.ledger output ctx.actor o.owner
      (if ctx.actor = o.owner then 0 else q) = some first)
    (net : move ctx.auth first o.asset c.custody ctx.actor (o.amount - fee c o bps) = some second)
    (denied : move ctx.auth second o.asset c.custody c.fees (fee c o bps) = none) :
    applyCall v c ctx s id (.fill q) = s := by
  apply rollback
  simp only [execute, perform, seen, Option.bind_some, resolve, terms, ne_eq, ite_not,
    delivery, fee, Pricing.down] at *
  split <;> simp [net, denied]

inductive History (v : Venue) (c : Config n) (s : State n) : State n → Prop where
  | start : History v c s s
  | next {t : State n} (prior : History v c s t) (ctx : Context n) (id : Nat) (call : Call n) :
      History v c s (applyCall v c ctx t id call)

theorem run (calls : History v c s t) : Run c s t := by
  induction calls with
  | start => exact .refl _
  | @next t _ context i action ih =>
    unfold applyCall
    cases h : execute v c context t i action with
    | none => exact ih
    | some result => exact .next ih (refinement h)

theorem no_replay (close : closing call) (ok : execute v c ctx s id call = some out)
    (later : History v c out.state t) (other : Context n) (action : Call n) :
    execute v c other t id action = none := by
  obtain ⟨step, _, _, receipt⟩ := resolved close ok
  rw [receipt] at step
  cases h : execute v c other t id action with
  | none => rfl
  | some next => exact False.elim (single_completion step (run later) other.auth (refinement h))

def units (a coin : Ledger.Asset) (q : Nat) := if a = coin then q else 0

def due (a : Ledger.Asset) : Option (Row n) → Nat
  | some ⟨o, _, none⟩ => units a o.asset o.amount
  | _ => 0

def reserved (s : State n) (a : Ledger.Asset) (keys : List Nat) :=
  (keys.map (fun i => due a (s.book i))).sum

/-- All finite sets of distinct open obligations are covered simultaneously,
    without needing a fixed upper bound on the number of names. -/
def Covered (c : Config n) (s : State n) :=
  ∀ a keys, keys.Nodup → reserved s a keys ≤ s.ledger.balance a c.custody

def Separate (c : Config n) (s : State n) :=
  ∀ i r, s.book i = some r → r.terms.owner ≠ c.custody

private theorem sum_update (s : State n) (id : Nat) (r : Row n) (l : L n) (a : Ledger.Asset)
    (keys : List Nat) (unique : keys.Nodup) :
    reserved (write s id r l) a keys + (if id ∈ keys then due a (s.book id) else 0) =
      reserved s a keys + (if id ∈ keys then due a (some r) else 0) := by
  unfold reserved
  induction keys with
  | nil => simp
  | cons j js ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    specialize ih tail
    by_cases same : j = id
    · subst j
      simp only [fresh, ite_false, Nat.add_zero] at ih
      rw [List.map_cons, List.sum_cons, ih]
      simp [write, Nat.add_comm, Nat.add_left_comm]
    · simp only [List.map_cons, List.sum_cons, List.mem_cons, Ne.symm same, false_or]
      have old : (write s id r l).book j = s.book j := by simp [write, same]
      rw [old, Nat.add_assoc, ih, Nat.add_assoc]

private theorem incoming (moved : Move auth l a src dst q l') (coin : Ledger.Asset) :
    l'.balance coin dst = l.balance coin dst + units coin a q := by
  by_cases same : coin = a
  · subst coin
    have pay := (transfer_exact moved).1 dst
    by_cases zero : q = 0
    · simp [zero, units] at pay ⊢
      exact pay
    · unfold Move at moved
      rw [ite_eq_right zero] at moved
      have distinct := moved.1
      simpa [units, Ne.symm distinct] using pay
  · simp [units, same, (transfer_exact moved).2.1 coin same]

private theorem outgoing (moved : Move auth l a src dst q l') (coin : Ledger.Asset) :
    l'.balance coin src + units coin a q = l.balance coin src := by
  by_cases same : coin = a
  · subst coin
    have pay := (transfer_exact moved).1 src
    by_cases zero : q = 0
    · simpa [zero, units] using pay
    · unfold Move at moved
      rw [ite_eq_right zero] at moved
      simpa [units, moved.1] using pay
  · simp [units, same, (transfer_exact moved).2.1 coin same]

theorem release_exact {opened : Nat} (valid : Valid c o opened) (separate : o.owner ≠ c.custody)
    (settled : Resolve c auth o l receipt l') (coin : Ledger.Asset) :
    l'.balance coin c.custody + units coin o.asset o.amount = l.balance coin c.custody := by
  cases settled with
  | fill solver slot output minimum bps nonce amount a b result terms price live other aligned delivery net charge =>
    have unchanged : a.balance coin c.custody = l.balance coin c.custody := by
      by_cases same : coin = output
      · subst coin
        simpa [Ne.symm separate, Ne.symm other] using (transfer_exact delivery).1 c.custody
      · exact congrFun ((transfer_exact delivery).2.1 _ same) _
    simp [Valid, terms] at valid
    have cap : fee c o bps ≤ o.amount :=
      (Pricing.split_bps o.amount bps _ valid.2.2.2.1 (c.positive _) valid.2.2.2.2.2).1
    have first := outgoing net coin
    have second := outgoing charge coin
    by_cases same : coin = o.asset <;> simp [units, same] at first second unchanged ⊢ <;> omega
  | _ => rename_i payment; exact outgoing payment coin

private theorem preserve_funds (valid : Sound c s) (held : Covered c s) (distinct : Separate c s)
    {result : Option (Receipt n)} (step : Step c auth s id result t) :
    Covered c t ∧ Separate c t := by
  cases step with
  | fund o slot out fresh terms moved =>
    constructor
    · intro a keys unique
      have before := held a keys unique
      have sum := sum_update s id ⟨o, slot, none⟩ out a keys unique
      rw [fresh] at sum
      have received := incoming moved a
      change reserved _ a keys ≤ out.balance a c.custody
      simp only [due] at sum
      split at sum <;> omega
    · intro i row found
      by_cases same : i = id
      · simp [write, same] at found
        subst row
        unfold Move at moved
        rw [ite_eq_right (Nat.ne_of_gt terms.1)] at moved
        exact moved.1
      · exact distinct i row (by simpa [write, same] using found)
  | finish o slot receipt out seen settled =>
    constructor
    · intro a keys unique
      have sum := sum_update s id ⟨o, slot, some receipt⟩ out a keys unique
      rw [seen] at sum
      simp only [due] at sum
      have sent := release_exact (o := o) (valid.2 _ _ seen) (distinct _ _ seen) settled a
      change reserved _ a keys ≤ out.balance a c.custody
      split at sum
      · have before := held a keys unique
        omega
      · rename_i omitted
        have before := held a (id :: keys) (List.nodup_cons.mpr ⟨omitted, unique⟩)
        change due a (s.book id) + reserved s a keys ≤ _ at before
        rw [seen] at before
        simp only [due] at before
        omega
    · intro i row found
      by_cases same : i = id
      · simp [write, same] at found
        subst row
        exact (distinct _ _ seen : o.owner ≠ c.custody)
      · exact distinct i row (by simpa [write, same] using found)

theorem custody (safe : Sound c s) (held : Covered c s) (distinct : Separate c s)
    (steps : Run c s t) : Covered c t ∧ Separate c t := by
  induction steps with
  | refl => exact ⟨held, distinct⟩
  | next earlier step ih =>
    exact preserve_funds (conservation safe earlier).1 ih.1 ih.2 step

theorem accounting (base : Ledger.Backed l) (calls : History v c (initial l) t) :
    Sound c t ∧ t.ledger.supply = l.supply ∧ Covered c t ∧ Separate c t := by
  have safe : Sound c (initial l) := ⟨base, fun _ _ h => by contradiction⟩
  have empty : Covered c (initial l) := by
    intro a keys unique
    have zero (xs : List Nat) : (xs.map (fun _ => 0 : Nat → Nat)).sum = 0 := by
      induction xs <;> simp_all
    simp [initial, reserved, due, zero]
  have steps := run calls
  exact ⟨(conservation safe steps).1, (conservation safe steps).2,
    custody safe empty (fun _ _ h => by contradiction) steps⟩

end SoraSwap.EscrowExecution
