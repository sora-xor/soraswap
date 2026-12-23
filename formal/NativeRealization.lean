/- SPDX-License-Identifier: Apache-2.0 -/
import NativeAdmissions
import NativeOwnership
import NativeSpending

/-!
Compare actual handler executions in the Iroha model to the ordered
journal authorized by the browser audit. The principal replay uses the same
initial balances, supply and definitions. Its account table can include
recipients admitted by the full trace, with prior existence separately
proved at the exact credit. Only the full replay applies auxiliary writes.
-/
namespace SoraSwap.NativeRealization

open SignerTimeline (Population)
open MultiSigner (Directory Step invocations)
open EffectAudit (Permits accept)
open NativeOwnerRules (Encoding owner restrict)
open NativeOwnership (Silent Collision Source)
open NativeScale (Layout Matches events)
open NativeAdmissions (prepared)
open NativePosting (Tagged full mark selected extras auxiliary Reconciled)
open NativeEffects (Segment principal trace)
open NativeHandlerSegments (Segmented Grant)
open NativeEffectCheck (check Rejected)
open Native (total debit credit Batch)
open NativeWallet (paid volume)
open Iroha (AccountId AssetKey LedgerEvent burnedBy mintedBy)
open AssetAccess (Entry)
open JointBudget (Limits Books allowance)

variable {n : Nat} {p : Population} {users : Directory} {entries : List Entry}
  {s : Ledger.State n} {xs : List (Step p n)} {allow : Permits n}
  {chain : UInt16} {enc : Encoding} {protect : AccountId → Bool}
  {m : Layout n} {l base f v : Iroha.Ledger} {rows : List Segment} {limit : AssetKey → Nat}

def expected (m : Layout n) (s : Ledger.State n) (xs : List (Step p n)) :=
  events m (AssetHistory.journal s (invocations xs))

theorem accounting (run : Segmented l rows v) : Reconciled l (mark rows) v := by
  apply NativePosting.reconcile
  · rw [NativePosting.full_mark]
    exact run.toBatch
  rw [NativePosting.selected_mark]
  intro e mem
  induction run with
  | empty => contradiction
  | @cons l u v r rows h tail ih =>
    change e ∈ r.operation :: principal rows at mem
    rcases List.mem_cons.mp mem with eq | rest
    · subst e
      cases h with
      | issued handler ok posting actual => cases posting <;> trivial
    · exact ih rest

/-- The handler at a particular position has an actual authorization
    witness. Cut on position, so identical transfers remain distinct. -/
theorem grant_at (run : Segmented l rows v) {left right : List Segment} {r : Segment}
    (atRow : rows = left ++ r :: right) :
    ∃ x y, Segmented l left x ∧ Grant x r y ∧ Segmented y right v := by
  subst rows
  induction left generalizing l with
  | nil =>
    cases run with
    | cons first tail => exact ⟨_, _, .empty _, first, tail⟩
  | cons a left ih =>
    cases run with
    | cons first tail =>
      obtain ⟨x,y,before,here,after⟩ := ih tail
      exact ⟨_,_,.cons first before,here,after⟩

structure Report (entries : List Entry) (users : Directory) (s : Ledger.State n)
    (xs : List (Step p n)) (allow : Permits n) (chain : UInt16) (enc : Encoding)
    (protect : AccountId → Bool) (m : Layout n) (l base f : Iroha.Ledger)
    (rows : List Segment) (v : Iroha.Ledger) (limit : AssetKey → Nat) : Prop where
  opening : base = {l with account := base.account}
  signed : NativeOwnership.Report entries users s xs allow chain enc protect m base f
  native : Segmented l rows v
  ordered : expected m s xs = principal rows
  actual : Reconciled l (mark rows) v
  sideBound : ∀ k, auxiliary debit k l (mark rows) ≤ limit k
  balances : ∀ k, v.amount k + auxiliary debit k l (mark rows) =
    f.amount k + auxiliary credit k l (mark rows)
  supply : ∀ d, v.supply d + burnedBy d (extras (mark rows)) =
    f.supply d + mintedBy d (extras (mark rows))
  principalPosition : ∀ left r right, rows = left ++ r :: right →
    (∃ x y, Segmented l left x ∧ Grant x r y ∧ Segmented y right v) ∧
    NativePermits.Position entries users s xs (restrict p chain enc protect m allow) m base f
      (principal left) r.operation (principal right)
  payment : ∀ pre b e post, mark rows = pre ++ (b,e) :: post →
    ∃ before after, Reconciled l pre before ∧ e.apply before = .ok after ∧
      Reconciled after post v ∧ ∀ k, protect k.account = true → 0 < debit before k e →
      debit before k e ≤ before.amount k ∧
      ((b = true ∧ Source users s xs allow chain enc m (selected pre) e (selected post) k) ∨
       (b = false ∧ auxiliary debit k l pre + debit before k e ≤ limit k))
  silent : ∀ pk, protect (owner enc pk) = true → Silent xs pk →
    (∀ k : AssetKey, k.account = owner enc pk →
      total debit k l (trace rows) = auxiliary debit k l (mark rows) ∧
      total debit k l (trace rows) ≤ limit k ∧
      v.amount k + limit k ≥ l.amount k + total credit k l (trace rows)) ∨ Collision xs pk

theorem realize (opening : base = {l with account := base.account})
    (signed : NativeOwnership.Report entries users s xs allow chain enc protect m base f)
    (run : Segmented l rows v) (ok : check l rows (expected m s xs) limit = true) :
    Report entries users s xs allow chain enc protect m l base f rows v limit := by
  obtain ⟨_,same,safe⟩ := NativeEffectCheck.check_iff.mp ok
  have actual := accounting run
  have order : events m (AssetHistory.journal s (invocations xs)) = selected (mark rows) :=
    same.trans (NativePosting.selected_mark rows).symm
  have virtual := signed.permits.receipt
  refine ⟨opening,signed,run,same,actual,safe,?_,?_,?_,?_,?_⟩
  · intro k
    have summary := actual.balances k
    have model := (NativeWallet.reconcile virtual.replay).allKeys k
    rw [order, show base.amount k = l.amount k from congrArg (fun t => t.amount k) opening] at model
    omega
  · intro d
    have summary := actual.supply d
    have model := virtual.supply d
    rw [order, show base.supply d = l.supply d from congrArg (fun t => t.supply d) opening] at model
    omega
  · intro left r right atRow
    refine ⟨grant_at run atRow, signed.permits.positions _ _ _ ?_⟩
    rw [order, NativePosting.selected_mark, atRow]
    simp only [principal, List.map_append, List.map_cons]
  · intro pre b e post atEvent
    obtain ⟨before,after,first,step,last,atKey⟩ := NativePosting.position actual atEvent
    refine ⟨before,after,first,step,last,?_⟩
    intro k guarded positive
    obtain ⟨_,funds,_,charged⟩ := atKey k
    refine ⟨funds,?_⟩
    cases b
    · have bound := safe k
      rw [charged rfl] at bound
      exact .inr ⟨rfl, by omega⟩
    · have atPrincipal : events m (AssetHistory.journal s (invocations xs)) =
          selected pre ++ e :: selected post := by
        rw [order, atEvent, NativePosting.selected_append]
        rfl
      have kind := actual.kind e (by rw [← order, atPrincipal]; simp)
      rw [NativePosting.charge before k e kind] at positive
      exact .inl ⟨rfl,signed.debit _ _ _ atPrincipal k guarded positive⟩
  · intro pk guarded quiet
    rcases signed.unspent pk guarded quiet with clean | collision
    · left
      intro k named
      have none := (clean k named).1
      rw [order] at none
      have debits := actual.debits k
      rw [none, Nat.zero_add, NativePosting.full_mark] at debits
      have balance := Native.exact_trace k run.replayed (run.toBatch.replayed.2 _)
      have bound := safe k
      exact ⟨debits, by omega, by omega⟩
    · exact .inr collision

/-- A zero auxiliary allowance closes the gap even for gross spending.
    The only alternative is a specific collision between two keys. -/
theorem no_debit (r : Report entries users s xs allow chain enc protect m l base f rows v limit)
    (pk : SigningBoundary.Seed) (guarded : protect (owner enc pk) = true)
    (quiet : Silent xs pk) (free : ∀ k : AssetKey, k.account = owner enc pk → limit k = 0) :
    (∀ k : AssetKey, k.account = owner enc pk →
      total debit k l (trace rows) = 0 ∧
      v.amount k = l.amount k + total credit k l (trace rows)) ∨ Collision xs pk := by
  rcases r.silent pk guarded quiet with clean | collision
  · left
    intro k name
    have bound := (clean k name).2.1
    rw [free k name] at bound
    have flow := Native.exact_trace k r.native.replayed (r.native.toBatch.replayed.2 _)
    exact ⟨Nat.eq_zero_of_le_zero bound, by omega⟩
  · exact .inr collision

/-- Use the request-level spending audit, plus a separate bound on other
    debits, to cap outgoing native amounts at every physical event prefix. -/
theorem spending (r : Report entries users s xs allow chain enc protect m l base f rows v limit)
    (start : Matches m s l) (keys : List Nat) (a : Ledger.Asset) (i : Fin n)
    (budget : Limits) (book : Books)
    (ok : SpendAudit.replay p.sha p.fields users keys a i s (SignerAudit.inputs xs) budget book = true)
    (pre post : List LedgerEvent) (atCut : trace rows = pre ++ post) :
    total NativePosting.cost (m.key a i) l pre ≤
      (keys.map (allowance budget book)).sum + limit (m.key a i) := by
  rw [SpendAudit.replay_eq] at ok
  have receipt := r.signed.permits.receipt
  have prior : Matches m s base := by
    rw [r.opening]
    exact ⟨start.spec,start.supply,start.balances⟩
  have bounded := NativeSpending.bounded prior receipt.result receipt.replay (SpendAudit.sound ok)
  let before := (mark rows).take pre.length
  let after := (mark rows).drop pre.length
  have split : mark rows = before ++ after := (List.take_append_drop _ _).symm
  have same : full before = pre := by
    change ((mark rows).take pre.length).map Prod.snd = pre
    rw [List.map_take]
    change (full (mark rows)).take pre.length = pre
    rw [NativePosting.full_mark, atCut, List.take_left]
  have signed := bounded.cap (selected before) (selected after) (by
    change expected m s xs = _
    rw [r.ordered, ← NativePosting.selected_mark, split, NativePosting.selected_append])
  rw [← same]
  exact NativePosting.prefix_cap r.actual split signed (r.sideBound _)

/-- Never infer the ordered match from the final balance. Classify the
    exact list supplied by a concrete sequence of successful handlers. -/
theorem classify (approved : AssetAccess.approved entries)
    (mapped : AssetTrace.Mapped entries (invocations xs))
    (accepted : accept users s xs (restrict p chain enc protect m allow) = true)
    (start : Matches m s l) (safe : LedgerScale.Safe m.scale s)
    (room : LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations xs)))
    (run : Segmented l rows v) (limit : AssetKey → Nat) :
    (check l rows (expected m s xs) limit = true ∧
      ∃ f, Report entries users s xs allow chain enc protect m l (prepared l (trace rows)) f
        rows v limit) ∨
    (check l rows (expected m s xs) limit = false ∧ Rejected l rows (expected m s xs) limit) := by
  cases ok : check l rows (expected m s xs) limit with
  | true =>
    have order := (NativeEffectCheck.check_iff.mp ok).2.1
    have ready := NativeAdmissions.ready (m := m) (journal := AssetHistory.journal s (invocations xs))
      run.replayed order
    obtain ⟨f,signed⟩ := (NativeOwnership.verified approved users s xs allow chain enc protect m
      (prepared l (trace rows)) mapped accepted (NativeAdmissions.prepared_preserves start _)
      safe room ready).1
    exact .inl ⟨rfl,f,realize rfl signed run ok⟩
  | false => exact .inr ⟨rfl,(NativeEffectCheck.rejected_iff run).mp ok⟩

def Checked (entries : List Entry) : Prop :=
  ∀ {n : Nat} {p : Population} (users : Directory) (s : Ledger.State n) (xs : List (Step p n))
    (allow : Permits n) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (l : Iroha.Ledger),
    AssetTrace.Mapped entries (invocations xs) →
    accept users s xs (restrict p chain enc protect m allow) = true →
    Matches m s l → LedgerScale.Safe m.scale s →
    LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations xs)) →
    ∀ left right, xs = left ++ right → ∀ es v, Batch l es v →
      ∃ rows, Segmented l rows v ∧ trace rows = es ∧ Reconciled l (mark rows) v ∧
        ∀ limit, (check l rows (expected m s left) limit = true ∧
          ∃ f, Report entries users s left allow chain enc protect m l (prepared l es) f rows v limit) ∨
          (check l rows (expected m s left) limit = false ∧ Rejected l rows (expected m s left) limit)

theorem verified (approved : AssetAccess.approved entries) : Checked entries := by
  intro n p users s xs allow chain enc protect m l mapped ok start safe room left right split es v run
  subst xs
  obtain ⟨first, budget⟩ := NativeOwnership.prefix_conditions mapped room
  obtain ⟨rows,batch,same,_⟩ := NativeHandlerSegments.batch run
  subst es
  exact ⟨rows,batch,rfl,accounting batch,
    classify approved first (EffectAudit.accept_prefix ok) start safe budget batch⟩

end SoraSwap.NativeRealization

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeRealization.accounting, `SoraSwap.NativeRealization.grant_at,
      `SoraSwap.NativeRealization.realize, `SoraSwap.NativeRealization.no_debit,
      `SoraSwap.NativeRealization.spending, `SoraSwap.NativeRealization.classify,
      `SoraSwap.NativeRealization.verified] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked signed owner and spending audits against complete Iroha handler traces"
