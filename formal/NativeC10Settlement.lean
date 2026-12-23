/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Handlers
import NativeExact

/-!
Relate executed native handlers to the application ledger at arbitrary
prefixes. Admission and maintenance writes count at their true positions.
Comparing successful executions needs no extra representability bound
or assumption that recipients were present in the opening ledger.
-/
namespace SoraSwap.NativeC10Settlement
open Iroha (LedgerEvent AssetDefId replay burnedBy mintedBy)
open NativeScale (Layout Matches)
open NativeWallet (paid received volume)
open NativeProgram (Store Call Executes)
open NativeDirect (Row segments)
open NativeEffects (principal)
open NativePosting (Reconciled Tagged mark full selected extras auxiliary)
open NativeExact (update next_spec)
open Native (debit credit)

variable {n : Nat} {m : Layout n} {s t : Ledger.State n} {o : Ledger.Op n}
  {os : List (Ledger.Op n)} {auth : Ledger.Admit n}
  {w v : Store} {cs : List Call} {rs : List Row}

theorem wallet (ok : Ledger.step auth s o = some t) (m : Layout n) (a : Ledger.Asset) :
    (∀ i : Fin n, t.balance a i + paid (m.key a i) (m.event o) =
      s.balance a i + received (m.key a i) (m.event o)) ∧
    t.supply a + (m.event o).burned (m.id a) = s.supply a + (m.event o).minted (m.id a) := by
  rcases o with ⟨b,act⟩
  by_cases h : a = b
  · subst b
    obtain ⟨_,pay,mint⟩ := Ledger.exact_step ok
    have eq := fun i => (pay i).2
    cases act <;> simpa [paid,received,Layout.event,Ledger.debit,Ledger.credit,Ledger.destroyed,
      Ledger.issued,LedgerEvent.burned,LedgerEvent.minted,m.definition] using And.intro eq mint
  · obtain ⟨_,supply,balance⟩ := Ledger.frame ok a h
    cases act <;> simp [paid,received,Layout.event,LedgerEvent.burned,LedgerEvent.minted,
      m.definition,h,supply,balance]

theorem principalTotals (ok : Ledger.run auth s os = some t) (m : Layout n) (a : Ledger.Asset) :
    (∀ i : Fin n, t.balance a i + volume (paid (m.key a i)) (os.map m.event) =
      s.balance a i + volume (received (m.key a i)) (os.map m.event)) ∧
    t.supply a + burnedBy (m.id a) (os.map m.event) =
      s.supply a + mintedBy (m.id a) (os.map m.event) := by
  induction os generalizing s with
  | nil => cases ok; exact ⟨fun _ => rfl,rfl⟩
  | cons o os ih =>
    obtain ⟨u,step,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨first,issued⟩ := wallet step m a
    obtain ⟨rest,last⟩ := ih tail
    simp only [volume,burnedBy,mintedBy,List.map_cons,List.sum_cons] at rest last ⊢
    constructor
    · intro i
      have := first i
      have := rest i
      omega
    · omega

theorem visible (ok : Ledger.step auth s o = some t) (m : Layout n) (a : Ledger.Asset) :
    update (m.id a) (m.visible a (s.policy a)) (m.event o) = m.visible a (t.policy a) := by
  rcases o with ⟨b,act⟩
  by_cases same : a = b
  · subst b
    unfold Ledger.step at ok
    split at ok
    · cases ok
      change _ = m.visible a (if a = a then Ledger.nextPolicy (s.policy a) act else s.policy a)
      cases act <;> cases prior : s.policy a <;>
        simp [update,Layout.event,Layout.visible,Ledger.nextPolicy]
    · contradiction
  · have eq := (Ledger.frame ok a same).1
    cases act <;> simp [update,Layout.event,eq,same]

theorem appSpec (ok : Ledger.run auth s os = some t) (m : Layout n) (a : Ledger.Asset) :
    (os.map m.event).foldl (update (m.id a)) (m.visible a (s.policy a)) =
      m.visible a (t.policy a) := by
  induction os generalizing s with
  | nil => cases ok; rfl
  | cons o os ih =>
    obtain ⟨u,first,tail⟩ := Option.bind_eq_some_iff.mp ok
    rw [List.map_cons,List.foldl_cons,visible first]
    exact ih tail

theorem spec {l z : Iroha.Ledger} {xs : List Tagged}
    (ok : replay (full xs) l = .ok z)
    (only : ∀ e ∈ extras xs, NativeAuxiliary.Allowed e) (d : AssetDefId) :
    z.spec d = (selected xs).foldl (update d) (l.spec d) := by
  induction xs generalizing l with
  | nil => cases ok; rfl
  | cons x xs ih =>
    obtain ⟨b,e⟩ := x
    obtain ⟨u,step,rest⟩ := Iroha.replay_cons_ok (e := e) ok
    cases b
    · rw [ih rest (fun y h => only y (.tail _ h)),next_spec step]
      have k := only e (.head _)
      cases e <;> first | rfl | contradiction
    · rw [ih rest only,next_spec step]
      rfl

def tagged (rs : List Row) := mark (segments rs)

structure Settlement (m : Layout n) (w v : Store) (t : Ledger.State n)
    (os : List (Ledger.Op n)) (rs : List Row) : Prop where
  ledger : Reconciled w.numeric.ledger (tagged rs) v.numeric.ledger
  ordered : selected (tagged rs) = os.map m.event
  mintPolicy : NativePolicy.Aligned m t v
  definitions : ∀ a, v.numeric.ledger.spec (m.id a) = m.visible a (t.policy a)
  wallets : ∀ a i,
    v.numeric.ledger.amount (m.key a i) +
      auxiliary debit (m.key a i) w.numeric.ledger (tagged rs) =
    t.balance a i + auxiliary credit (m.key a i) w.numeric.ledger (tagged rs)
  supply : ∀ a, v.numeric.ledger.supply (m.id a) + burnedBy (m.id a) (extras (tagged rs)) =
    t.supply a
  noMint : ∀ d, mintedBy d (extras (tagged rs)) = 0
  only : ∀ e ∈ extras (tagged rs), NativeAuxiliary.Allowed e

theorem reconcile (start : Matches m s w.numeric.ledger) (aligned : NativePolicy.Aligned m s w)
    (run : Ledger.run auth s os = some t) (done : Executes w cs rs v)
    (standard : cs.all Call.standard = true) (order : os.map m.event = principal (segments rs)) :
    Settlement m w v t os rs := by
  have native := done.history.segmented
  have actual := NativeRealization.accounting native
  have only := NativeAuxiliary.fenced native
  have noMint := NativeAuxiliary.no_mint native
  have same := (NativePosting.selected_mark (segments rs)).trans order.symm
  refine ⟨actual,same,NativePolicy.aligned aligned run done standard order,?_,?_,?_,noMint,only⟩
  · intro a
    rw [spec actual.replayed only,same,start.spec,appSpec run]
  · intro a i
    have full := actual.balances (m.key a i)
    have app := (principalTotals run m a).1 i
    rw [same,start.balances] at full
    unfold tagged
    omega
  · intro a
    have full := actual.supply (m.id a)
    have app := (principalTotals run m a).2
    rw [same,noMint,start.supply] at full
    unfold tagged
    omega

theorem Settlement.exact (h : Settlement m w v t os rs)
    (free : ∀ k, auxiliary debit k w.numeric.ledger (tagged rs) = 0) :
    Matches m t v.numeric.ledger := by
  obtain ⟨credits,burns⟩ := NativeExact.zero h.ledger.replayed h.only free
  refine ⟨h.definitions,?_,?_⟩
  · intro a
    simpa only [burns,Nat.add_zero] using h.supply a
  · intro a i
    simpa only [credits,free,Nat.add_zero] using h.wallets a i

variable {limit : Iroha.AssetKey → Nat}

theorem Settlement.budget (h : Settlement m w v t os rs) :
    NativeEffectCheck.check w.numeric.ledger (segments rs) (os.map m.event) limit = true ↔
    ∀ k, auxiliary debit k w.numeric.ledger (tagged rs) ≤ limit k := by
  have run := h.ledger.replayed
  have order := h.ordered
  rw [tagged,NativePosting.full_mark] at run
  rw [tagged,NativePosting.selected_mark] at order
  rw [NativeEffectCheck.check_iff]
  exact ⟨fun ok => ok.2.2,fun yes => ⟨⟨_,run⟩,order.symm,yes⟩⟩

/-- Bounds every trace prefix, including an interrupted admission, by
net outgoing amounts per principal event plus the gross side allowance. -/
theorem Settlement.protect (h : Settlement m w v t os rs)
    (accepted : NativeEffectCheck.check w.numeric.ledger (segments rs) (os.map m.event) limit = true)
    {pre post : List Tagged} (cut : tagged rs = pre ++ post) (k : Iroha.AssetKey) :
    Native.total NativePosting.cost k w.numeric.ledger (full pre) ≤
      volume (fun e => paid k e - received k e) (os.map m.event) + limit k := by
  refine NativePosting.prefix_cap h.ledger cut ?_ (h.budget.mp accepted k)
  rw [← h.ordered,cut,NativePosting.selected_append]
  simp [volume]

end SoraSwap.NativeC10Settlement
