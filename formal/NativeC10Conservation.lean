/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10History

/-!
Across any number of receipts, registrations and issuance have only
principal sources. Track auxiliary burns and both directions of auxiliary
balance changes explicitly. Include unprotected accounts and assets.
-/
namespace SoraSwap.NativeC10Conservation
open CodeC10Policy (Loaded)
open NativeC10Consent (Users)
open NativeProgram (Store)
open NativeOwnerRules (Encoding)
open NativeScale (Layout Matches)
open PostedHistory (Batch)
open MultiSigner (ledger Step)
open SignerTimeline (Population)
open CodeC10Privacy (Packet)
open SigningFiles (Bytes)
open NativePosting (Tagged full selected extras auxiliary)
open NativeC10History (Span series)
open NativeC10Series (entries replayed)
open Native (debit credit)
open NativeWallet (volume paid received)
open Iroha (LedgerEvent mintedBy burnedBy)
open NativeExact (update)

variable {n : Nat} {files : List Loaded} {codes : List Nat} {bundle : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {messages : List Bytes} {enc : Encoding} {chain : UInt16}
  {m : Layout n} {users : Users} {strict : Bool} {network : Bytes} {p : Population}
  {s : Ledger.State n} {w v : Store} {steps : List (Step p n)}
  {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet}

theorem extra (runs : Span files codes bundle table messages enc chain m users strict network p s w v steps ts bs ps)
    : ∀ e ∈ extras ts, NativeAuxiliary.Allowed e := by
  induction runs with
  | nil => simp [extras]
  | cons record _ _ ih =>
    intro e mem
    have left := record.receipt.native.history.endState.only
    simp only [extras,List.filter_append,List.map_append,List.mem_append] at mem
    exact mem.elim (left e) (ih e)

theorem noMint {es : List LedgerEvent} (only : ∀ e ∈ es, NativeAuxiliary.Allowed e)
    (d : Iroha.AssetDefId) : mintedBy d es = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have none : e.minted d = 0 := by
      have allowed := only e List.mem_cons_self
      cases e <;> first | rfl | contradiction
    have rest := ih (fun y mem => only y (.tail _ mem))
    simpa only [mintedBy,List.map_cons,List.sum_cons,none,Nat.zero_add] using rest

theorem opening (runs : Span files codes bundle table messages enc chain m users strict network p s w v steps ts bs ps)
    (nonempty : bs ≠ []) : Matches m s w.numeric.ledger := by
  cases runs with
  | nil => contradiction
  | cons record _ _ =>
    obtain ⟨mid,app,left,right,pre,post,early,late,_,_,_,empty,_,replay,_,settled⟩ :=
      record.receipt.native.history.cut [] _ rfl
    cases empty
    have no := settled.ordered.symm
    have nil : left = [] := List.map_eq_nil_iff.mp no
    subst left
    cases replay
    exact settled.exact (fun _ => rfl)

structure Principal (m : Layout n) (s t : Ledger.State n) (es : List LedgerEvent) : Prop where
  balances : ∀ a i, t.balance a i + volume (paid (m.key a i)) es =
    s.balance a i + volume (received (m.key a i)) es
  supply : ∀ a, t.supply a + burnedBy (m.id a) es = s.supply a + mintedBy (m.id a) es
  definitions : ∀ a, es.foldl (update (m.id a)) (m.visible a (s.policy a)) = m.visible a (t.policy a)

theorem principal (runs : Span files codes bundle table messages enc chain m users strict network p s w v steps ts bs ps)
    : Principal m s (ledger s steps) (entries m bs) := by
  induction runs with
  | nil => exact ⟨fun _ _ => rfl,fun _ => rfl,fun _ => rfl⟩
  | cons record _ _ ih =>
    rw [SharedSeries.ledger_append]
    have run := record.receipt.browser.executed
    simp only [entries,List.flatMap_cons,PostedHistory.batch,List.map_append] at ih ⊢
    constructor
    · intro a i
      have one := (NativeC10Settlement.principalTotals run m a).1 i
      have tail := ih.balances a i
      simp only [volume,List.map_append,List.sum_append] at one tail ⊢
      omega
    · intro a
      have one := (NativeC10Settlement.principalTotals run m a).2
      have tail := ih.supply a
      simp only [mintedBy,burnedBy,List.map_append,List.sum_append] at one tail ⊢
      omega
    · intro a
      rw [List.foldl_append,NativeC10Settlement.appSpec run]
      exact ih.definitions a

structure Physical (l u : Iroha.Ledger) (ts : List Tagged) : Prop where
  replay : Iroha.replay (full ts) l = .ok u
  issued : ∀ d, mintedBy d (full ts) = mintedBy d (selected ts)
  destroyed : ∀ d, burnedBy d (full ts) = burnedBy d (selected ts) + burnedBy d (extras ts)
  supply : ∀ d, u.supply d + burnedBy d (full ts) = l.supply d + mintedBy d (selected ts)
  definitions : ∀ d, u.spec d = (selected ts).foldl (update d) (l.spec d)
  wallets : ∀ k, u.amount k + volume (paid k) (selected ts) + auxiliary debit k l ts =
    l.amount k + volume (received k) (selected ts) + auxiliary credit k l ts

theorem physical {l u : Iroha.Ledger} (ok : NativePosting.Reconciled l ts u)
    (only : ∀ e ∈ extras ts, NativeAuxiliary.Allowed e) : Physical l u ts := by
  have destroyed := fun d : Iroha.AssetDefId => NativePosting.split_volume (·.burned d) ts
  refine ⟨ok.replayed,?_,destroyed,?_,NativeC10Settlement.spec ok.replayed only,ok.balances⟩
  · intro d
    have sum : mintedBy d (full ts) = mintedBy d (selected ts) + mintedBy d (extras ts) :=
      NativePosting.split_volume (·.minted d) ts
    rwa [noMint only,Nat.add_zero] at sum
  · intro d
    have all := ok.supply d
    rw [noMint only,Nat.add_zero,Nat.add_assoc] at all
    exact (congrArg (u.supply d + ·) (destroyed d)).trans all

/-- The prefix may end between the principal write and the final
auxiliary event of a handler. No prefix can conceal a temporary mint. -/
theorem atPrefix (runs : Span files codes bundle table messages enc chain m users strict network p s w v steps ts bs ps)
    {pre post : List LedgerEvent} (cut : full ts = pre ++ post) :
    ∃ left right mid, ts = left ++ right ∧ full left = pre ∧ full right = post ∧
      selected left ++ selected right = entries m bs ∧ Physical w.numeric.ledger mid left := by
  have h := replayed (series runs)
  obtain ⟨left,right,parts,head,tail⟩ := List.map_eq_append_iff.mp cut
  obtain ⟨mid,first,_⟩ := NativePosting.cut h.accounting parts
  refine ⟨left,right,mid,parts,head,tail,by rw [← NativePosting.selected_append,← parts,h.ordered],
    physical first ?_⟩
  intro e mem
  apply extra runs
  rw [parts]
  simp only [extras,List.filter_append,List.map_append,List.mem_append]
  exact Or.inl mem

structure Closing (m : Layout n) (w v : Store) (ts : List Tagged) (t : Ledger.State n) : Prop where
  physical : Physical w.numeric.ledger v.numeric.ledger ts
  definitions : ∀ a, v.numeric.ledger.spec (m.id a) = m.visible a (t.policy a)
  supply : ∀ a, v.numeric.ledger.supply (m.id a) + burnedBy (m.id a) (extras ts) = t.supply a
  wallets : ∀ a i, v.numeric.ledger.amount (m.key a i) + auxiliary debit (m.key a i) w.numeric.ledger ts =
    t.balance a i + auxiliary credit (m.key a i) w.numeric.ledger ts
  exact : (∀ k, auxiliary debit k w.numeric.ledger ts = 0) → Matches m t v.numeric.ledger

theorem closing (runs : Span files codes bundle table messages enc chain m users strict network p s w v steps ts bs ps)
    (nonempty : bs ≠ []) : Closing m w v ts (ledger s steps) := by
  have start := opening runs nonempty
  have h := replayed (series runs)
  have app := principal runs
  have all := physical h.accounting (extra runs)
  have definitions (a : Ledger.Asset) : v.numeric.ledger.spec (m.id a) =
      m.visible a ((ledger s steps).policy a) := by
    rw [all.definitions,h.ordered,start.spec,app.definitions]
  have supply (a : Ledger.Asset) : v.numeric.ledger.supply (m.id a) +
      burnedBy (m.id a) (extras ts) = (ledger s steps).supply a := by
    have actual := all.supply (m.id a)
    have expected := app.supply a
    rw [all.destroyed,h.ordered,start.supply] at actual
    omega
  have balances (a : Ledger.Asset) (i : Fin n) :
      v.numeric.ledger.amount (m.key a i) + auxiliary debit (m.key a i) w.numeric.ledger ts =
      (ledger s steps).balance a i + auxiliary credit (m.key a i) w.numeric.ledger ts := by
    have actual := all.wallets (m.key a i)
    have expected := app.balances a i
    rw [h.ordered,start.balances] at actual
    omega
  refine ⟨all,definitions,supply,balances,?_⟩
  intro free
  obtain ⟨credits,burns⟩ := NativeExact.zero all.replay (extra runs) free
  exact ⟨definitions,fun a => by simpa only [burns,Nat.add_zero] using supply a,
    fun a i => by simpa only [free,credits,Nat.add_zero] using balances a i⟩

theorem guarded (runs : Span files codes bundle table messages enc chain m users strict network p s w v steps ts bs ps)
    (nonempty : bs ≠ []) {a : Ledger.Asset} {i : Fin n}
    (protect : users (m.key a i).account = true) :
    v.numeric.ledger.amount (m.key a i) = (ledger s steps).balance a i +
      auxiliary credit (m.key a i) w.numeric.ledger ts := by
  have amount := (closing runs nonempty).wallets a i
  rwa [(replayed (series runs)).zero _ protect,Nat.add_zero] at amount

end SoraSwap.NativeC10Conservation
