/- SPDX-License-Identifier: Apache-2.0 -/
import C10VaultDepositLeg
import C10CustodyExamples
import C10CustodyPrivacy

/-! At every prefix of the physical journal, count the notices whose
principal legs have finished. The next deposit may already have paid
in its collateral, even though its shares have not been issued. -/
namespace VaultInFlight
open SoraSwap
open NativeC10WriterHistory (Linked Published)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open NativeScale (Layout Matches)
open NativeProgram (Store)
open NativePosting (Tagged Reconciled full selected extras auxiliary)
open MultiSigner (Step events ledger)
open PostedHistory (Batch)
open CodeC10Privacy (Packet Channel)
open SignerTimeline (Population)
open SigningFiles (Bytes)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open Iroha (LedgerEvent AssetKey burnedBy)
open NativeWallet (paid received volume)
open Native (debit credit)
open NativeC10Conservation (Closing)
set_option Elab.async false

variable {n : Nat} {enc : Encoding} {chain : UInt16} {layout : Layout n} {protect : Users}
  {strict : Bool} {network : Bytes} {p : Population} {w endStore : Store} {steps : List (Step p n)}
  {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet} {rows : List Row}
  {forms : Codecs} {secrets : Credentials} {raw : Bytes} {idle : List Nat}
  {texts : List String} {order : List (Option Channel)}

open VaultBatch (Registry Notice Ready)
open CodeC10VaultBook (Names)
open CodeC10VaultAudit (Frame Evidence trusted)
open CodeVaultDirectory (Directory project)
open VaultHistory (Audit)
open VaultReserves (held required covered)
open VaultReleaseCheck (gross burned inflow retiredAmount)
open NativeScope (Scope Exact agrees)
variable {m v : Nat} {names : Names n v} {c : Registry n m v}
    {s t z : Directory n m v} {db : StatePoint.Store} {fs : List Frame}
    {rs : List (Notice n m v)} {r : Notice n m v}
    {root : StateRoot.Word} {es : List Evidence}


open VaultReleaseCheck (payments startAt)
open VaultCustody (scope account debt)
open NativeScope (replayLedger)
variable {i j : Nat} {extra : Fin v → Nat} {u : Ledger.State n}

def Aligned (c : Registry n m v) (rs : List (Notice n m v)) (i j : Nat) (extra : Fin v → Nat) :=
  j ≤ rs.length ∧
  ((i = startAt c rs j ∧ extra = fun _ => 0) ∨
    (i = startAt c rs j + 1 ∧ ∃ r q, rs[j]? = some r ∧ 0 < q ∧
      r.event = .deposit r.actor q ∧ ∀ k, extra k =
        if VaultReserves.key c k = VaultReserves.key c r.vault then q else 0))

theorem advance (h : Aligned c rs i j extra) (r : Notice n m v) :
    Aligned c (r :: rs) ((payments c r).length + i) (j+1) extra := by
  simp only [Aligned,startAt,List.take_succ_cons,List.flatMap_cons,List.length_append,
    List.length_cons,List.getElem?_cons_succ,Nat.succ_le_succ_iff] at *
  exact ⟨h.1,h.2.imp (fun ⟨eq,ok⟩ => ⟨by rw [eq],ok⟩) (fun ⟨eq,ok⟩ => ⟨by rw [eq,Nat.add_assoc],ok⟩)⟩

def Holds (c : Registry n m v) (t : Directory n m v) (u : Ledger.State n) (extra : Fin v → Nat) :=
  ∀ k, u.balance (c.cfg k).underlying (c.cfg k).custody = held c t k + extra k ∧
    u.supply (c.cfg k).share = (t.totals k).shares

theorem holds (ready : Ready c t) : Holds c t t.ledger (fun _ => 0) :=
  fun k => ⟨rfl,(ready.2 k).sound.supply⟩

theorem progress (audit : Audit names c s db bs rows fs rs z)
    (start : covered c s = true) (bound : i ≤ (rs.flatMap (payments c)).length)
    (run : replayLedger s.ledger ((rs.flatMap (payments c)).take i) = some u) :
    ∃ j t extra, Aligned c rs i j extra ∧
      Audit names c s db (bs.take j) (rows.take j) (fs.take j) (rs.take j) t ∧
      Holds c t u extra := by
  induction audit generalizing i with
  | nil ready =>
    simp only [List.flatMap_nil,List.length_nil,Nat.le_zero] at bound
    simp only [List.flatMap_nil,List.take_nil,replayLedger,Ledger.run,Option.some.injEq] at run
    subst u
    exact ⟨0,_,_,⟨Nat.le_refl _,.inl ⟨bound,rfl⟩⟩,.nil ready,holds ready⟩
  | @cons s t z db b a f r bs rows fs rs head tail ih =>
    obtain ⟨d,x,_,_,entry⟩ := head.settled
    rw [List.flatMap_cons] at bound run
    rw [List.length_append] at bound
    by_cases inside : i < (payments c r).length
    · rw [List.take_append_of_le_length (Nat.le_of_lt inside)] at run
      have size : (payments c r).length ≤ 2 := by
        unfold payments
        cases r.event <;> simp [VaultJournal.postings]
      by_cases atStart : i = 0
      · subst i
        have eq : some s.ledger = some u := run
        rw [← Option.some.inj eq]
        exact ⟨0,s,_,⟨Nat.zero_le _,.inl ⟨rfl,rfl⟩⟩,.nil entry.paid.prior,holds entry.paid.prior⟩
      have one : i = 1 := by omega
      subst i
      obtain ⟨q,pos,event,_,same,gain⟩ := VaultCustody.depositLeg entry.paid inside run
      refine ⟨0,s,fun k => if VaultReserves.key c k = VaultReserves.key c r.vault then q else 0,
        ⟨Nat.zero_le _,.inr ⟨rfl,r,q,rfl,pos,event,fun _ => rfl⟩⟩,.nil entry.paid.prior,?_⟩
      intro k
      exact ⟨gain k,(same _).trans (entry.paid.prior.2 k).sound.supply⟩
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt inside)
      rw [List.take_length_add_append,NativeScope.sequential] at run
      obtain ⟨mid,first,next⟩ := run
      have right := NativeScope.replayed entry.paid.ledger
      rw [entry.paid.exactOps] at right
      have eq : mid = t.ledger := Option.some.inj (first.symm.trans right)
      subst mid
      have secure := (VaultReserves.funded (.cons head (.nil entry.paid.after)) start).1
      obtain ⟨j,fin,inc,aligned,initial,agrees⟩ := ih secure (Nat.le_of_add_le_add_left bound) next
      exact ⟨j+1,fin,inc,advance aligned r,.cons head initial,agrees⟩

/-- Even before a share mint, the incoming amount is set aside in full
on top of the debts at the last completed notice and initial surplus. -/
structure Backing (layout : Layout n) (c : Registry n m v) (s t : Directory n m v)
    (l : Iroha.Ledger) (extra : Fin v → Nat) : Prop where
  credit : ∀ k, l.amount (account layout c k) = held c t k + extra k
  shares : ∀ k, l.supply (layout.id (c.cfg k).share) = (t.totals k).shares
  reserved : ∀ k, debt layout c t k + extra k + (held c s k - debt layout c s k) ≤
    l.amount (account layout c k)

theorem backing {l : Iroha.Ledger} {allBatches : List (Batch n)}
    (audit : Audit names c s db bs rows fs rs t)
    (start : covered c s = true) (progressed : Holds c t u extra)
    (same : Exact layout (NativeScope.track allBatches (scope c)) u l) :
    Backing layout c s t l extra := by
  have eq (k : Fin v) : l.amount (account layout c k) = held c t k + extra k :=
    (same.balance _ _ (List.mem_append_right _ (NativeScope.allWallets
      (VaultCustody.underlying c k) _))).trans (progressed k).1
  refine ⟨eq,fun k => (same.supply _ (List.mem_append_right _
    (VaultCustody.share c k))).trans (progressed k).2,?_⟩
  intro k
  obtain ⟨prior,after,_⟩ := VaultHistory.later audit
  obtain ⟨funded,margin⟩ := VaultReserves.funded audit start
  rw [eq,VaultCustody.total prior,VaultCustody.total after]
  have growth := margin k
  have safe := VaultReserves.coveredIff.mp funded k
  omega

theorem physical (audit : Audit names c s db bs rows fs rs z)
    (start : covered c s = true)
    (native : NativeScope.Settled layout (scope c) s.ledger z.ledger w endStore ts bs)
    {left right : List Tagged} (split : ts = left ++ right) :
    ∃ l j t extra,
      Iroha.replay (full left) w.numeric.ledger = .ok l ∧
      Iroha.replay (full right) l = .ok endStore.numeric.ledger ∧
      Aligned c rs (selected left).length j extra ∧
      Audit names c s db (bs.take j) (rows.take j) (fs.take j) (rs.take j) t ∧
      Backing layout c s t l extra := by
  obtain ⟨l,part⟩ := native.cuts left right split
  have run := part.before
  have bound := part.count
  have exactState := part.balances
  have same : bs.flatMap Batch.ops = rs.flatMap (payments c) := VaultReleaseCheck.principal audit
  rw [same] at run bound exactState
  obtain ⟨j,t,extra,aligned,audited,ok⟩ := progress audit start bound run
  exact ⟨l,j,t,extra,part.first.replayed,part.rest.replayed,aligned,audited,
    backing audited start ok exactState⟩

theorem screened
    (pass : VaultCustody.release enc steps forms secrets idle texts ps names c s bs rows order
      root es layout ts = some raw) :
    NativeScope.release enc s.ledger steps forms secrets idle texts ps rows order layout bs ts
      (scope c) = some raw := by
  obtain ⟨receipt,_,clean⟩ := VaultCustody.accepted.mp pass
  exact Option.filter_eq_some_iff.mpr ⟨(VaultReleaseCheck.admitted.mp receipt).1,clean⟩

/-- Use the same history and accepted bytes for the financial guarantees
and for every split of the credential and signed-argument checks. -/
theorem secured
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain layout protect
      strict network p s.ledger w endStore steps ts bs ps rows)
    (ready : Ready c s) (trust : trusted db fs)
    (pass : VaultCustody.release enc steps forms secrets idle texts ps names c s bs rows order
      (StatePoint.commitment db) (fs.map Frame.data) layout ts = some raw) :
    CodeC10VaultPrivacy.Private forms names c (fs.map Frame.data) raw ∧
    ∃ z rs, VaultHistory.replay names c s (StatePoint.commitment db) bs rows
        (fs.map Frame.data) = some (z,rs) ∧
      Audit names c s db bs rows fs rs z ∧
      (∀ left right, ts = left ++ right →
        ∃ l j t extra,
          Iroha.replay (full left) w.numeric.ledger = .ok l ∧
          Iroha.replay (full right) l = .ok endStore.numeric.ledger ∧
          Aligned c rs (selected left).length j extra ∧
          Audit names c s db (bs.take j) (rows.take j) (fs.take j) (rs.take j) t ∧
          Backing layout c s t l extra) ∧
      ∀ i, ∃ pre post left right mid front back t,
        WriterCuts.Cut enc chain layout protect strict network p s.ledger w endStore steps ts
          bs ps rows i pre post left right mid front back ∧
        Audit names c s db (bs.take i) (rows.take i) (fs.take i) (rs.take i) t ∧
        VaultCustody.Compared layout c s t w mid (rs.take i) ∧
        CustodyPrivacy.Secured pre post forms secrets idle texts chain bs ps front back rows i
          raw order := by
  obtain ⟨_,_,_,_,privacy,z,rs,replay,audit,_,native,_,all⟩ :=
    VaultCustody.secured history ready trust pass
  have start := (VaultCustody.accepted.mp pass).2.1
  refine ⟨privacy,z,rs,replay,audit,fun _ _ h => physical audit start native h,?_⟩
  intro i
  obtain ⟨pre,post,left,right,mid,front,back,t,cut,before,_,compared⟩ := all i
  exact ⟨pre,post,left,right,mid,front,back,t,cut,before,compared,
    CustodyPrivacy.secured history (screened pass) cut⟩

open CustodyExamples (journal)
open VaultBatchExamples (registry notices start funded pending paid first)
open VaultPostedExamples (unit)
set_option exponentiation.threshold 512
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def awaiting (k : Fin 2) := if k = 0 then 2 * unit else 0

def snapshot (position count : Nat) (t : Directory 3 1 2) (aside : Fin 2 → Nat) : Prop :=
  Aligned registry notices position count aside ∧
  ∃ l, Iroha.replay (full (journal.take position)) CustodyExamples.opening = .ok l ∧
    Backing CustodyExamples.layout registry start t l aside

theorem observed {pos : Nat} {d : Directory 3 1 2} {aside : Fin 2 → Nat}
    (ok : (Iroha.replay (full (journal.take pos)) CustodyExamples.opening).toOption.isSome = true)
    (backed : Backing CustodyExamples.layout registry start d
      ((Iroha.replay (full (journal.take pos)) CustodyExamples.opening).toOption.get ok) aside) :
    ∃ l, Iroha.replay (full (journal.take pos)) CustodyExamples.opening = .ok l ∧
      Backing CustodyExamples.layout registry start d l aside := by
  generalize Iroha.replay (full (journal.take pos)) CustodyExamples.opening = result at *
  cases result with
  | error e => contradiction
  | ok l => exact ⟨l,rfl,backed⟩

theorem stages :
    snapshot 0 0 start (fun _ => 0) ∧
    snapshot 1 0 start awaiting ∧
    snapshot 2 1 funded (fun _ => 0) ∧
    snapshot 3 2 pending (fun _ => 0) ∧
    snapshot 4 3 paid (fun _ => 0) := by
  have part : Aligned registry notices 1 0 awaiting := by
    refine ⟨Nat.zero_le _,.inr ⟨rfl,first,2*unit,rfl,by decide +kernel,rfl,?_⟩⟩
    decide +kernel
  refine ⟨⟨⟨by decide,.inl ⟨rfl,rfl⟩⟩,?_⟩,⟨part,?_⟩,
    ⟨⟨by decide,.inl ⟨rfl,rfl⟩⟩,?_⟩,⟨⟨by decide,.inl ⟨rfl,rfl⟩⟩,?_⟩,
    ⟨⟨by decide,.inl ⟨rfl,rfl⟩⟩,?_⟩⟩
  all_goals
    refine observed (by decide +kernel) ⟨?_,?_,?_⟩
  all_goals decide +kernel

open Lean in
run_elab do
  for name in #[`VaultInFlight.advance,
      `VaultInFlight.holds,
      `VaultInFlight.progress,
      `VaultInFlight.backing,
      `VaultInFlight.physical,
      `VaultInFlight.screened,
      `VaultInFlight.secured,
      `VaultInFlight.observed,
      `VaultInFlight.stages] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end VaultInFlight

