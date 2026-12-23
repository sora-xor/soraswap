/- SPDX-License-Identifier: Apache-2.0 -/
import C10VaultReserves
import C10WriterCuts
import C10NativeScope

/-! Reconcile each vault, and all vaults sharing a physical account,
at the opening, between receipts and at the closing native store. -/
namespace VaultCustody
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

def assets (c : Registry n m v) :=
  (List.finRange v).flatMap fun k => [(c.cfg k).underlying,(c.cfg k).share]

def scope (c : Registry n m v) : Scope n := NativeScope.complete (assets c)

def account (layout : Layout n) (c : Registry n m v) (k : Fin v) :=
  layout.key (c.cfg k).underlying (c.cfg k).custody

theorem sameAccount {k j : Fin v} :
    account layout c k = account layout c j ↔ VaultReserves.key c k = VaultReserves.key c j := by
  simp [account,VaultReserves.key]

theorem underlying (c : Registry n m v) (k : Fin v) : (c.cfg k).underlying ∈ assets c :=
  List.mem_flatMap.mpr ⟨k,List.mem_finRange _,List.mem_cons_self⟩

theorem share (c : Registry n m v) (k : Fin v) : (c.cfg k).share ∈ assets c :=
  List.mem_flatMap.mpr ⟨k,List.mem_finRange _,List.mem_cons_of_mem _ List.mem_cons_self⟩

def debt (layout : Layout n) (c : Registry n m v) (s : Directory n m v) (k : Fin v) :=
  ((List.finRange v).map fun j =>
    if account layout c k = account layout c j then
      (s.totals j).shares + Vault.obligations (project s j) else 0).sum

theorem total (ready : Ready c s) (k : Fin v) :
    debt layout c s k = required c s k := by
  simp only [debt,sameAccount,VaultReserves.obligations ready]

structure Solvent (layout : Layout n) (c : Registry n m v) (s : Directory n m v)
    (l : Iroha.Ledger) : Prop where
  exact : Exact layout (scope c) s.ledger l
  minted : ∀ k, l.supply (layout.id (c.cfg k).share) = (s.totals k).shares
  allShares : ∀ k, ((List.finRange n).map fun i =>
    l.amount (layout.key (c.cfg k).share i)).sum = l.supply (layout.id (c.cfg k).share)
  funds : ∀ k, l.amount (account layout c k) = held c s k
  pooled : ∀ k, debt layout c s k ≤ l.amount (account layout c k)
  backing : ∀ k, (s.totals k).assets + (s.totals k).pending ≤ l.amount (account layout c k)

theorem solvent {l : Iroha.Ledger} (ready : Ready c s) (backed : covered c s = true)
    (same : Exact layout (scope c) s.ledger l) : Solvent layout c s l := by
  have balance (k : Fin v) : l.amount (account layout c k) = held c s k :=
    same.balance _ _ (NativeScope.allWallets (underlying c k) _)
  refine ⟨same,fun k => (same.supply _ (share c k)).trans (ready.2 k).sound.supply,
    ?_,balance,?_,?_⟩
  · intro k
    have all : Ledger.Backed s.ledger := (ready.2 k).sound.ledger
    rw [same.supply _ (share c k),← all (c.cfg k).share]
    exact congrArg List.sum (List.map_congr_left (fun i _ =>
      same.balance _ i (NativeScope.allWallets (share c k) i)))
  · intro k
    rw [total ready,balance]
    exact VaultReserves.coveredIff.mp backed k
  · intro k
    rw [balance]
    exact (ready.2 k).sound.custody


theorem auditedPrefix (ok : Audit names c s db bs rows fs rs z) (i : Nat) :
    ∃ t, Audit names c s db (bs.take i) (rows.take i) (fs.take i) (rs.take i) t := by
  induction ok generalizing i with
  | nil ready =>
    simp only [List.take_nil]
    exact ⟨_,.nil ready⟩
  | cons head tail ih =>
    cases i with
    | zero => exact ⟨_,.nil (VaultHistory.later (.cons head tail)).1⟩
    | succ j =>
      obtain ⟨_,pre⟩ := ih j
      exact ⟨_,.cons head pre⟩

structure Compared (layout : Layout n) (c : Registry n m v) (s t : Directory n m v)
    (w mid : Store) (rs : List (Notice n m v)) : Prop where
  opening : Solvent layout c s w.numeric.ledger
  closing : Solvent layout c t mid.numeric.ledger
  supply : ∀ k, mid.numeric.ledger.supply (layout.id (c.cfg k).share) + gross k burned rs =
    w.numeric.ledger.supply (layout.id (c.cfg k).share) + gross k inflow rs
  claims : ∀ k, (t.totals k).pending + gross k retiredAmount rs =
    (s.totals k).pending + gross k burned rs
  surplus : ∀ k, w.numeric.ledger.amount (account layout c k) - debt layout c s k ≤
    mid.numeric.ledger.amount (account layout c k) - debt layout c t k

theorem compare {mid : Store} (audit : Audit names c s db bs rows fs rs t)
    (start : covered c s = true)
    (one : Exact layout (scope c) s.ledger w.numeric.ledger)
    (two : Exact layout (scope c) t.ledger mid.numeric.ledger) :
    Compared layout c s t w mid rs := by
  obtain ⟨prior,after,_⟩ := VaultHistory.later audit
  obtain ⟨finish,extra⟩ := VaultReserves.funded audit start
  have opening := solvent prior start one
  have closing := solvent after finish two
  refine ⟨opening,closing,?_,fun k => (VaultReleaseCheck.changes audit k).2,?_⟩
  · intro k
    rw [one.supply _ (share c k),two.supply _ (share c k)]
    exact (VaultReleaseCheck.reconciled audit k).supply
  · intro k
    rw [opening.funds,closing.funds,total prior,total after]
    exact extra k

theorem boundaries (history : Linked compiled registryCodes bundle targetCalls signingBytes
    enc chain layout protect strict network p s.ledger w endStore steps ts bs ps rows)
    (audit : Audit names c s db bs rows fs rs z) (used : bs ≠ [])
    (start : covered c s = true) (close : agrees layout (scope c) ts = true) (i : Nat) :
    ∃ pre post left right mid front back t,
      WriterCuts.Cut enc chain layout protect strict network p s.ledger w endStore steps ts
        bs ps rows i pre post left right mid front back ∧
      Audit names c s db (bs.take i) (rows.take i) (fs.take i) (rs.take i) t ∧
      t.ledger = ledger s.ledger pre ∧ Compared layout c s t w mid (rs.take i) := by
  obtain ⟨pre,post,left,right,mid,front,back,cut⟩ := WriterCuts.boundary history i
  obtain ⟨t,first⟩ := auditedPrefix audit i
  have app := (VaultHistory.later first).2.2.2
  have native := FundingJournal.executed (NativeScope.again cut.before)
  have aligned := app.closed.trans native.closed.symm
  have opening := NativeC10Conservation.opening (NativeC10WriterHistory.paired history).1 used
  refine ⟨_,_,_,_,_,_,_,t,cut,first,aligned,
    compare first start (NativeScope.exactOf opening _) ?_⟩
  rw [aligned]
  by_cases inside : i < bs.length
  · exact NativeScope.exactOf (cut.exact inside) _
  · obtain ⟨none,_,_,last⟩ := cut.terminal (Nat.le_of_not_gt inside)
    have whole := cut.stepsEq
    rw [none,List.append_nil] at whole
    rw [← whole,last]
    exact (NativeScope.finalIff history used).mp close


/-- For release, protect even idle registered assets throughout the
journal. The weaker final balance comparison alone suffices for
'boundaries' because later receipts authenticate their own openings. -/
def release (enc : Encoding) (steps : List (Step p n)) (forms : Codecs)
    (secrets : Credentials) (idle : List Nat) (texts : List String) (ps : List Packet)
    (names : Names n v) (c : Registry n m v) (s : Directory n m v) (bs : List (Batch n))
    (rows : List Row) (order : List (Option Channel)) (root : StateRoot.Word)
    (es : List Evidence) (layout : Layout n) (ts : List Tagged) :=
  (VaultReleaseCheck.receipt enc steps forms secrets idle texts ps names c s bs rows order
    root es).filter fun _ => covered c s && NativeScope.check layout bs ts (scope c)

theorem accepted :
    release enc steps forms secrets idle texts ps names c s bs rows order root es layout ts =
      some raw ↔
    VaultReleaseCheck.receipt enc steps forms secrets idle texts ps names c s bs rows order
      root es = some raw ∧ covered c s = true ∧ NativeScope.check layout bs ts (scope c) = true := by
  simp only [release,Option.filter_eq_some_iff,Bool.and_eq_true]

theorem secured
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain layout protect
      strict network p s.ledger w endStore steps ts bs ps rows)
    (ready : Ready c s) (trust : trusted db fs)
    (pass : release enc steps forms secrets idle texts ps names c s bs rows order
      (StatePoint.commitment db) (fs.map Frame.data) layout ts = some raw) :
    NativeC10Funding.Audited compiled registryCodes bundle targetCalls signingBytes enc chain layout
      protect strict network p s.ledger w endStore steps ts bs ps forms secrets ∧
    Published chain bs rows raw ∧
    (∀ out ∈ WriterCredentials.outputs raw ps order,
      WriterCredentials.Confidential p (events steps) forms secrets idle texts rows out) ∧
    WriterChannels.Protected p steps forms secrets idle texts rows raw ∧
    CodeC10VaultPrivacy.Private forms names c (fs.map Frame.data) raw ∧
    ∃ z rs, VaultHistory.replay names c s (StatePoint.commitment db) bs rows
        (fs.map Frame.data) = some (z,rs) ∧
      Audit names c s db bs rows fs rs z ∧ z.ledger = ledger s.ledger steps ∧
      NativeScope.Settled layout (scope c) s.ledger z.ledger w endStore ts bs ∧
      Compared layout c s z w endStore rs ∧
      ∀ i, ∃ pre post left right mid front back t,
        WriterCuts.Cut enc chain layout protect strict network p s.ledger w endStore steps ts
          bs ps rows i pre post left right mid front back ∧
        Audit names c s db (bs.take i) (rows.take i) (fs.take i) (rs.take i) t ∧
        t.ledger = ledger s.ledger pre ∧ Compared layout c s t w mid (rs.take i) := by
  obtain ⟨receipt,start,test⟩ := accepted.mp pass
  obtain ⟨funded,pub,secrets,users,privacy,z,rs,replay,audit,eq,_⟩ :=
    VaultReleaseCheck.captured history ready trust receipt
  have native := NativeScope.settled history test
  have close := (NativeScope.finalIff history native.nonempty).mpr native.extra
  rw [← eq] at native
  exact ⟨funded,pub,secrets,users,privacy,z,rs,replay,audit,eq,native,
    compare audit start (NativeScope.exactOf native.opening _) native.extra,
    boundaries history audit native.nonempty start close⟩

theorem atLeg {j k : Nat} {op : Ledger.Op n}
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain layout protect
      strict network p s.ledger w endStore steps ts bs ps rows)
    (audit : Audit names c s db bs rows fs rs z)
    (native : NativeScope.Settled layout (scope c) s.ledger z.ledger w endStore ts bs)
    (hit : rs[j]? = some r) (leg : (VaultReleaseCheck.payments c r)[k]? = some op) :
    let rank := VaultReleaseCheck.startAt c rs j + k
    let postings := rs.flatMap (VaultReleaseCheck.payments c)
    let g := NativeScope.track bs (scope c)
    ∃ pre post before after,
      ts = pre ++ (true,layout.event op) :: post ∧ (selected pre).length = rank ∧
      Iroha.replay (full pre) w.numeric.ledger = .ok before ∧
      (layout.event op).apply before = .ok after ∧
      Iroha.replay (full post) after = .ok endStore.numeric.ledger ∧
      Exact layout g (FundingLedger.book s.ledger (postings.take rank)) before ∧
      Exact layout g (FundingLedger.book s.ledger (postings.take (rank+1))) after := by
  have posted := VaultReleaseCheck.localIndex hit leg
  have same : bs.flatMap Batch.ops = rs.flatMap (VaultReleaseCheck.payments c) :=
    VaultReleaseCheck.principal audit
  rw [← same] at posted
  have position := NativeScope.atPosting history native.clean posted
  rw [same] at position
  exact position

open Lean in
run_elab do
  for name in #[`VaultCustody.sameAccount,
      `VaultCustody.underlying,
      `VaultCustody.share,
      `VaultCustody.total,
      `VaultCustody.solvent,
      `VaultCustody.auditedPrefix,
      `VaultCustody.compare,
      `VaultCustody.boundaries,
      `VaultCustody.accepted,
      `VaultCustody.secured,
      `VaultCustody.atLeg] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end VaultCustody

