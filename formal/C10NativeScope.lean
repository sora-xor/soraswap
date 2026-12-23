/- SPDX-License-Identifier: Apache-2.0 -/
import C10WriterChannels

/-! Check the native balances and issuance visible at each cut of the
physical journal. Only selected keys and definitions are restricted.
Movement on other keys, including independent fees, remains possible. -/
namespace NativeScope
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

structure Scope (n : Nat) where
  supplies : List Ledger.Asset
  wallets : List (Ledger.Asset × Fin n)

variable {g : Scope n} {a : Ledger.Asset} {i : Fin n} {s t : Ledger.State n}
  {l u v : Iroha.Ledger} {key : AssetKey} {e : LedgerEvent}
  {left right : List Tagged} {xs ys : List (Ledger.Op n)}

/-- This check reads only tagged events and the layout. It does not query
a possibly stale balance cache. -/
def agrees (m : Layout n) (g : Scope n) (ts : List Tagged) :=
  g.supplies.all (fun a => decide (burnedBy (m.id a) (extras ts) = 0)) &&
    g.wallets.all fun (a,i) =>
      decide (volume (paid (m.key a i)) (extras ts) = volume (received (m.key a i)) (extras ts))

def quiet (m : Layout n) (g : Scope n) (ts : List Tagged) :=
  (extras ts).all fun e =>
    g.supplies.all (fun a => decide (e.burned (m.id a) = 0)) &&
      g.wallets.all fun (a,i) => decide (paid (m.key a i) e = 0 ∧ received (m.key a i) e = 0)

structure Exact (m : Layout n) (g : Scope n) (s : Ledger.State n) (l : Iroha.Ledger) : Prop where
  definitions : ∀ a, l.spec (m.id a) = m.visible a (s.policy a)
  supply : ∀ a ∈ g.supplies, l.supply (m.id a) = s.supply a
  balance : ∀ a i, (a,i) ∈ g.wallets → l.amount (m.key a i) = s.balance a i

theorem exactOf (ok : Matches layout s l) (g : Scope n) : Exact layout g s l :=
  ⟨ok.spec,fun a _ => ok.supply a,fun a i _ => ok.balances a i⟩

def Allowed (ts : List Tagged) := ∀ e ∈ extras ts, NativeAuxiliary.Allowed e

theorem measures (done : Iroha.replay (full ts) l = .ok v) (ok : Allowed ts) (k : AssetKey) :
    auxiliary debit k l ts = volume (paid k) (extras ts) ∧
    auxiliary credit k l ts = volume (received k) (extras ts) := by
  induction ts generalizing l with
  | nil => exact ⟨rfl,rfl⟩
  | cons pair ts ih =>
    obtain ⟨b,e⟩ := pair
    obtain ⟨mid,first,rest⟩ := Iroha.replay_cons_ok (e := e) done
    cases b
    · have allowed := ok e List.mem_cons_self
      have pay : debit l k e = paid k e := by cases e <;> first | rfl | contradiction
      have get : credit l k e = received k e := by cases e <;> first | rfl | contradiction
      obtain ⟨outgoing,incoming⟩ := ih rest (fun x h => ok x (.tail _ h))
      have ex : extras ((false,e) :: ts) = e :: extras ts := rfl
      simp only [ex,auxiliary,first,Bool.false_eq_true,↓reduceIte,outgoing,incoming,pay,get]
      exact ⟨rfl,rfl⟩
    · have ex : extras ((true,e) :: ts) = extras ts := rfl
      simp only [ex,auxiliary,first,↓reduceIte,Nat.zero_add]
      exact ih rest ok

theorem endpoints (done : Closing layout w endStore ts t) (ok : Allowed ts) :
    agrees layout g ts = true ↔ Exact layout g t endStore.numeric.ledger := by
  simp only [agrees,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Prod.forall]
  constructor
  · rintro ⟨supply,wallets⟩
    refine ⟨done.definitions,fun a mem => ?_,fun a i mem => ?_⟩
    · simpa only [supply a mem,Nat.add_zero] using done.supply a
    · have cash := done.wallets a i
      obtain ⟨outgo,income⟩ := measures done.physical.replay ok (layout.key a i)
      rw [outgo,income,wallets a i mem] at cash
      exact Nat.add_right_cancel cash
  · intro exactState
    refine ⟨fun a mem => ?_,fun a i mem => ?_⟩
    · have mint := done.supply a
      rw [exactState.supply a mem] at mint
      omega
    · have cash := done.wallets a i
      obtain ⟨outgo,income⟩ := measures done.physical.replay ok (layout.key a i)
      rw [outgo,income,exactState.balance a i mem] at cash
      exact Nat.add_left_cancel cash


theorem quietIff :
    quiet layout g ts = true ↔
    ∀ e ∈ extras ts, (∀ a ∈ g.supplies, e.burned (layout.id a) = 0) ∧
      (∀ a i, (a,i) ∈ g.wallets →
        paid (layout.key a i) e = 0 ∧ received (layout.key a i) e = 0) := by
  simp only [quiet,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,Prod.forall]

theorem nonePaid (clean : quiet layout g ts = true) :
    (∀ a ∈ g.supplies, burnedBy (layout.id a) (extras ts) = 0) ∧
    ∀ a i, (a,i) ∈ g.wallets →
      volume (paid (layout.key a i)) (extras ts) = 0 ∧
      volume (received (layout.key a i)) (extras ts) = 0 := by
  have zs : ∀ f : LedgerEvent → Nat, (∀ e ∈ extras ts, f e = 0) → volume f (extras ts) = 0 := by
    intro f vanishes
    have empty : (extras ts).map f = (extras ts).map (fun _ => 0) :=
      List.map_congr_left vanishes
    rw [volume,empty]
    generalize extras ts = items
    induction items <;> simp_all only [List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,Nat.zero_add]
  have none := quietIff.mp clean
  exact ⟨fun a ha => zs (·.burned (layout.id a)) (fun e hit => (none e hit).1 a ha),
    fun a i hi => ⟨zs _ (fun e hit => ((none e hit).2 a i hi).1),
      zs _ (fun e hit => ((none e hit).2 a i hi).2)⟩⟩

theorem balanced (clean : quiet layout g ts = true) : agrees layout g ts = true := by
  obtain ⟨burns,moves⟩ := nonePaid clean
  simp only [agrees,Bool.and_eq_true,List.all_eq_true,Prod.forall,decide_eq_true_eq]
  exact ⟨burns,fun a i hi => (moves a i hi).1.trans (moves a i hi).2.symm⟩

theorem cutQuiet (cut : ts = left ++ right) (clean : quiet layout g ts = true) :
    quiet layout g left = true ∧ quiet layout g right = true := by
  subst ts
  simpa only [quiet,extras,List.filter_append,List.map_append,List.all_append,Bool.and_eq_true]
    using clean

theorem untouched (clean : quiet layout g ts = true) (ready : Reconciled l ts v)
    (allowed : Allowed ts) (hit : (a,i) ∈ g.wallets) :
    NativeC10Debits.outgoing (layout.key a i) l (full ts) =
      (selected ts).filter (fun e => decide (0 < paid (layout.key a i) e)) ∧
    Native.total debit (layout.key a i) l (full ts) = volume (paid (layout.key a i)) (selected ts) ∧
    Native.total credit (layout.key a i) l (full ts) = volume (received (layout.key a i)) (selected ts) := by
  have aux := measures ready.replayed allowed (layout.key a i)
  have zero := (nonePaid clean).2 _ _ hit
  have noOut := aux.1.trans zero.1
  have noIn := aux.2.trans zero.2
  exact ⟨NativeC10Debits.ordered ready.replayed ready.kind noOut,
    by rw [ready.debits,noOut,Nat.add_zero],by rw [ready.credits,noIn,Nat.add_zero]⟩


/-- The authorizations may change at the batch boundaries. The original
linked receipts already establish them. This second run retains the
ledger rules and state updates for taking arbitrary operation prefixes. -/
def replayLedger (s : Ledger.State n) (xs : List (Ledger.Op n)) :=
  Ledger.run (fun _ _ => true) s xs

theorem sequential :
    replayLedger s (xs ++ ys) = some t ↔
    ∃ mid, replayLedger s xs = some mid ∧ replayLedger mid ys = some t := by
  induction xs generalizing s with
  | nil => simp [replayLedger,Ledger.run]
  | cons a xs ih =>
    simp only [replayLedger,List.cons_append,Ledger.run,Option.bind_eq_some_iff] at ih ⊢
    constructor
    · rintro ⟨u,ok,pass⟩
      obtain ⟨mid,lhs,rhs⟩ := (ih (s := u)).mp pass
      exact ⟨mid,⟨u,ok,lhs⟩,rhs⟩
    · rintro ⟨mid,⟨u,ok,lhs⟩,rhs⟩
      exact ⟨u,ok,(ih (s := u)).mpr ⟨mid,lhs,rhs⟩⟩

theorem replayed {auth : Ledger.Admit n} (run : Ledger.run auth s xs = some t) :
    replayLedger s xs = some t := by
  induction xs generalizing s with
  | nil => cases run; rfl
  | cons a xs ih =>
    obtain ⟨u,ok,rest⟩ := Option.bind_eq_some_iff.mp run
    apply Option.bind_eq_some_iff.mpr
    refine ⟨u,?_,ih rest⟩
    simp [Ledger.step] at ok ⊢
    exact ⟨ok.1.2,ok.2⟩

theorem again (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
    layout protect strict network p s w endStore steps ts bs ps rows) :
    replayLedger s (bs.flatMap Batch.ops) = some (ledger s steps) := by
  induction history with
  | nil => rfl
  | cons record _ _ _ _ ih =>
    rw [SharedSeries.ledger_append,List.flatMap_cons,sequential]
    exact ⟨_,replayed record.receipt.browser.executed,ih⟩

theorem measured (opening : Matches layout s l) (done : Reconciled l ts v) (ok : Allowed ts)
    (order : selected ts = xs.map layout.event) (run : replayLedger s xs = some t)
    (clean : quiet layout g ts = true) : Exact layout g t v := by
  have fullState := NativeC10Conservation.physical done ok
  obtain ⟨burns,none⟩ := nonePaid clean
  constructor
  · intro a
    rw [fullState.definitions,order,opening.spec,NativeC10Settlement.appSpec run]
  · intro a hit
    have change := fullState.supply (layout.id a)
    rw [fullState.destroyed,burns a hit,order,opening.supply,Nat.add_zero] at change
    exact Nat.add_right_cancel
      (change.trans (NativeC10Settlement.principalTotals run layout a).2.symm)
  · intro a i hit
    have change := fullState.wallets (layout.key a i)
    obtain ⟨charge,gain⟩ := measures fullState.replay ok (layout.key a i)
    rw [charge,gain,(none a i hit).1,(none a i hit).2,Nat.add_zero,Nat.add_zero,
      order,opening.balances] at change
    exact Nat.add_right_cancel
      (change.trans ((NativeC10Settlement.principalTotals run layout a).1 i).symm)


structure Slice (m : Layout n) (g : Scope n) (s t : Ledger.State n)
    (l v u : Iroha.Ledger) (pre post : List Tagged) (xs : List (Ledger.Op n)) : Prop where
  first : Reconciled l pre u
  rest : Reconciled u post v
  count : (selected pre).length ≤ xs.length
  events : selected pre = (xs.take (selected pre).length).map m.event
  before : replayLedger s (xs.take (selected pre).length) =
    some (FundingLedger.book s (xs.take (selected pre).length))
  after : replayLedger (FundingLedger.book s (xs.take (selected pre).length))
    (xs.drop (selected pre).length) = some t
  balances : Exact m g (FundingLedger.book s (xs.take (selected pre).length)) u

theorem sliced (opening : Matches layout s l) (done : Reconciled l ts v)
    (ok : Allowed ts) (order : selected ts = xs.map layout.event)
    (run : replayLedger s xs = some t) (clean : quiet layout g ts = true)
    (cut : ts = left ++ right) :
    ∃ u, Slice layout g s t l v u left right xs := by
  obtain ⟨u,first,rest,_⟩ := NativePosting.cut done cut
  have valid : Allowed left := by
    intro x mem
    apply ok
    rw [cut,extras,List.filter_append,List.map_append]
    exact List.mem_append_left _ mem
  have eq := order
  rw [cut,NativePosting.selected_append] at eq
  have length := congrArg List.length eq
  rw [List.length_append,List.length_map] at length
  have split := congrArg (List.take (selected left).length) eq
  rw [List.take_left,← List.map_take] at split
  have all := run
  rw [← List.take_append_drop (selected left).length xs,sequential] at all
  obtain ⟨mid,seen,later⟩ := all
  have balance := measured opening first valid split seen (cutQuiet cut clean).1
  have exactMid := (FundingJournal.executed seen).closed
  rw [exactMid] at seen later balance
  exact ⟨u,first,rest,by omega,split,seen,later,balance⟩

/-- No receipt boundary is required. An event cut can be inside a handler. -/
theorem everyCut
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
      layout protect strict network p s w endStore steps ts bs ps rows) (used : bs ≠ [])
    (clean : quiet layout g ts = true) (cut : ts = left ++ right) :
    ∃ u, Slice layout g s (ledger s steps) w.numeric.ledger endStore.numeric.ledger
      u left right (bs.flatMap Batch.ops) := by
  have span := (NativeC10WriterHistory.paired history).1
  have rep := NativeC10Series.replayed (NativeC10History.series span)
  exact sliced (NativeC10Conservation.opening span used) rep.accounting
    (NativeC10Conservation.extra span) rep.ordered (again history) clean cut

theorem finalIff (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
    layout protect strict network p s w endStore steps ts bs ps rows) (used : bs ≠ []) :
    agrees layout g ts = true ↔ Exact layout g (ledger s steps) endStore.numeric.ledger := by
  have span := (NativeC10WriterHistory.paired history).1
  exact endpoints (NativeC10Conservation.closing span used) (NativeC10Conservation.extra span)


def touched (op : Ledger.Op n) : List (Ledger.Asset × Fin n) :=
  match op.action with
  | .burn src _ => [(op.asset,src)]
  | .mint dst _ => [(op.asset,dst)]
  | .transfer src dst _ => [(op.asset,src),(op.asset,dst)]
  | .registerOnce => []

def track (bs : List (Batch n)) (extra : Scope n := ⟨[],[]⟩) : Scope n :=
  let ops := bs.flatMap Batch.ops
  ⟨ops.map Ledger.Op.asset ++ extra.supplies,ops.flatMap touched ++ extra.wallets⟩

def complete (assets : List Ledger.Asset) : Scope n :=
  ⟨assets,assets.flatMap fun coin => (List.finRange n).map (coin,·)⟩

theorem allWallets {assets : List Ledger.Asset} (hit : a ∈ assets) (i : Fin n) :
    (a,i) ∈ (complete assets).wallets :=
  List.mem_flatMap.mpr ⟨a,hit,List.mem_map_of_mem (List.mem_finRange i)⟩

theorem included {op : Ledger.Op n} (hit : op ∈ bs.flatMap Batch.ops) (g : Scope n) :
    op.asset ∈ (track bs g).supplies ∧
    ∀ i, (0 < Ledger.debit i op.action ∨ 0 < Ledger.credit i op.action) →
      (op.asset,i) ∈ (track bs g).wallets := by
  refine ⟨List.mem_append_left _ (List.mem_map_of_mem hit),fun i pay =>
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨op,hit,?_⟩)⟩
  cases h : op.action <;> simp [h,Ledger.debit,Ledger.credit,touched] at pay ⊢
  all_goals grind

/-- A principal position in a receipt has a physical position with the
same selected rank. Ancillary movements may change the raw offset. -/
theorem atPosting {j : Nat} {op : Ledger.Op n}
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
      layout protect strict network p s w endStore steps ts bs ps rows)
    (clean : quiet layout g ts = true) (hit : (bs.flatMap Batch.ops)[j]? = some op) :
    ∃ pre post before after,
      ts = pre ++ (true,layout.event op) :: post ∧ (selected pre).length = j ∧
      Iroha.replay (full pre) w.numeric.ledger = .ok before ∧
      (layout.event op).apply before = .ok after ∧
      Iroha.replay (full post) after = .ok endStore.numeric.ledger ∧
      Exact layout g (FundingLedger.book s ((bs.flatMap Batch.ops).take j)) before ∧
      Exact layout g (FundingLedger.book s ((bs.flatMap Batch.ops).take (j+1))) after := by
  have used : bs ≠ [] := by intro nil; simp [nil] at hit
  have span := (NativeC10WriterHistory.paired history).1
  have hist := NativeC10Series.replayed (NativeC10History.series span)
  have atEvent : (selected ts)[j]? = some (layout.event op) := by
    rw [hist.ordered,NativeC10Series.entries,List.getElem?_map,hit]; rfl
  obtain ⟨lt,get⟩ := List.getElem?_eq_some_iff.mp atEvent
  have split := List.take_append_drop j (selected ts)
  rw [List.drop_eq_getElem_cons lt,get] at split
  obtain ⟨pre,post,cut,same,_⟩ := NativeC10Deposit.locate split.symm
  have rank : (selected pre).length = j := by
    rw [same,List.length_take,Nat.min_eq_left (Nat.le_of_lt lt)]
  obtain ⟨before,first⟩ := everyCut history used clean cut
  have cut' : ts = (pre ++ [(true,layout.event op)]) ++ post := by rw [cut,List.append_assoc]; rfl
  obtain ⟨after,last⟩ := everyCut history used clean cut'
  have rank' : (selected (pre ++ [(true,layout.event op)])).length = j+1 := by
    rw [NativePosting.selected_append,List.length_append,rank]; rfl
  have pass := last.first.replayed
  rw [NativePosting.full_append,Iroha.replay_append,first.first.replayed] at pass
  obtain ⟨u,step,stop⟩ := Iroha.replay_cons_ok (e := layout.event op) (es := []) pass
  cases stop
  refine ⟨pre,post,before,after,cut,rank,first.first.replayed,step,last.rest.replayed,?_,?_⟩
  · simpa only [rank] using first.balances
  · simpa only [rank'] using last.balances


/-- Check every principal supply and participant, plus the requested
collateral, even for assets or accounts idle in these receipts. -/
def check (layout : Layout n) (bs : List (Batch n)) (ts : List Tagged) (extra : Scope n) :=
  !bs.isEmpty && quiet layout (track bs extra) ts

structure Settled (m : Layout n) (g : Scope n) (s t : Ledger.State n) (w v : Store)
    (ts : List Tagged) (bs : List (Batch n)) : Prop where
  nonempty : bs ≠ []
  opening : Matches m s w.numeric.ledger
  final : Exact m (track bs g) t v.numeric.ledger
  clean : quiet m (track bs g) ts = true
  replay : Reconciled w.numeric.ledger ts v.numeric.ledger
  allowed : Allowed ts
  ordered : selected ts = (bs.flatMap Batch.ops).map m.event
  cuts : ∀ pre post, ts = pre ++ post →
    ∃ mid, Slice m (track bs g) s t w.numeric.ledger v.numeric.ledger mid pre post
      (bs.flatMap Batch.ops)

theorem settled
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
      layout protect strict network p s w endStore steps ts bs ps rows)
    (pass : check layout bs ts g = true) :
    Settled layout g s (ledger s steps) w endStore ts bs := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at pass
  have span := (NativeC10WriterHistory.paired history).1
  have actual := NativeC10Series.replayed (NativeC10History.series span)
  exact ⟨pass.1,NativeC10Conservation.opening span pass.1,
    (finalIff history pass.1).mp (balanced pass.2),pass.2,actual.accounting,
    NativeC10Conservation.extra span,actual.ordered,fun _ _ cut => everyCut history pass.1 pass.2 cut⟩

theorem Settled.extra (h : Settled layout g s t w endStore ts bs) :
    Exact layout g t endStore.numeric.ledger :=
  ⟨h.final.definitions,fun a hit => h.final.supply a (List.mem_append_right _ hit),
   fun a i hit => h.final.balance a i (List.mem_append_right _ hit)⟩

theorem refused (hit : e ∈ extras ts)
    (bad : (∃ a ∈ (track bs g).supplies, 0 < e.burned (layout.id a)) ∨
      (∃ a i, (a,i) ∈ (track bs g).wallets ∧
        (0 < paid (layout.key a i) e ∨ 0 < received (layout.key a i) e))) :
    check layout bs ts g = false := by
  cases ok : check layout bs ts g with
  | false => rfl
  | true =>
    have safe := quietIff.mp (Bool.and_eq_true_iff.mp ok).2 e hit
    rcases bad with ⟨a,mem,pos⟩|⟨a,i,mem,pos⟩
    · exact (Nat.ne_of_gt pos (safe.1 a mem)).elim
    · obtain ⟨noPay,noGet⟩ := safe.2 a i mem
      omega

def release (enc : Encoding) (s : Ledger.State n) (steps : List (Step p n))
    (forms : Codecs) (secrets : Credentials) (idle : List Nat) (texts : List String)
    (ps : List Packet) (rows : List Row) (order : List (Option Channel))
    (layout : Layout n) (bs : List (Batch n)) (ts : List Tagged) (extra : Scope n) :=
  (WriterCredentials.release enc s steps forms secrets idle texts ps rows order).filter
    fun _ => check layout bs ts extra

theorem secured
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
      layout protect strict network p s w endStore steps ts bs ps rows)
    (ok : release enc s steps forms secrets idle texts ps rows order layout bs ts g = some raw) :
    NativeC10Funding.Audited compiled registryCodes bundle targetCalls signingBytes enc chain layout
      protect strict network p s w endStore steps ts bs ps forms secrets ∧
    Published chain bs rows raw ∧
    (∀ out ∈ WriterCredentials.outputs raw ps order,
      WriterCredentials.Confidential p (events steps) forms secrets idle texts rows out) ∧
    Settled layout g s (ledger s steps) w endStore ts bs := by
  obtain ⟨auth,pass⟩ := Option.filter_eq_some_iff.mp ok
  obtain ⟨funded,pub,_⟩ := WriterCredentials.audited history auth
  exact ⟨funded,pub,fun _ h => WriterCredentials.confidential history auth h,settled history pass⟩

open Lean in
run_elab do
  for name in #[`NativeScope.exactOf,
      `NativeScope.measures,
      `NativeScope.endpoints,
      `NativeScope.quietIff,
      `NativeScope.nonePaid,
      `NativeScope.balanced,
      `NativeScope.cutQuiet,
      `NativeScope.untouched,
      `NativeScope.sequential,
      `NativeScope.replayed,
      `NativeScope.again,
      `NativeScope.measured,
      `NativeScope.sliced,
      `NativeScope.everyCut,
      `NativeScope.finalIff,
      `NativeScope.allWallets,
      `NativeScope.included,
      `NativeScope.atPosting,
      `NativeScope.settled,
      `NativeScope.Settled.extra,
      `NativeScope.refused,
      `NativeScope.secured] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end NativeScope

