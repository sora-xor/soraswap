/- SPDX-License-Identifier: Apache-2.0 -/
import NativeSeries
import NativeSeriesOrigin

/-!
End-to-end composition for authenticated intervals. Recover the ledger,
account for the single shared allowance and lift each local position and
browser authorization to the combined physical trace.
-/
namespace SoraSwap.NativeSeriesProof
open NativeSeries (Settings Scope Packet Block Ready Runs audit review approved packets steps requests)
open NativeInput (Notice)
open NativeCompact (Record reconstruct inspect)
open NativeScale (Layout)
open NativeDirect (Row segments)
open NativeEffects (trace)
open NativeSlice (rows)
open NativeProgram (Store Call)
open NativeRestart (Chain)
open NativePhysicalTrace (relevant)
open NativeDisclosure (verifier)
open NativeWallet (paid volume)
open AssetPath (Rule)
open AssetAccess (Entry)
open SignerTimeline (Population)
open SignerAudit (inputs)
open MultiSigner (invocations ledger Step)
open SharedSeries (Signed Funded Protected Limited ledger_append journal_append)
open Iroha (LedgerEvent)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {d : Settings n}
  {s : Ledger.State n} {w u z : Store} {b : Block p n} {bs : List (Block p n)}
  {o : Record} {os : List Record}

def approvals (s : Ledger.State n) (b : Block p n) :=
  NativeIntentFocus.select (NativeInput.capture s (inputs b.steps)) b.scope.approvals

def expected (m : Layout n) (s : Ledger.State n) (xs : List (Step p n)) :=
  NativeScale.events m (AssetHistory.journal s (invocations xs))

def chosen (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (s : Ledger.State n) (w : Store) (b : Block p n)
    (pre : List LedgerEvent) (e : LedgerEvent) (post : List LedgerEvent) :=
  let c := b.scope
  NativePhysical.Located w b.calls b.rows b.closing pre e post ∧
  NativeIntent.Linked entries table AssetSignatures.all c.network c.users c.resolve (approvals s b)
    s b.steps d.chain d.encoding d.protect d.layout pre e post ∧
  NativeReview.Position table fs c.network c.users c.resolve c.word c.window.venue c.window.basket
    (approvals s b) s b.steps d.layout pre e post

structure Interval (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (s : Ledger.State n) (w : Store) (b : Block p n) (o : Record) : Prop where
  closing : NativeScale.Matches d.layout (ledger s b.steps) b.closing.numeric.ledger
  safe : LedgerScale.Safe d.layout.scale (ledger s b.steps)
  mapped : AssetTrace.Mapped entries (invocations b.steps)
  execution : Chain w b.calls b.rows b.closing
  product : NativeContinuity.Continuous
    ⟨b.scope.network,b.scope.users,b.scope.resolve,approvals s b⟩ b.scope.window s b.steps
  valid : inspect table o = true
  shape : rows o.groups = segments b.rows
  recover : reconstruct w.numeric.ledger o = .ok b.closing.numeric.ledger
  signed : Signed s b.steps
  funded : Funded s b.steps d.wallet b.scope.requests
  order : (trace (segments b.rows)).filter relevant = expected d.layout s b.steps
  every : ∀ pre e post, trace (segments b.rows) = pre ++ e :: post → relevant e = true →
    chosen entries table fs d s w b pre e post

theorem closing (cert : AssetPath.Certified entries table) (storage : NativeStorage.Checked entries)
    (start : Ready d s w b) (initial : NativeScale.Matches d.layout s w.numeric.ledger)
    (safe : LedgerScale.Safe d.layout.scale s)
    (pass : approved table fs (verifier p) d b.scope (b.internal table s) (b.receipt d s w) o) :
    NativeScale.Matches d.layout (ledger s b.steps) b.closing.numeric.ledger ∧
    AssetTrace.Mapped entries (invocations b.steps) := by
  have accepted := pass.2
  unfold NativeShared.constrained NativeShared.audit NativeContinuity.audit NativeReview.audit at accepted
  dsimp only at accepted
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  have made := (NativeSwapIntent.accepted.mp accepted).2
  have result := (NativeCompact.accepted.mp made).1
  obtain ⟨paths,ok⟩ := (NativePath.equivalent (w := w)).mp result
  have mapped := cert.mapped paths
  obtain ⟨_,_,_,exactPaid,_⟩ := storage b.scope.users s b.steps _ d.chain d.encoding d.protect
    d.layout w b.calls b.rows b.closing mapped initial safe start.budget start.execution ok
  exact ⟨exactPaid.closing,mapped⟩

theorem interval (shared : NativeShared.Checked entries table fs)
    (compact : NativeCompact.Checked entries table)
    (cert : AssetPath.Certified entries table) (storage : NativeStorage.Checked entries)
    (initial : NativeScale.Matches d.layout s w.numeric.ledger) (safe : LedgerScale.Safe d.layout.scale s)
    (directory : SharedSafety.Coherent (MultiSigner.events b.steps))
    (codec : ∀ k, p.fields k = BodyCodec.decode) (start : Ready d s w b)
    (made : review table fs d (b.packet table d s w) = some o) :
    Interval entries table fs d s w b o := by
  have result := (NativeSeries.review_iff (cfg := verifier p) codec).mp made
  obtain ⟨last,mapped⟩ := closing cert storage start initial safe result
  obtain ⟨checked,pass⟩ := result
  obtain ⟨product,valid,shape,recover,_,_,each⟩ :=
    shared b.scope.network b.scope.users b.scope.resolve b.scope.word b.scope.window
      b.scope.approvals s b.steps d.chain d.encoding d.protect d.layout w b.calls b.rows
      b.closing o [d.policy b.scope.requests] start.initial directory codec initial
      safe start.budget start.execution pass
  have order := NativeSharedOrder.order compact initial safe start.budget start.execution pass
  rw [shape] at order each
  unfold NativeShared.constrained at pass
  split at pass
  case isFalse => contradiction
  rename_i limits
  have permit := (Bool.and_eq_true_iff.mp (NativeShared.accepted pass)).2
  refine ⟨last,(ScaleHistory.history safe start.budget).1,mapped,start.execution,product,valid,shape,recover,SharedSeries.signed_at permit,
    ⟨?_,?_⟩,order,?_⟩
  · intro row member pos
    exact NativeSharedWallet.selected_charge (x := b.receipt d s w) permit checked member pos
  · have le := List.all_eq_true.mp limits _ List.mem_cons_self
    apply SharedBudget.within permit
    apply SharedBudget.funded le
    intro k q ops allowed
    rw [NativeShared.permit,NativeDisclosure.restriction] at allowed
    exact (NativeOwnerRules.restrict_iff.mp allowed).1
  · intro pre e post whereAt kept
    obtain ⟨physical,link,position,_⟩ := each _ _ _ whereAt kept
    exact ⟨physical,link,position⟩

inductive Certified (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) : Ledger.State n → Store → List (Block p n) → Store → List Record → Prop where
  | nil (s w : _) : Certified entries table fs d s w [] w []
  | cons {s w b bs z o os : _} (one : Interval entries table fs d s w b o)
      (tail : Certified entries table fs d (ledger s b.steps) b.closing bs z os) :
      Certified entries table fs d s w (b :: bs) z (o :: os)

theorem certified (shared : NativeShared.Checked entries table fs)
    (compact : NativeCompact.Checked entries table)
    (cert : AssetPath.Certified entries table) (storage : NativeStorage.Checked entries)
    (initial : NativeScale.Matches d.layout s w.numeric.ledger) (safe : LedgerScale.Safe d.layout.scale s)
    (directory : SharedSafety.Coherent (MultiSigner.events (NativeSeries.steps bs)))
    (codec : ∀ k, p.fields k = BodyCodec.decode) (exec : Runs d s w bs z)
    (made : (packets table d s w bs).mapM (review table fs d) = some os) :
    Certified entries table fs d s w bs z os := by
  induction exec generalizing os with
  | nil =>
    cases made
    exact .nil _ _
  | @cons s w b bs z one tail ih =>
    have both : MultiSigner.events (steps (b :: bs)) =
        MultiSigner.events b.steps ++ MultiSigner.events (steps bs) := by
      simp [steps,MultiSigner.events]
    rw [both] at directory
    rw [packets,List.mapM_cons] at made
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at made
    obtain ⟨o,pass,rest,ok,rfl⟩ := made
    have first := interval shared compact cert storage initial safe
      (directory.restrict (List.subset_append_left ..)) codec one pass
    exact .cons first (ih first.closing first.safe
      (directory.restrict (List.subset_append_right ..)) ok)

def calls (bs : List (Block p n)) := bs.flatMap Block.calls
def postings (bs : List (Block p n)) := bs.flatMap Block.rows
def physical (bs : List (Block p n)) := trace (segments (postings bs))
def records (os : List Record) := os.flatMap fun o => rows o.groups

def recover (l : Iroha.Ledger) : List Record → Except Iroha.Err Iroha.Ledger
  | [] => .ok l
  | o :: os => (reconstruct l o).bind fun u => recover u os

theorem chain_append {cs ts : List Call} {rs ss : List Row}
    (one : Chain w cs rs u) (tail : Chain u ts ss z) :
    Chain w (cs ++ ts) (rs ++ ss) z := by
  induction one with
  | empty => exact tail
  | cons h _ ih => exact .cons h (ih tail)
  | boundary _ ih => exact .boundary (ih tail)

theorem expected_append (m : Layout n) (s : Ledger.State n) (a b : List (Step p n)) :
    expected m s (a ++ b) = expected m s a ++ expected m (ledger s a) b := by
  simp only [expected,journal_append,NativeScale.events,List.map_append]

theorem trace_cons (b : Block p n) (bs : List (Block p n)) :
    physical (b :: bs) = trace (segments b.rows) ++ physical bs := by
  simp only [physical,postings,List.flatMap_cons,segments,List.map_append,trace,List.flatMap_append]

structure Joined (d : Settings n) (s : Ledger.State n) (w : Store) (bs : List (Block p n))
    (z : Store) (os : List Record) : Prop where
  native : Chain w (calls bs) (postings bs) z
  shape : records os = segments (postings bs)
  closing : recover w.numeric.ledger os = .ok z.numeric.ledger
  order : (physical bs).filter relevant = expected d.layout s (steps bs)
  signed : Signed s (steps bs)
  funded : Funded s (steps bs) d.wallet (requests bs)

theorem joined (ok : Certified entries table fs d s w bs z os) : Joined d s w bs z os := by
  induction ok with
  | nil =>
    refine ⟨.empty _,rfl,rfl,rfl,?_,⟨?_,?_⟩⟩
    · intro l x r _ loc
      simp [steps] at loc
    · intro row mem
      contradiction
    · intro row mem
      contradiction
  | @cons s w b bs z o os one _ ih =>
    refine ⟨chain_append one.execution ih.native,?_,?_,?_,one.signed.append ih.signed,
      one.funded.append ih.funded⟩
    · change rows o.groups ++ records os = segments (b.rows ++ postings bs)
      simp only [one.shape,ih.shape,segments,List.map_append]
    · rw [recover,one.recover]
      exact ih.closing
    · change _ = expected _ _ (b.steps ++ steps bs)
      rw [trace_cons,List.filter_append,one.order,ih.order,expected_append]

/-- Split at an interval occurrence, even if some interval outputs
    coincide or contain no principal events at all. -/
theorem cut {left right : List (Block p n)}
    (ok : Certified entries table fs d s w bs z os) (whereAt : bs = left ++ b :: right) :
    ∃ u front o back, os = front ++ o :: back ∧
      Certified entries table fs d s w left u front ∧
      Interval entries table fs d (ledger s (steps left)) u b o ∧
      Certified entries table fs d (ledger (ledger s (steps left)) b.steps) b.closing right z back := by
  induction left generalizing s w bs os with
  | nil =>
    subst bs
    cases ok with
    | cons one tail => exact ⟨_,[],_,_,rfl,.nil _ _,one,tail⟩
  | cons a left ih =>
    subst bs
    cases ok with
    | @cons _ _ _ _ _ val _ one tail =>
      obtain ⟨u,front,o,back,rfl,early,item,later⟩ := ih tail rfl
      refine ⟨u,val :: front,o,back,rfl,.cons one early,?_⟩
      rw [show steps (a :: left) = a.steps ++ steps left from rfl,ledger_append]
      exact ⟨item,later⟩

theorem position {pre post : List LedgerEvent} {e : LedgerEvent}
    (loc : physical bs = pre ++ e :: post) :
    ∃ left b right first last,
      bs = left ++ b :: right ∧ trace (segments b.rows) = first ++ e :: last ∧
      pre = physical left ++ first ∧ post = last ++ physical right := by
  induction bs generalizing pre with
  | nil => simp [physical,segments,postings,trace] at loc
  | cons a bs ih =>
    rw [trace_cons] at loc
    rcases List.append_eq_append_iff.mp loc with ⟨more,before,after⟩ | ⟨rest,batch,after⟩
    · obtain ⟨left,b,right,first,last,rfl,here,prior,later⟩ := ih after
      refine ⟨a :: left,b,right,first,last,rfl,here,?_,later⟩
      rw [before,prior,trace_cons,List.append_assoc]
    · cases rest with
      | nil =>
        rw [List.append_nil] at batch
        rw [List.nil_append] at after
        obtain ⟨left,b,right,first,last,rfl,here,prior,later⟩ := ih (pre := []) after.symm
        refine ⟨a :: left,b,right,first,last,rfl,here,?_,later⟩
        rw [trace_cons,List.append_assoc,← prior,List.append_nil,batch]
      | cons x more =>
        rw [List.cons_append,List.cons.injEq] at after
        obtain ⟨rfl,rfl⟩ := after
        exact ⟨[],a,bs,pre,more,rfl,batch,rfl,rfl⟩

theorem located {pre post : List LedgerEvent} {e : LedgerEvent} {left right : List (Block p n)}
    (before : Chain w (calls left) (postings left) u)
    (here : NativePhysical.Located u b.calls b.rows b.closing pre e post)
    (after : Chain b.closing (calls right) (postings right) z) :
    NativePhysical.Located w (calls (left ++ b :: right)) (postings (left ++ b :: right)) z
      (physical left ++ pre) e (post ++ physical right) := by
  obtain ⟨l,r,h,a,c,j,x,y,batch,cmds,early,op,later,prior,exactEvent,rest⟩ := here
  refine ⟨postings left ++ l,r,h ++ postings right,calls left ++ a,c,j ++ calls right,
    x,y,?_,?_,chain_append before early,op,chain_append later after,?_,exactEvent,?_⟩
  · simp only [postings,List.flatMap_append,List.flatMap_cons,batch,List.append_assoc,List.cons_append]
  · simp only [calls,List.flatMap_append,List.flatMap_cons,cmds,List.append_assoc,List.cons_append]
  · simp only [physical,prior,segments,List.map_append,trace,List.flatMap_append,List.append_assoc]
  · simp only [physical,rest,segments,List.map_append,trace,List.flatMap_append,List.append_assoc]

def Origin (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (s : Ledger.State n) (w : Store) (bs : List (Block p n)) (z : Store)
    (pre : List LedgerEvent) (e : LedgerEvent) (post : List LedgerEvent) :=
  NativePhysical.Located w (calls bs) (postings bs) z pre e post ∧
  ∃ left b right first last u,
    bs = left ++ b :: right ∧
    pre = physical left ++ first ∧ post = last ++ physical right ∧
    trace (segments b.rows) = first ++ e :: last ∧
    Chain w (calls left) (postings left) u ∧
    chosen entries table fs d (ledger s (steps left)) u b first e last ∧
    NativeShared.Covered b.scope.network b.scope.users b.scope.resolve
      (approvals (ledger s (steps left)) b) s (steps bs)
      d.chain d.encoding d.protect d.layout pre e post

theorem origin {pre post : List LedgerEvent} {e : LedgerEvent}
    (ok : Certified entries table fs d s w bs z os)
    (codec : ∀ k, p.fields k = BodyCodec.decode) (protectedKeys : Protected s (steps bs))
    (loc : trace (records os) = pre ++ e :: post) (keep : relevant e = true) :
    Origin entries table fs d s w bs z pre e post := by
  rw [(joined ok).shape] at loc
  obtain ⟨left,b,right,first,last,same,here,rfl,rfl⟩ := position loc
  obtain ⟨u,front,o,back,_,early,one,later⟩ := cut ok same
  have atEvent := one.every _ _ _ here keep
  have before := joined early
  have after := joined later
  subst bs
  refine ⟨located before.native atEvent.1 after.native,left,b,right,first,last,u,
    rfl,rfl,rfl,here,before.native,atEvent,?_⟩
  have stepOrder : steps (left ++ b :: right) = steps left ++ b.steps ++ steps right := by
    simp only [steps,List.flatMap_append,List.flatMap_cons,List.append_assoc]
  rw [stepOrder] at protectedKeys ⊢
  exact NativeSeriesOrigin.lift atEvent.2.1 codec protectedKeys before.order after.order

/-- One protected asset balance, in the same atomic units in every
    interval. A physical cut can include part of a single invocation. -/
def Physical (d : Settings n) (s : Ledger.State n) (bs : List (Block p n))
    (os : List Record) (maximum : Nat) :=
  let key := d.layout.key d.wallet.asset d.wallet.account
  let charge := paid key
  let es := trace (records os)
  let total := SharedBudget.cap (requests bs) d.wallet.amount
  volume charge es = SharedSeries.outgoing s (steps bs) d.wallet ∧
  volume charge es ≤ total ∧ total ≤ maximum ∧
  (∀ pre post, es = pre ++ post → volume charge pre ≤ total) ∧
  ∀ pre e post, es = pre ++ e :: post →
    volume charge pre + charge e ≤ total ∧ volume charge pre + charge e ≤ maximum

theorem payment {maximum : Nat}
    (settled : Joined d s w bs z os)
    (bound : Limited s (steps bs) d.wallet (requests bs))
    (limit : SharedBudget.cap (requests bs) d.wallet.amount ≤ maximum) :
    Physical d s bs os maximum := by
  let key := d.layout.key d.wallet.asset d.wallet.account
  have eq : volume (paid key) ((trace (records os)).filter relevant) =
      SharedSeries.outgoing s (steps bs) d.wallet := by
    rw [settled.shape,show trace (segments (postings bs)) = physical bs from rfl,settled.order]
    exact (NativeWallet.volumes ..).1
  have le := Nat.le_trans (Nat.le_of_eq eq) (bound (steps bs) [] (List.append_nil _).symm).2.1
  have all := (NativeSharedOrder.paid_filter key (trace (records os))).symm
  refine ⟨all.trans eq,Nat.le_trans (Nat.le_of_eq all) le,limit,?_,?_⟩
  · exact fun _ _ cutAt => Nat.le_trans (NativeSharedOrder.paid_prefix key cutAt) le
  · intro pre e post cutAt
    have through := Nat.le_trans (NativeSharedOrder.paid_cut key cutAt) le
    exact ⟨through,Nat.le_trans through limit⟩

theorem final_state (ok : Certified entries table fs d s w bs z os)
    (initial : NativeScale.Matches d.layout s w.numeric.ledger) (safe : LedgerScale.Safe d.layout.scale s) :
    NativeScale.Matches d.layout (ledger s (steps bs)) z.numeric.ledger ∧
    LedgerScale.Safe d.layout.scale (ledger s (steps bs)) ∧
    AssetTrace.Mapped entries (invocations (steps bs)) := by
  induction ok with
  | nil => exact ⟨initial,safe,fun _ h => nomatch h⟩
  | @cons s w b bs z o os one tail ih =>
    obtain ⟨last,aligned,routed⟩ := ih one.closing one.safe
    rw [show steps (b :: bs) = b.steps ++ steps bs from rfl,ledger_append]
    refine ⟨last,aligned,?_⟩
    intro x mem
    rw [show invocations (b.steps ++ steps bs) = invocations b.steps ++ invocations (steps bs)
      by simp [invocations],List.mem_append] at mem
    exact mem.elim (one.mapped _) (routed _)

open AssetHistory (total journal registrations mints)
open Ledger (debit credit issued destroyed)

def Reconciled (d : Settings n) (s : Ledger.State n) (w : Store) (bs : List (Block p n)) (z : Store) :=
  let log := journal s (invocations (steps bs))
  ∀ a, AssetHistory.Reconciled a s (ledger s (steps bs)) log ∧
    z.numeric.ledger.supply (d.layout.id a) + total a destroyed log =
      w.numeric.ledger.supply (d.layout.id a) + total a issued log ∧
    (∀ i, z.numeric.ledger.amount (d.layout.key a i) + total a (debit i) log =
      w.numeric.ledger.amount (d.layout.key a i) + total a (credit i) log) ∧
    (s.policy a ≠ .unlimited → total a registrations log ≤ 1 ∧ total a mints log ≤ 1 ∧
      (s.policy a = .closed → total a mints log = 0))

theorem reconcile (initial : NativeScale.Matches d.layout s w.numeric.ledger)
    (last : NativeScale.Matches d.layout (ledger s (steps bs)) z.numeric.ledger) :
    Reconciled d s w bs z := by
  intro a
  have flow := AssetHistory.history s (invocations (steps bs)) a
  refine ⟨flow,?_,?_,AssetHistory.once flow⟩
  · rw [last.supply,initial.supply]
    exact flow.supply
  · intro i
    rw [last.balances,initial.balances]
    exact flow.wallets i

structure Report (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (s : Ledger.State n) (w : Store) (bs : List (Block p n)) (z : Store)
    (os : List Record) (maximum : Nat) : Prop where
  intervals : Certified entries table fs d s w bs z os
  assembled : Joined d s w bs z os
  closing : NativeScale.Matches d.layout (ledger s (steps bs)) z.numeric.ledger
  safe : LedgerScale.Safe d.layout.scale (ledger s (steps bs))
  mapped : AssetTrace.Mapped entries (invocations (steps bs))
  balances : Reconciled d s w bs z
  authorized : ∀ e op, (e,op) ∈ journal s (invocations (steps bs)) →
    AssetTrace.Attributed entries e op ∧
      AssetTrace.Event s (invocations (steps bs)) (fun root line => root = e ∧ line = op)
  protectedKeys : Protected s (steps bs)
  spending : Limited s (steps bs) d.wallet (requests bs)
  payments : Physical d s bs os maximum
  every : ∀ pre e post, trace (records os) = pre ++ e :: post → relevant e = true →
    Origin entries table fs d s w bs z pre e post

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (d : Settings n) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (z : Store) (os : List Record) (maximum : Nat),
    SharedSafety.Coherent (MultiSigner.events (NativeSeries.steps bs)) → (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    Runs d s w bs z →
    audit table fs d maximum (packets table d s w bs) = some os →
    Report entries table fs d s w bs z os maximum

theorem verified (allowed : AssetAccess.approved entries) (cert : AssetPath.Certified entries table)
    (shared : NativeShared.Checked entries table fs) (compact : NativeCompact.Checked entries table)
    (storage : NativeStorage.Checked entries) : Checked entries table fs := by
  intro n p d s w bs z os maximum directory codec initial safe exec accepted
  obtain ⟨guarded,limit,reviews⟩ := NativeSeries.audit_iff.mp accepted
  have book := certified shared compact cert storage initial safe directory codec exec reviews
  have all := joined book
  obtain ⟨last,aligned,mapped⟩ := final_state book initial safe
  have secrets := SharedSeries.protected_history directory guarded all.signed
  have bound := SharedSeries.limited guarded all.funded
  exact ⟨book,all,last,aligned,mapped,reconcile initial last,
    fun _ _ hit => AssetHistory.recorded allowed mapped hit,secrets,bound,
    payment all bound limit,fun _ _ _ atEvent keep => origin book codec secrets atEvent keep⟩

end SoraSwap.NativeSeriesProof
