/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10GuestDirect
import SoraSwap.LedgerLocality

/-! Atomic reference semantics for an ordered list of live asset windows.
Only globally scoped requests enter this ledger. The admission function,
pointer readers, origin, query and prices remain explicit parameters.
The guest, host queue and ledger all have to accept before settling. -/
namespace SoraSwap.CodeC10GuestLedger
open CodeC10GuestDirect (global emitted exactQueue operations)
open CodeC10GuestQueue (Window Settings replay reads)
open CodeC10GuestTree (Principal Closed)
open CodeC10GuestJournal (windows)
open CodeC10HostQueue (Pricing change project stamp Effect)
open CodeC10HostFrame (Request)
open CodeC10Queue (Valid Catalog)
open Ledger (State Asset Op Admit Backed run debit credit issued destroyed nextPolicy)
open CodePolicy (number)
open AssetTrace (kind)

variable {n : Nat}

def total (a : Asset) (value : Ledger.Action n → Nat) (ops : List (Op n)) :=
  (ops.map (fun o => if o.asset = a then value o.action else 0)).sum

def policy (a : Asset) (p : Ledger.Policy) (ops : List (Op n)) :=
  ops.foldl (fun prev o => if o.asset = a then nextPolicy prev o.action else prev) p

structure Exact (s t : State n) (ops : List (Op n)) : Prop where
  accounts : ∀ a i, t.balance a i + total a (debit i) ops =
    s.balance a i + total a (credit i) ops
  assets : ∀ a, t.supply a + total a destroyed ops = s.supply a + total a issued ops
  policies : ∀ a, t.policy a = policy a (s.policy a) ops
  backing : Backed s → Backed t

variable {auth : Admit n} {s t u : State n} {ops : List (Op n)} {o : Op n}
  {q l : CodeC10HostQueue.State n} {fees : Pricing n} {query : Option Catalog}
  {ws : List Window} {ds : List (Settings n)} {gs : List Nat}

theorem changed (ok : Ledger.step auth s o = some u) :
    u.policy o.asset = nextPolicy (s.policy o.asset) o.action := by
  rw [Ledger.step] at ok
  split at ok <;> try contradiction
  cases Option.some.inj ok
  exact ite_eq_left (rfl : o.asset = o.asset)

theorem exact (ok : run auth s ops = some t) : Exact s t ops := by
  induction ops generalizing s with
  | nil =>
    cases Option.some.inj ok
    exact ⟨by simp [total],by simp [total],fun _ => rfl,id⟩
  | cons op tail ih =>
    obtain ⟨v,did,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨accounts,assets,policies,back⟩ := ih more
    obtain ⟨_,balance,supply⟩ := Ledger.exact_step did
    refine ⟨?_,?_,?_,fun start => back (Ledger.preserves did start)⟩
    · intro a i
      have endEq := accounts a i
      by_cases eq : op.asset = a
      · subst a
        have delta := (balance i).2
        simp only [total,List.map_cons,List.sum_cons,↓reduceIte] at endEq ⊢
        omega
      · have delta := congrFun (Ledger.frame did a (Ne.symm eq)).2.2 i
        simp only [total,List.map_cons,List.sum_cons,eq,↓reduceIte] at endEq ⊢
        omega
    · intro a
      have endEq := assets a
      by_cases eq : op.asset = a
      · subst a
        simp only [total,List.map_cons,List.sum_cons,↓reduceIte] at endEq ⊢
        omega
      · have delta := (Ledger.frame did a (Ne.symm eq)).2.1
        simp only [total,List.map_cons,List.sum_cons,eq,↓reduceIte] at endEq ⊢
        omega
    · intro a
      rw [policies,policy,policy,List.foldl_cons]
      split
      · subst a; rw [changed did]
      · rename_i ne; rw [(Ledger.frame did a (Ne.symm ne)).1]

structure Receipt (n : Nat) where
  queued : CodeC10HostQueue.State n
  charges : List Nat
  requests : List (Request n)
  ledger : State n

def settle (query : Option Catalog) (fees : Pricing n) (auth : Admit n)
    (q : CodeC10HostQueue.State n) (s : State n) (ws : List Window) (ds : List (Settings n)) :
    Option (Receipt n) := do
  let reqs ← reads ws ds
  guard (global reqs)
  let (after,gas) ← replay query fees q ws ds
  let final ← run auth s (reqs.map Request.op)
  return ⟨after,gas,reqs,final⟩

def commit (q : CodeC10HostQueue.State n) (s : State n) :
    Option (Receipt n) → CodeC10HostQueue.State n × State n
  | some output => (output.queued,output.ledger)
  | none => (q,s)

variable {out : Receipt n}

theorem accepted :
    settle query fees auth q s ws ds = some out ↔
      reads ws ds = some out.requests ∧ global out.requests ∧
      replay query fees q ws ds = some (out.queued,out.charges) ∧
      run auth s (out.requests.map Request.op) = some out.ledger := by
  constructor
  · intro h
    simp only [settle,bind,Option.bind_eq_some_iff,Prod.exists,pure,Option.some.injEq] at h
    obtain ⟨_,ok,_,scope,_,_,ran,_,paid,rfl⟩ := h
    exact ⟨ok,by simpa [guard] using scope,ran,paid⟩
  · rintro ⟨ok,scope,ran,paid⟩
    simp only [settle,ok,scope,guard,↓reduceIte,ran,paid,Option.bind_eq_bind,Option.bind_some]
    rfl

structure Sound (q : CodeC10HostQueue.State n) (s : State n)
    (fees : Pricing n) (ws : List Window) (ds : List (Settings n)) (out : Receipt n) : Prop where
  valid : Valid change out.queued.queued
  retained : out.queued.queued.items = q.queued.items ++ emitted ds out.requests
  ids : ws.map Window.id = out.requests.map (fun r => number (kind r.op.action))
  count : out.requests.length = ws.length ∧ ds.length = ws.length ∧ out.charges.length = ws.length
  effects : (emitted ds out.requests).mapM (fun e => project e.instruction) =
    some (out.requests.map Request.op)
  prices : (emitted ds out.requests).mapM (fun e => fees.gas e.instruction) = some out.charges
  origins : (emitted ds out.requests).map Effect.origin = ds.map (fun d => stamp d.origin)
  exact : Exact s out.ledger (out.requests.map Request.op)

theorem sound (valid : Valid change q.queued)
    (ok : settle query fees auth q s ws ds = some out) : Sound q s fees ws ds out := by
  obtain ⟨seen,scope,ran,paid⟩ := accepted.mp ok
  obtain ⟨next,items,ops,gas,origins⟩ := exactQueue valid seen scope ran
  obtain ⟨ids,_,count⟩ := operations seen
  obtain ⟨len,charges⟩ := CodeC10GuestQueue.lengths ran
  exact ⟨next,items,ids,⟨count,len.symm,charges⟩,ops,gas,origins,exact paid⟩

theorem atomic (start : Backed s) (valid : Valid change q.queued)
    (query : Option Catalog) (fees : Pricing n) (auth : Admit n) (ws : List Window)
    (ds : List (Settings n)) :
    let endState := commit q s (settle query fees auth q s ws ds)
    Valid change endState.1.queued ∧ Backed endState.2 := by
  cases ok : settle query fees auth q s ws ds with
  | none => exact ⟨valid,start⟩
  | some out =>
    have done := sound valid ok
    exact ⟨done.valid,done.exact.backing start⟩

/-- Expose the first failing step. The entire tentative queue, including
any earlier successfully quoted instructions, is discarded. -/
theorem rollback {rs : List (Request n)} {before after : List (Op n)}
    (read : reads ws ds = some rs) (order : rs.map Request.op = before ++ o::after)
    (prior : run auth s before = some u) (fail : Ledger.step auth u o = none) :
    settle query fees auth q s ws ds = none ∧
      commit q s (settle query fees auth q s ws ds) = (q,s) := by
  have stopped : run auth s (before ++ o::after) = none := by
    clear order
    induction before generalizing s with
    | nil => cases Option.some.inj prior; simp [run,fail]
    | cons x xs ih =>
      obtain ⟨v,first,more⟩ := Option.bind_eq_some_iff.mp prior
      rw [List.cons_append,run,first,Option.bind_some,ih more]
  cases h : settle query fees auth q s ws ds with
  | none => exact ⟨rfl,rfl⟩
  | some out =>
    obtain ⟨hit,_,_,paid⟩ := accepted.mp h
    rw [← Option.some.inj (read.symm.trans hit),order,stopped] at paid
    contradiction

/-- The same guest and reader inputs can run over different private
ledgers. The admission function must agree on the fields in the view. -/
theorem locality {other : Admit n} {rs : List (Request n)} {v : LedgerLocality.View n}
    (same : LedgerLocality.Agree v s t) (read : reads ws ds = some rs)
    (covers : LedgerLocality.Covers v auth other (rs.map Request.op)) :
    let left := settle query fees auth q s ws ds
    let right := settle query fees other q t ws ds
    left.isSome = right.isSome ∧
      (commit q s left).1 = (commit q t right).1 ∧
      LedgerLocality.Agree v (commit q s left).2 (commit q t right).2 := by
  have paired := LedgerLocality.batch same covers
  simp only [settle,read,Option.bind_eq_bind,Option.bind_some]
  cases gate : (guard (global rs) : Option Unit) with
  | none => exact ⟨rfl,rfl,same⟩
  | some _ =>
    cases post : replay query fees q ws ds with
    | none => simp [commit,same]
    | some pair =>
      obtain ⟨l,gas⟩ := pair
      simp only [Option.bind_some]
      cases first : run auth s (rs.map Request.op) <;>
        cases second : run other t (rs.map Request.op) <;>
        rw [first,second] at paired
      · exact ⟨rfl,rfl,same⟩
      · contradiction
      · contradiction
      · exact ⟨rfl,rfl,paired⟩

def Verified (files : List CodeC10Policy.Loaded) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) :=
  ∀ {n : Nat} {q : CodeC10HostQueue.State n} {fees : Pricing n} {query : Option Catalog}
    {auth : Admit n} {s : State n} {ds : List (Settings n)} {j children ps} {out : Receipt n},
    Closed files bundle table j children ps → Valid change q.queued →
    settle query fees auth q s (windows ps) ds = some out →
      Sound q s fees (windows ps) ds out ∧
      ∀ (i : Nat) (req : Request n), out.requests[i]? = some req →
        CodeTrace.Permission bundle j.source (kind req.op.action) ∧
        ∃ p : Principal, ∃ card, ps[i]? = some p ∧ p.site.visit.id = number (kind req.op.action) ∧
          CodeC10ByteAssets.Write files table p.site.image p.site.root p.site.visit.trail
            (kind req.op.action) card

theorem verified {files bundle table} (cert : CodeC10GuestJournal.Verified files bundle table) :
    Verified files bundle table := by
  intro n q fees query auth s ds j children ps out tree valid ok
  exact ⟨sound valid ok,fun _ _ hit =>
    CodeC10GuestDirect.authorized cert.guest.control tree (accepted.mp ok).1 hit⟩

/-- For typed source captures the direct replay reduces to the exact
source journal, including failed queue checks and failed ledger steps. -/
theorem recorded {r : CodeC10Exposure.Run n CodeC10HostFrame.Word}
    {xs : List (CodeC10HostQueue.Input n)} {ps : List Principal}
    (h : CodeC10GuestJournal.Effects r xs ps q query fees) (auth : Admit n) (s : State n) :
    settle query fees auth q s (windows ps) (xs.map CodeC10GuestQueue.settings) =
      (do
        let ops := CodeC10Exposure.ops r
        let (next,gas) ← CodeC10HostBatch.stage query fees q (CodeC10HostBatch.effects xs ops)
        let final ← Ledger.run auth s ops
        return ⟨next,gas,CodeC10GuestQueue.requests xs ops,final⟩) := by
  simp only [settle,h.decoded,h.queue,h.operations,CodeC10GuestDirect.globalRequests,
    guard,↓reduceIte,Option.bind_eq_bind,Option.bind_some]
  rfl

end SoraSwap.CodeC10GuestLedger
