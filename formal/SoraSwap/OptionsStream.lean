/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsRelease
import SoraSwap.OptionsMark
import SoraSwap.NoticeEffects

/-!
A fixed options factory with interleaved authenticated shout marks.
Marks are oracle inputs, outside the asset-call signer boundary. There
is a single signer review across the entire stream, including retries.
-/
namespace SoraSwap.OptionsStream
open MultiSigner (Call events ledger)
open NoticeTrace (Entry steps notices consistent)
open OptionsNotices (Applied Signed)
open OptionsPosted (State Manager Route Action History)
open OptionsPrivacy (policy exercise)
open OptionsMark (Mark update)
open PostedHistory (batch Policy)
open AssetPermit (Approval)
open PrincipalCheckpoint (Checkpoint)
open SignerTimeline (Population)
open RequestSigning.Projection (Network)
open WireList (Capture)

structure Frame (n m p : Nat) where
  manager : Manager n m p
  book : State n m p

inductive Event (pop : Population) (n p : Nat) where
  | user (e : Entry pop n)
  | mark (a : Mark p)

variable {n m p : Nat} {pop : Population} {env : SourceBatch.Inputs n}
  {book : List (Approval n)} {sc : Ledger.Asset → Nat} {d : Policy n}
  {s u w z : Frame n m p} {chain : UInt16} {net : Network}
  {inputs : PrincipalAudit.Inputs pop} {guard : SettlementPrivacy.Policy}
  {start last : Checkpoint n} {xs l r : List (Event pop n p)} {vs : List Capture}
  {x : Call n} {prior : Ledger.State n}

def trace (xs : List (Event pop n p)) := xs.filterMap fun
  | .user e => some e
  | .mark _ => none

def advance (sc : Ledger.Asset → Nat) (d : Policy n) (u : Frame n m p) :
    Event pop n p → Option (Frame n m p)
  | .mark a => (update u.manager u.book a).map fun mgr => ⟨mgr,{u.book with slot := a.now}⟩
  | .user (.invoke x true) =>
    (OptionsNotices.step sc u.manager d u.book (batch x)).map fun next => ⟨u.manager,next⟩
  | _ => some u

def run (sc : Ledger.Asset → Nat) (d : Policy n) (u : Frame n m p) :
    List (Event pop n p) → Option (Frame n m p)
  | [] => some u
  | e :: rest => (advance sc d u e).bind fun v => run sc d v rest

theorem cut (ok : run sc d s xs = some z) (loc : xs = l ++ r) :
    ∃ u, run sc d s l = some u ∧ run sc d u r = some z := by
  subst xs
  induction l generalizing s with
  | nil => exact ⟨_,rfl,ok⟩
  | cons e l ih =>
    obtain ⟨v,first,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨u,pre,post⟩ := ih tail
    exact ⟨u,Option.bind_eq_some_iff.mpr ⟨v,first,pre⟩,post⟩

/-- Only the opening slot and feed can change in the manager. Thus a
    call cannot redirect collateral or remap a series or position ID. -/
structure At (sc : Ledger.Asset → Nat) (s u : Frame n m p) (prior : Ledger.State n) : Prop where
  fixed : u.manager = {s.manager with opening := u.manager.opening, feed := u.manager.feed}
  scale : sc u.manager.config.asset = u.manager.scale.val
  product : OptionsNotices.At sc u.manager s.book u.book prior

theorem initial (safe : OptionsLifetime.Ready sc s.manager.config s.book.cash s.book.next)
    (opening : s.manager.opening ≤ s.book.slot) (balances : s.book.ledger = prior)
    (scale : sc s.manager.config.asset = s.manager.scale.val) : At sc s s prior := by
  exact ⟨rfl,scale,safe,opening,.refl _ _,balances⟩

theorem At.mark {a : Mark p} {next : Manager n m p} (h : At sc s u prior)
    (ok : update u.manager u.book a = some next) :
    At sc s ⟨next,{u.book with slot := a.now}⟩ prior := by
  obtain ⟨clock,opening,config,scale⟩ := OptionsMark.updated ok
  have history := h.product.history
  refine ⟨?_,?_,?_,?_,⟨?_,Nat.le_trans history.clock clock,history.next,history.fixed⟩,
    h.product.balances⟩
  · change next = {s.manager with opening := next.opening,feed := next.feed}
    have same := OptionsMark.stable ok
    rw [h.fixed] at same
    rw [opening]
    exact same
  · change sc next.config.asset = next.scale.val
    rw [config,scale]; exact h.scale
  · change OptionsLifetime.Ready sc next.config u.book.cash u.book.next
    rw [config]; exact h.product.safe
  · exact Nat.le_of_eq opening
  · change ∃ q, OptionsCustody.History next.config s.book.cash u.book.cash q
    rw [config]; exact history.custody

theorem kept (h : At sc s u prior) (status : consistent prior (trace xs) = true)
    (ok : run sc d u xs = some z) : At sc s z (ledger prior (steps (trace xs))) := by
  induction xs generalizing u prior with
  | nil => cases ok; exact h
  | cons e xs ih =>
    obtain ⟨v,one,tail⟩ := Option.bind_eq_some_iff.mp ok
    cases e with
    | mark a =>
      obtain ⟨next,updated,rfl⟩ := Option.map_eq_some_iff.mp one
      exact ih (h.mark updated) status tail
    | user event =>
      cases event with
      | observe e =>
        cases one
        exact ih h status tail
      | invoke x done =>
        change At _ _ _ (ledger (Ledger.commit x.inv.auth prior x.inv.ops) (steps (trace xs)))
        cases done
        · cases one
          obtain ⟨no,rest⟩ := Bool.and_eq_true_iff.mp status
          have same : Ledger.commit x.inv.auth prior x.inv.ops = prior := by
            rcases Bool.or_eq_true_iff.mp no with empty | fail
            · simp [Ledger.commit,List.isEmpty_iff.mp empty,Ledger.run]
            · simp [Ledger.commit,Option.isNone_iff_eq_none.mp fail]
          rw [same]; exact ih h rest tail
        · obtain ⟨t,paid,rest⟩ := (Option.any_eq_true _ _).mp status
          obtain ⟨next,step,rfl⟩ := Option.map_eq_some_iff.mp one
          have product := (OptionsNotices.advance h.scale h.product paid step).1
          rw [Ledger.commit,paid,Option.getD_some]
          exact ih (u := ⟨u.manager,next⟩) ⟨h.fixed,h.scale,product⟩ rest tail

def review (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (inputs : PrincipalAudit.Inputs pop) (guard : SettlementPrivacy.Policy)
    (start : Checkpoint n) (xs : List (Event pop n p)) (vs : List Capture)
    (sc : Ledger.Asset → Nat) (book : List (Approval n)) (s : Frame n m p) := do
  let last ← NoticeAudit.review chain net env inputs guard start (trace xs) vs
  let z ← run sc (policy env book) s xs
  return (last,z)

theorem passes :
    review chain net env inputs guard start xs vs sc book s = some (last,z) ↔
    NoticeAudit.Passed chain net env inputs guard start last (trace xs) vs ∧
    run sc (policy env book) s xs = some z := by
  rw [← NoticeAudit.accepted]
  simp [review,Option.bind_eq_some_iff]

structure Result (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (inputs : PrincipalAudit.Inputs pop) (guard : SettlementPrivacy.Policy)
    (start last : Checkpoint n) (xs : List (Event pop n p)) (vs : List Capture)
    (sc : Ledger.Asset → Nat) (book : List (Approval n)) (s z : Frame n m p) : Prop where
  audit : NoticeAudit.Passed chain net env inputs guard start last (trace xs) vs
  closing : At sc s z last.native.balances
  prefixes : ∀ l r, xs = l ++ r →
    ∃ u, run sc (policy env book) s l = some u ∧ At sc s u (ledger start.native.balances (steps (trace l)))
  marks : ∀ l a r, xs = l ++ .mark a :: r →
    ∃ u next, run sc (policy env book) s l = some u ∧
      update u.manager u.book a = some next ∧
      run sc (policy env book) ⟨next,{u.book with slot := a.now}⟩ r = some z
  calls : ∀ l x r, xs = l ++ .user (.invoke x true) :: r →
    ∃ u w a route actor act,
      run sc (policy env book) s l = some u ∧
      Applied (policy env book) u.manager u.book x w a route actor act ∧
      Signed chain net env inputs guard start last (trace xs) (trace l) (trace r) vs x w.ledger a ∧
      At sc s u (ledger start.native.balances (steps (trace l))) ∧
      OptionsNotices.At sc u.manager s.book w w.ledger ∧
      Ledger.run (LedgerScale.checked sc x.inv.auth) u.book.ledger x.inv.ops = some w.ledger ∧
      OptionsScale.Request sc u.manager u.book act ∧
      At sc ⟨u.manager,w⟩ z last.native.balances

theorem verified (valid : SourceValidity.Checked env.model.entries env.model.table env.model.functions)
    (codec : ∀ k, pop.fields k = BodyCodec.decode)
    (h : At sc s s start.native.balances)
    (ok : review chain net env inputs guard start xs vs sc book s = some (last,z)) :
    Result chain net env inputs guard start last xs vs sc book s z := by
  obtain ⟨pass,ran⟩ := passes.mp ok
  have closing : At sc s z last.native.balances := pass.balances.symm ▸ kept h pass.status ran
  refine ⟨pass,closing,?_,?_,?_⟩
  · intro l r loc
    obtain ⟨u,first,_⟩ := cut ran loc
    have both := pass.status
    rw [loc,show trace (l ++ r) = trace l ++ trace r from List.filterMap_append,
      NoticeTrace.append,Bool.and_eq_true] at both
    exact ⟨u,first,kept h both.1 first⟩
  · intro l a r loc
    obtain ⟨u,first,rest⟩ := cut ran loc
    obtain ⟨w,one,tail⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨next,updated,rfl⟩ := Option.map_eq_some_iff.mp one
    exact ⟨u,next,first,updated,tail⟩
  intro l x r loc
  have place : trace xs = trace l ++ .invoke x true :: trace r := by simp [loc,trace]
  obtain ⟨pre,out,paid,tail⟩ := NoticeTrace.occurrence pass.status place
  obtain ⟨t,done,proof⟩ := NoticeSecurity.linked pass valid codec place
  cases Option.some.inj (done.symm.trans paid)
  obtain ⟨u,first,rest⟩ := cut ran loc
  obtain ⟨v,one,suffix⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨w,step,rfl⟩ := Option.map_eq_some_iff.mp one
  have before := kept h pre first
  obtain ⟨after,checked,a,route,actor,act,app,args⟩ :=
    OptionsNotices.advance before.scale before.product done step
  have restart : At sc ⟨u.manager,w⟩ ⟨u.manager,w⟩ out := ⟨rfl,before.scale,after.restart⟩
  have later := kept restart tail suffix
  have eq := after.balances
  subst out
  have closingLedger := later.product.balances.symm.trans closing.product.balances
  exact ⟨u,w,a,route,actor,act,first,app,OptionsNotices.signed proof app,before,after,checked,args,
    closingLedger ▸ later⟩

theorem settlement (ok : Result chain net env inputs guard start last xs vs sc book s z)
    (loc : xs = l ++ .user (.invoke x true) :: r) (root : exercise x.inv.entry.name) :
    ∃ u w a route actor k path pos amount,
      run sc (policy env book) s l = some u ∧
      Applied (policy env book) u.manager u.book x w a route actor (.exercise k path) ∧
      Signed chain net env inputs guard start last (trace xs) (trace l) (trace r) vs x w.ledger a ∧
      OptionsPosted.PositionId u.manager a.ticket k ∧
      OptionsRelease.Settlement sc u.manager u.book w x a actor k path pos amount ∧
      z.book.cash.book.positions k = some {pos with closed := true,paid := amount,locked := 0} ∧
      SharedSafety.Protected (steps (trace xs)) a.ticket.key ∧
      PrincipalPrivacy.Protected guard.toSelection (events (steps (trace xs))) a.ticket.request.body ∧
      (∀ b ∈ notices (trace r), ∀ j q, b.tag = some (j,q) →
        pop.verification j = pop.verification a.ticket.key →
        q ≠ a.ticket.request ∧ CanonicalRequest.signed (pop.sha j) q ≠
          CanonicalRequest.signed (pop.sha a.ticket.key) a.ticket.request) ∧
      (∀ next ticket who mode, OptionsPosted.plan next z.book ticket who (.exercise k mode) = none) := by
  obtain ⟨u,w,a,route,actor,act,pre,app,proof,before,after,_,_,later⟩ := ok.calls _ _ _ loc
  obtain ⟨k,path,rfl,position⟩ := OptionsRelease.action app root
  obtain ⟨pos,amount,details⟩ := OptionsRelease.award app before.product before.scale
  have finalConfig : z.manager.config = u.manager.config := by
    have same := congrArg Manager.config later.fixed
    exact same
  obtain ⟨_,calls⟩ := later.product.history.custody
  rw [finalConfig] at calls
  have remains := (OptionsCustody.accounting after.ready.1 calls).2.2.1 k _ details.2.2.2.2.1 rfl
  have place : trace xs = trace l ++ .invoke x true :: trace r := by simp [loc,trace]
  obtain ⟨key,_,body⟩ := OptionsNotices.hidden place proof
  exact ⟨u,w,a,route,actor,k,path,pos,amount,pre,app,proof,position,details,remains,key,body,
    fun _ mem _ _ tag same => OptionsNotices.no_reuse ok.audit place proof mem tag same,
    OptionsRelease.spent remains rfl⟩

end SoraSwap.OptionsStream
