/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsStream

/-!
Reconstruct each position's oracle log from the event stream. In particular
a later lower mark cannot suppress an earlier high when exercise is priced.
-/
namespace SoraSwap.OptionsPeak
open OptionsStream (Frame Event run advance trace Result)
open OptionsNotices (Signed)
open OptionsMark (Mark context update)
open OptionsPosted (Manager State Feed)
open OptionsExercise (Log highest)
open OptionsExercise.Projection (price)
open OptionsPrivacy (policy exercise)
open SignerTimeline (Population)
open AssetPermit (Approval)
open PrincipalCheckpoint (Checkpoint)
open RequestSigning.Projection (Network)
open WireList (Capture)

variable {n m p : Nat} {pop : Population} {env : SourceBatch.Inputs n}
  {book : List (Approval n)} {sc : Ledger.Asset → Nat} {d : PostedHistory.Policy n}
  {s u z : Frame n m p} {chain : UInt16} {net : Network} {k : Fin p}
  {inputs : PrincipalAudit.Inputs pop} {guard : SettlementPrivacy.Policy}
  {start last : Checkpoint n} {xs l r : List (Event pop n p)} {vs : List Capture}
  {x : MultiSigner.Call n} {a : Mark p} {mgr next : Manager n m p} {b : State n m p}

def log (mgr : Manager n m p) (k : Fin p) : Log n :=
  ((mgr.feed k).map Feed.log).getD []

def collect (mgr : Manager n m p) (k : Fin p) (xs : List (Event pop n p)) : Log n :=
  xs.filterMap fun
    | .user _ => none
    | .mark a => if k = a.key then some (context mgr a,a.packet) else none

theorem change (ok : update mgr b a = some next) (k : Fin p) :
    log next k = if k = a.key then (context mgr a,a.packet) :: log mgr k else log mgr k := by
  split
  · rename_i same
    subst k
    obtain ⟨pos,f,h⟩ := OptionsMark.recorded ok
    simp only [log,h.feed,Option.map_some,Option.getD_some,h.log]
    cases found : mgr.feed a.key <;> simp [OptionsMark.prior,found]
  · rename_i other
    simp [log,OptionsMark.other ok other]

theorem stable (ok : update mgr b a = some next) :
    collect next k xs = collect mgr k xs := by
  have eq := OptionsMark.stable ok
  rw [eq]; rfl

theorem exactLog (ok : run sc d s xs = some z) (k : Fin p) :
    log z.manager k = (collect s.manager k xs).reverse ++ log s.manager k := by
  induction xs generalizing s with
  | nil => cases ok; rfl
  | cons e xs ih =>
    obtain ⟨u,one,tail⟩ := Option.bind_eq_some_iff.mp ok
    rw [ih tail]
    cases e with
    | mark a =>
      obtain ⟨mgr,updated,rfl⟩ := Option.map_eq_some_iff.mp one
      dsimp only
      rw [stable updated,change updated]
      by_cases hit : k = a.key <;> simp [collect,hit]
    | user event =>
      have same : u.manager = s.manager := by
        cases event with
        | observe => cases one; rfl
        | invoke x done =>
          cases done
          · cases one; rfl
          · obtain ⟨book,_,rfl⟩ := Option.map_eq_some_iff.mp one
            rfl
      rw [same]; rfl

theorem dominates {ys : Log n} (hit : (context mgr a,a.packet) ∈ ys) :
    a.level.toNat ≤ highest ys := by
  induction ys with
  | nil => contradiction
  | cons head tail ih =>
    rcases List.mem_cons.mp hit with rfl | later
    · exact Nat.le_max_right _ _
    · obtain ⟨ctx,msg⟩ := head
      simp only [highest]
      cases msg.data
      · exact Nat.le_trans (ih later) (Nat.le_max_left _ _)
      · exact ih later

theorem high (ok : run sc d s xs = some z) (hit : Event.mark a ∈ xs) :
    a.level.toNat ≤ highest (log z.manager a.key) := by
  rw [exactLog ok]
  apply dominates (mgr := s.manager) (a := a)
  exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_filterMap.mpr ⟨_,hit,by simp⟩))

theorem pricing (ok : Result chain net env inputs guard start last xs vs sc book s z)
    (loc : xs = l ++ .user (.invoke x true) :: r) (root : exercise x.inv.entry.name) :
    ∃ u w a actor k path pos amount msg,
      run sc (policy env book) s l = some u ∧
      Signed chain net env inputs guard start last (trace xs) (trace l) (trace r) vs x w.ledger a ∧
      OptionsPosted.PositionId s.manager a.ticket k ∧ u.book.cash.book.positions k = some pos ∧
      let full := (collect s.manager k l).reverse ++ log s.manager k
      let round := u.book.rounds pos.series
      let now := (OptionsPosted.context u.manager a.ticket actor).now
      OptionsExercise.Published round.terms round.previous now full msg ∧
      amount = min (price round.terms pos.notional (highest full) msg.data) pos.locked ∧
      (∀ mark, Event.mark mark ∈ l → mark.key = k → mark.level.toNat ≤ highest full) ∧
      OptionsRelease.Settlement sc u.manager u.book w x a actor k path pos amount ∧
      z.book.cash.book.positions k = some {pos with closed := true,paid := amount,locked := 0} := by
  obtain ⟨u,w,a,_,actor,k,path,pos,amount,pre,_,signed,id,details,closed,_⟩ :=
    OptionsStream.settlement ok loc root
  obtain ⟨other,prior,before⟩ := ok.prefixes _ _ loc
  cases Option.some.inj (prior.symm.trans pre)
  obtain ⟨f,msg,feed,_,published,paid,_⟩ := details.2.1
  have entire : f.log = (collect s.manager k l).reverse ++ log s.manager k := by
    rw [← exactLog pre,log,feed]; rfl
  rw [before.fixed] at id
  refine ⟨_,w,a,actor,k,path,pos,amount,msg,pre,signed,id,details.1,?_,?_,?_,details,closed⟩
  · rw [← entire]; exact published
  · rw [← entire]; exact paid
  · intro mark found same
    rw [← exactLog pre,← same]
    exact high pre found

theorem onlyMarks {ctx : OptionsExercise.Projection.Context n}
    {msg : OptionsExercise.Projection.Packet} (seen : (ctx,msg) ∈ collect mgr k xs) :
    ∃ a, Event.mark a ∈ xs ∧ a.key = k ∧ msg = a.packet := by
  obtain ⟨e,mem,one⟩ := List.mem_filterMap.mp seen
  cases e with
  | user => contradiction
  | mark a =>
    dsimp only at one
    split at one
    · rename_i hit
      cases one
      exact ⟨_,mem,hit.symm,rfl⟩
    · contradiction

/-- Newly issued positions cannot inherit a mark or a final result.
    In this stream only shout marks can be added. A later exercise on
    the new ID must therefore be the original buyer's early exercise. -/
theorem purchased {buy close : AssetPermit.Approval n} {method : OptionsPosted.Route}
    {start bought paid : State n m p} {purchase : MultiSigner.Call n}
    {series : Fin m} {buyer actor : Fin n} {kind qty amount : Nat}
    {pos : OptionsCustody.Projection.Ticket n m} {path : OptionsExercise.Projection.Route}
    {prior : Ledger.State n}
    (app : OptionsPosted.Applied d mgr start purchase bought buy method buyer (.buy series kind qty))
    (assigned : mgr.position start.next = some k)
    (ok : run sc d ⟨mgr,bought⟩ xs = some u)
    (h : OptionsStream.At sc ⟨mgr,bought⟩ u prior)
    (release : OptionsRelease.Settlement sc u.manager u.book paid x close actor k path pos amount) :
    let w := start.rounds series
    let logs := (collect mgr k xs).reverse
    path = .shout ∧ actor = buyer ∧ pos.buyer = buyer ∧ pos.series = series ∧
    pos.notional = qty ∧ pos.locked = OptionsPurchase.Projection.collateral w.series qty ∧
    (u.book.rounds series).terms = w.terms ∧
    (u.book.cash.book.seats series).writer = (bought.cash.book.seats series).writer ∧
    ∃ a, Event.mark a ∈ xs ∧ a.key = k ∧
      amount = min (price w.terms qty (highest logs) a.packet.data) pos.locked := by
  obtain ⟨issued,found,_,blank,_,_,_,_,_,_,created,_⟩ := app.purchased
  cases Option.some.inj (found.symm.trans assigned)
  obtain ⟨f,msg,feed,rights,published,priceEq,_⟩ := release.2.1
  have whole := exactLog ok k
  change log u.manager k = (collect mgr k xs).reverse ++ log mgr k at whole
  simp only [log,feed,blank,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
    List.append_nil] at whole
  obtain ⟨ctx,seen,_⟩ := published
  rw [whole,List.mem_reverse] at seen
  obtain ⟨a,mem,key,rfl⟩ := onlyMarks seen
  have early : path = .shout ∧ pos.buyer = actor := by
    have lane := rights.2.2
    cases path with
    | shout => exact ⟨rfl,lane.1⟩
    | outperformance | expired => all_goals simp [Mark.packet] at lane
  have fixed := h.product.history.fixed k _ created rfl
  rcases fixed with ⟨same,terms,writer⟩ | ⟨other,done,closed⟩
  · have samePos := Option.some.inj (release.1.symm.trans same)
    subst pos
    have sameTerms : (u.book.rounds series).terms = (bought.rounds series).terms :=
      (Prod.mk.inj terms).1
    have original : (bought.rounds series).terms = (start.rounds series).terms := by
      rw [app.result]
      simp only [OptionsPosted.write,OptionsPosted.rounds,OptionsCustody.Projection.put,ite_true]
      rfl
    have stableTerms := sameTerms.trans original
    refine ⟨early.1,early.2.symm,rfl,rfl,rfl,rfl,stableTerms,writer,a,mem,key,?_⟩
    rw [← stableTerms,← whole]
    exact priceEq
  · have samePos := Option.some.inj (release.1.symm.trans done)
    subst other
    exact False.elim (Bool.false_ne_true (rights.2.1.symm.trans closed))

end SoraSwap.OptionsPeak
