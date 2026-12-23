/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaDirectory

/-!
Permanent market bindings and immutable redemption terms across calls.
Accounting uses the custody separation premise. Historical terms, payment
routing and terminal status are independent of that premise. The host
supplies each height, including the height compared to the stored deadline.
-/
namespace SoraSwap.CodeRwaHistory
open CodeRwaDirectory
open Redemption (Action Ticket)
open Ledger (Admit)
open Redemption.Projection (quote)

variable {n m v : Nat}

/-- True requires custody separation for the accounting invariant. Both
    modes admit attempts that return without changing any record. -/
inductive History (protect : Bool) : Directory n m v → Directory n m v → Prop where
  | start (d : Directory n m v) : History protect d d
  | register {d f t : Directory n m v} {k : Fin v} {a : Fin n}
      {share nav tick price total : Nat} (prior : History protect d f)
      (added : issue f k a share nav tick price total = some t) : History protect d t
  | call {d f : Directory n m v} (prior : History protect d f)
      (auth : Admit n) (k : Fin v) (a : Fin n) (slot : Nat) (op : Action m)
      (safe : protect = true → Protected f k a op) :
      History protect d (commit auth f k a slot op)

variable {protect : Bool} {d f t u : Directory n m v} {w : Market n} {k j : Fin v}
  {auth : Admit n} {op : Action m} {actor : Fin n} {slot : Nat} {i : Fin m} {r : Ticket n}
  {q : Nat}

theorem History.valid (later : History true d f) (start : Valid d) : Valid f := by
  induction later with
  | start => exact start
  | register _ added ih => exact issue_valid ih added
  | call _ _ _ _ _ _ safe ih => exact accounted ih (safe rfl) _ _

theorem History.market (later : History protect d f) (hit : d.markets j = some w) :
    ∃ t, f.markets j = some t ∧ config f t = config d w := by
  induction later with
  | start => exact ⟨_,hit,rfl⟩
  | @register _ _ k _ _ _ _ _ _ _ added ih =>
    obtain ⟨x,found,fixed⟩ := ih
    obtain ⟨free,_,_,_,_,same,_,frame⟩ := issued added
    have away : j ≠ k := by intro eq; rw [eq,free] at found; contradiction
    exact ⟨x,(frame _ away).trans found,by rw [← fixed]; unfold config; rw [same]⟩
  | @call g _ grant k a height op _ ih =>
    obtain ⟨x,found,fixed⟩ := ih
    unfold commit
    cases h : execute grant g k a height op with
    | none => exact ⟨x,found,fixed⟩
    | some z =>
      obtain ⟨y,t,old,next,keep,same,_,frame⟩ := effects h
      change ∃ t, z.markets j = some t ∧ config z t = config d w
      by_cases eq : j = target g k op
      · subst j
        cases old.symm.trans found
        exact ⟨_,next,keep.trans fixed⟩
      · exact ⟨x,(frame j eq).1.trans found,by rw [← fixed]; unfold config; rw [same]⟩

private theorem saved (ok : execute auth d k actor slot op = some f) (row : d.rows i = some (j,r)) :
    ∃ status, f.rows i = some (j,{r with status}) ∧
      (status = r.status ∨ (r.status = 1 ∧ (status = 2 ∨ status = 3))) := by
  obtain ⟨w,t,_,_,_,_,step,frame⟩ := effects ok
  by_cases eq : j = target d k op
  · subst j
    obtain ⟨status,final,allowed⟩ := Redemption.retained step i r (located.mpr row)
    exact ⟨status,located.mp final,allowed⟩
  · refine ⟨r.status,(located (w := w)).mp ?_,.inl rfl⟩
    rw [(frame j eq).2]
    exact (located (w := w)).mpr row

theorem History.saved (later : History protect d f) (row : d.rows i = some (j,r)) :
    ∃ status, f.rows i = some (j,{r with status}) ∧
      (status = r.status ∨ (r.status = 1 ∧ (status = 2 ∨ status = 3))) := by
  induction later with
  | start => exact ⟨_,row,.inl rfl⟩
  | register _ added ih =>
    obtain ⟨_,_,_,_,_,_,same,_⟩ := issued added
    rw [same]
    exact ih
  | @call g _ grant k a height op _ ih =>
    unfold commit
    cases h : execute grant g k a height op with
    | none => exact ih
    | some z =>
      obtain ⟨s,old,prev⟩ := ih
      obtain ⟨status,now,next⟩ := CodeRwaHistory.saved h old
      exact ⟨status,now,by dsimp at next; omega⟩

theorem requested (ok : execute auth d k actor slot (.request i q 0) = some f) :
    ∃ w t, d.markets k = some w ∧ f.markets k = some t ∧
      config f t = config d w ∧ d.rows i = none ∧
      0 < q ∧ 0 < quote (config d w) q w.price ∧
      f.rows i = some (k,⟨actor,q,w.price,quote (config d w) q w.price,slot+w.window,1⟩) ∧
      t.reserved = w.reserved + q ∧
      Ledger.step auth d.ledger ⟨w.share,.transfer actor d.custody q⟩ = some f.ledger := by
  obtain ⟨w,t,old,next,fixed,_,step,_⟩ := effects ok
  obtain ⟨_,_,pos,_,⟨value,_⟩,found,reserved,moved⟩ := Redemption.lock step
  have free : d.rows i = none := by
    cases h : d.rows i with
    | none => rfl
    | some pair =>
      obtain ⟨j,r⟩ := pair
      rw [occupied h] at ok
      contradiction
  exact ⟨w,t,old,next,fixed,free,pos,value,located.mp found,reserved,moved⟩

theorem settled (ok : execute auth d k actor slot (.settle i) = some f) :
    ∃ j w t r, d.markets j = some w ∧ f.markets j = some t ∧ d.rows i = some (j,r) ∧
      actor = w.controller ∧ r.status = 1 ∧ slot ≤ r.deadline ∧
      f.rows i = some (j,{r with status := 2}) ∧ t.total + r.shares = w.total ∧
      t.reserved + r.shares = w.reserved ∧
      Ledger.run auth d.ledger [⟨w.nav,.transfer w.controller r.owner r.payout⟩,
        ⟨w.share,.transfer d.custody w.controller r.shares⟩] = some f.ledger := by
  obtain ⟨w,t,old,next,_,_,step,_⟩ := effects ok
  obtain ⟨caller,r,before,active,timely,after,total,locked,batch⟩ := Redemption.settlement step
  exact ⟨_,w,t,r,old,next,located.mp before,caller,active,timely,located.mp after,total,locked,batch⟩

theorem cancelled (ok : execute auth d k actor slot (.cancel i) = some f) :
    ∃ j w t r, d.markets j = some w ∧ f.markets j = some t ∧ d.rows i = some (j,r) ∧
      r.status = 1 ∧ r.owner = actor ∧ f.rows i = some (j,{r with status := 3}) ∧
      t.total = w.total ∧ t.reserved + r.shares = w.reserved ∧
      Ledger.step auth d.ledger ⟨w.share,.transfer d.custody r.owner r.shares⟩ = some f.ledger := by
  obtain ⟨w,t,old,next,_,_,step,_⟩ := effects ok
  obtain ⟨r,before,active,owner,after,total,locked,moved⟩ := Redemption.cancellation step
  exact ⟨_,w,t,r,old,next,located.mp before,active,owner,located.mp after,total,locked,moved⟩

theorem no_replay (later : History protect d f) (row : d.rows i = some (j,r))
    (closed : r.status ≠ 1) (auth : Admit n) (k : Fin v) (actor : Fin n) (slot q : Nat) :
    f.rows i = some (j,r) ∧ execute auth f k actor slot (.request i q 0) = none ∧
    execute auth f k actor slot (.settle i) = none ∧ execute auth f k actor slot (.cancel i) = none := by
  obtain ⟨status,found,allowed⟩ := later.saved row
  have eq : status = r.status := by omega
  subst status
  have final : f.rows i = some (j,r) := found
  refine ⟨final,occupied final _ _ _ _ _ _,?_,?_⟩
  · cases h : execute auth f k actor slot (.settle i) with
    | none => rfl
    | some t =>
      obtain ⟨_,_,_,_,_,_,before,_,active,_⟩ := settled h
      cases final.symm.trans before
      exact (closed active).elim
  · cases h : execute auth f k actor slot (.cancel i) with
    | none => rfl
    | some t =>
      obtain ⟨_,_,_,_,_,_,before,active,_⟩ := cancelled h
      cases final.symm.trans before
      exact (closed active).elim

/-- The price, tick, deadline, owner, share and NAV assets are those of
    the request, even after other markets issue or reports change. -/
theorem original {grant : Admit n} {owner : Fin n} {openedAt : Nat}
    (opened : execute grant d j owner openedAt (.request i q 0) = some f)
    (later : History protect f t)
    (paid : execute auth t k actor slot (.settle i) = some u) :
    ∃ w, d.markets j = some w ∧ actor = w.controller ∧ slot ≤ openedAt + w.window ∧
      let amount := quote (config d w) q w.price
      0 < amount ∧
      (0 < w.tick → amount * 10 ^ 28 ≤ q * w.price ∧
        q * w.price < (amount + w.tick) * 10 ^ 28 ∧ w.tick ∣ amount) ∧
      u.rows i = some (j,⟨owner,q,w.price,amount,openedAt + w.window,2⟩) ∧
      Ledger.run auth t.ledger [⟨w.nav,.transfer w.controller owner amount⟩,
        ⟨w.share,.transfer d.custody w.controller q⟩] = some u.ledger := by
  obtain ⟨w,x,old,hit,fixed,_,_,positive,row,_⟩ := requested opened
  obtain ⟨y,atPayment,stable⟩ := later.market hit
  obtain ⟨_,found,_⟩ := later.saved row
  obtain ⟨_,_,_,_,market,_,before,caller,_,timely,receipt,_,_,batch⟩ := settled paid
  cases found.symm.trans before
  cases atPayment.symm.trans market
  have same := stable.trans fixed
  have who : y.controller = w.controller := congrArg Redemption.Config.controller same
  have share : y.share = w.share := congrArg Redemption.Config.share same
  have nav : y.nav = w.nav := congrArg Redemption.Config.nav same
  have escrow : t.custody = d.custody := congrArg Redemption.Config.custody same
  rw [nav,who,share,escrow] at batch
  exact ⟨w,old,caller.trans who,timely,positive,
    fun tick => Pricing.floor_spec (q*w.price) (10^28) w.tick (by decide) tick,receipt,batch⟩

/-- Both successful terminal operations preclude either terminal action
    and reissue of that ID on any later market. -/
theorem finality (closed : execute auth d k actor slot (.settle i) = some f ∨
      execute auth d k actor slot (.cancel i) = some f) (later : History protect f t)
    (grant : Admit n) (next : Fin v) (who : Fin n) (now q : Nat) :
    execute grant t next who now (.request i q 0) = none ∧
    execute grant t next who now (.settle i) = none ∧ execute grant t next who now (.cancel i) = none := by
  rcases closed with paid | returned
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,row,_⟩ := settled paid
    exact (no_replay later row (by simp) grant next who now q).2
  · obtain ⟨_,_,_,_,_,_,_,_,_,row,_⟩ := cancelled returned
    exact (no_replay later row (by simp) grant next who now q).2

end SoraSwap.CodeRwaHistory
