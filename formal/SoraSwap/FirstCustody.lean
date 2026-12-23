/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Custody

/-!
The same browser send may appear more than once. Identify a session
by the events strictly before its first release, even across profiles
using the same seed. The host supplies an ordered event history and
faithful signing logs indexed by occurrence. Distinct sends can have
identical log contents.
-/
namespace SoraSwap.FirstCustody
open SignerTimeline (Population Event)
open BrowserSubmission (Delivery)
open CanonicalRequest (Accepted signed)
open SharedObserver (Before)
open SharedSafety (Released Earliest Secure)
open WriterCustody (Sessions Audited)
open MultiSigner (Step Row events)
open AssetIntent (Ticket)
open PostedHistory (Policy)

variable {p : Population} {n : Nat} {k j i : Nat} {q : Accepted}
  {es pre post prior later : List (Event p)}
  {delivery : Delivery (p.context j)} {other : Delivery (p.context i)}
  {logs : Sessions p}

structure First (es : List (Event p)) (k : Nat) (q : Accepted)
    (pre : List (Event p)) (j : Nat) (delivery : Delivery (p.context j))
    (post : List (Event p)) : Prop where
  split : es = pre ++ .send j (.browser delivery) :: post
  threshold : ∀ cut, Before es cut (.signature k (signed (p.sha k) q.val)) ↔ pre.length < cut

theorem First.extend (h : First es k q pre j delivery post) (tail : List (Event p)) :
    First (es ++ tail) k q pre j delivery (post ++ tail) := by
  refine ⟨by rw [h.split,List.append_assoc,List.cons_append],?_⟩
  intro cut
  by_cases short : cut ≤ es.length
  · unfold Before
    rw [List.take_append_of_le_length short]
    exact h.threshold cut
  · have before : pre.length < es.length := by simp [h.split]
    have seen : Before (es ++ tail) es.length (.signature k (signed (p.sha k) q.val)) := by
      unfold Before
      rw [List.take_append_of_le_length (Nat.le_refl _)]
      exact (h.threshold _).mpr before
    exact ⟨fun _ => by omega,fun _ => SharedObserver.monotone (by omega) _ seen⟩

/-- Any release of the same signed request under a shared credential
    occurs at or after the cut, including duplicates of the first send. -/
theorem First.minimal (h : First es k q pre j delivery post)
    (issued : Released p k q i other)
    (whereAt : es = prior ++ .send i (.browser other) :: later) :
    pre.length ≤ prior.length := by
  apply Nat.le_of_lt_succ
  apply (h.threshold _).mp
  apply (SharedObserver.shared_request _ _).mpr
  refine .inr ⟨i,issued.1,.browser other,?_,issued.2.2.2.1⟩
  rw [whereAt,List.take_append]
  simp

/-- Even equal delivery values at different offsets cannot select the
    wrong descriptor session. The prefix determines the log argument. -/
theorem First.unique (h : First es k q pre j delivery post)
    (alt : First es k q prior i other later) (logs : Sessions p) :
    pre = prior ∧ j = i ∧ HEq delivery other ∧ post = later ∧
      logs pre j delivery = logs prior i other := by
  have a := (h.threshold _).mp ((alt.threshold _).mpr (Nat.lt_succ_self _))
  have b := (alt.threshold _).mp ((h.threshold _).mpr (Nat.lt_succ_self _))
  have size : pre.length = prior.length := by omega
  have eq := h.split.symm.trans alt.split
  have same := List.append_inj_left eq size
  obtain ⟨event,suffix⟩ := List.cons.inj (List.append_inj_right eq size)
  cases event
  subst prior later
  exact ⟨rfl,rfl,HEq.rfl,rfl,rfl⟩

theorem First.repeated (h : First es k q pre j delivery post)
    {mid rest : List (Event p)} (repeatAt : post = mid ++ .send j (.browser delivery) :: rest) :
    let second := pre ++ .send j (.browser delivery) :: mid
    es = second ++ .send j (.browser delivery) :: rest ∧
      ¬ First es k q second j delivery rest := by
  refine ⟨by simp [h.split,repeatAt],?_⟩
  intro alt
  have shorter := (alt.threshold _).mp ((h.threshold _).mpr (Nat.lt_succ_self _))
  simp at shorter

variable {s u v final : Ledger.State n} {xs l r : List (Step p n)} {x : MultiSigner.Call n}
  {d : Policy n} {before after : List (Row n)} {row : Row n}
  {left right : List (Ledger.Op n)} {a : AssetPermit.Approval n} {m : WriterAmounts.Model n}

/-- Both thresholds use exactly the prefix supplied to the signing log,
    in the history before the call and in the full history. -/
def Evidence (logs : Sessions p) (d : Policy n) (xs l r : List (Step p n)) (t : Ticket) (q : Accepted) :=
  ∃ j delivery pre post,
    Released p t.key q j delivery ∧
    WriterKey.Signed (p := p) d.users t.key q (WriterBody.input t) j delivery ∧
    WriterDisclosure.Fields p t j delivery ∧
    First (events l) t.key q pre j delivery post ∧
    First (events xs) t.key q pre j delivery (post ++ events r) ∧
    KeyCustody.Observed (p := p) (j := j) delivery (logs pre j delivery) ∧
    KeyCustody.Evidence p t.key q j delivery (logs pre j delivery) ∧
    ∀ prior i other later, First (events xs) t.key q prior i other later →
      pre = prior ∧ j = i ∧ HEq delivery other ∧ post ++ events r = later ∧
        logs pre j delivery = logs prior i other

theorem attach (seen : Audited logs (events xs))
    (receipt : WriterReceipt.Receipt d s xs before row after l x r left right u v final a q)
    (early : Earliest l a.ticket.key q j delivery)
    (signing : WriterKey.Signed (p := p) d.users a.ticket.key q (WriterBody.input a.ticket) j delivery)
    (fields : WriterDisclosure.Fields p a.ticket j delivery) :
    Evidence logs d xs l r a.ticket q := by
  obtain ⟨pre,post,loc,cut⟩ := early.2
  have first : First (events l) a.ticket.key q pre j delivery post := ⟨loc,cut⟩
  have full : First (events xs) a.ticket.key q pre j delivery (post ++ events r) := by
    rw [receipt.history,events,List.filterMap_append]
    exact first.extend (events r)
  have observed := seen _ _ _ _ full.split
  exact ⟨j,delivery,pre,post,early.1,signing,fields,first,full,observed,
    KeyCustody.signedBy signing observed,fun _ _ _ _ alt => full.unique alt logs⟩

theorem writer (seen : Audited logs (events xs))
    (h : WriterCustody.Evidence logs d m s xs before row after) :
    ∃ l x r left right u v t a req vs line site b,
      WriterReceipt.Receipt d s xs before row after l x r left right u v t a req ∧
      ApprovalSites.Line m.functions m.word d.resolve (d.users a.ticket.key).account a vs
        left.length line site b row.op ∧
      WriterAmounts.Explained d m a req b x.inv.ops left.length row.op ∧
      Secure xs l r t a.ticket.key req ∧ Evidence logs d xs l r a.ticket req := by
  obtain ⟨l,x,r,left,right,u,v,t,a,req,vs,line,site,b,j,send,rc,_,source,_,amount,secure,
    early,signing,fields,_⟩ := h
  exact ⟨l,x,r,left,right,u,v,t,a,req,vs,line,site,b,rc,source,amount,secure,
    attach seen rc early signing fields⟩

theorem charged (seen : Audited logs (events xs)) (coherent : SharedSafety.Coherent (events xs))
    (ok : SharedSafety.accept d.users s xs (WriterAudit.permits d) = true)
    (rc : WriterReceipt.Receipt d s xs before row after l x r left right u v final a q)
    (paid : CodeC10Custody.Charged logs d s xs l r final a.ticket q) :
    Secure xs l r final a.ticket.key q ∧ Evidence logs d xs l r a.ticket q := by
  obtain ⟨secure,j,send,early,signing,fields,_⟩ := paid.2.2 coherent ok
  exact ⟨secure,attach seen rc early signing fields⟩

variable {files : List CodeC10Policy.Loaded} {table : CodeC10Dispatch.Table}
  {ticks : Ticket → Option (SourceBatch.Tick n)}

theorem located (seen : Audited logs (events xs)) (coherent : SharedSafety.Coherent (events xs))
    (ok : SharedSafety.accept d.users s xs (WriterAudit.permits d) = true)
    (h : CodeC10Custody.Located files table logs d m ticks s xs before row after) :
    ∃ l call r left right u v t a req site b image card,
      WriterReceipt.Receipt d s xs before row after l call r left right u v t a req ∧
      Secure xs l r t a.ticket.key req ∧ Evidence logs d xs l r a.ticket req ∧
      (m.word a.ticket)[left.length]? = some site ∧ AssetBinding.bind AssetBindings.all site = some b ∧
      image ∈ files ∧ CodeC10Coverage.Covered files table image card ∧
      CodeC10Receipt.Witness (SourceAudit.fromModel d m ticks) a.ticket left.length card site b row.op := by
  obtain ⟨l,call,r,left,right,u,v,t,a,req,site,b,image,card,rc,paid,hit,bound,mem,_,_,
    covered,witness,_⟩ := h
  obtain ⟨secure,first⟩ := charged seen coherent ok rc paid
  exact ⟨l,call,r,left,right,u,v,t,a,req,site,b,image,card,rc,secure,first,hit,bound,mem,covered,witness⟩

theorem recorded {α : Type} {run : CodeC10Exposure.Run n α} {sessions : Sessions run.p}
    (seen : Audited sessions (events run.xs)) (coherent : SharedSafety.Coherent (events run.xs))
    (ok : SharedSafety.accept run.d.users run.s run.xs (WriterAudit.permits run.d) = true)
    (h : CodeC10Custody.Recorded files table run sessions before row after) :
    ∃ l call r left right u v t a req site b e,
      WriterReceipt.Receipt run.d run.s run.xs before row after l call r left right u v t a req ∧
      Secure run.xs l r t a.ticket.key req ∧ Evidence sessions run.d run.xs l r a.ticket req ∧
      (run.m.word a.ticket)[left.length]? = some site ∧ AssetBinding.bind AssetBindings.all site = some b ∧
      run.calls[before.length]? = some e ∧ CodeC10Events.Valid files e ∧
      CodeC10Coverage.Covered files table e.image e.card ∧
      CodeC10Receipt.Witness (SourceAudit.fromModel run.d run.m run.ticks)
        a.ticket left.length e.card site b row.op ∧
      CodePublicFrame.Matches run.d.resolve row.op (CodeC10Events.service e) := by
  obtain ⟨l,call,r,left,right,u,v,t,a,req,site,b,e,rc,paid,hit,bound,same,valid,covered,witness,
    frame,_⟩ := h
  obtain ⟨secure,first⟩ := charged seen coherent ok rc paid
  exact ⟨l,call,r,left,right,u,v,t,a,req,site,b,e,rc,secure,first,hit,bound,same,valid,covered,
    witness,frame⟩

end SoraSwap.FirstCustody
