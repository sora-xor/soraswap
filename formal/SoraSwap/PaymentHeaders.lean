/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.RequestPairs
import SoraSwap.EdHistory

/-!
Compare HTTP signatures for distinct committed invocations under equal
verification keys. Quantify over all recorded browser witnesses for each
request, including the first release via another profile. Multiple legs
within one invocation are not distinct payments for this theorem.
-/
namespace SoraSwap.PaymentHeaders
open SignerTimeline (Population Event)
open MultiSigner (Step Call ledger events)
open CanonicalRequest (Accepted signed)
open PostedHistory (Batch batch posted)
open SharedSafety (Released)
open BrowserSubmission (Delivery)
open Ledger (State)
open RequestPairs (http)
open RequestDigests (All)
open SignatureReuse (Collision)

variable {n : Nat} {p : Population} {s t : State n} {xs l r : List (Step p n)}
  {x : Call n} {b : Batch n} {k m i j : Nat} {req q : Accepted}

def Source (xs : List (Step p n)) (k : Nat) (req : Accepted) (i : Nat)
    (d : Delivery (p.context i)) :=
  Event.send i (.browser d) ∈ events xs ∧ Released p k req i d

theorem direct (loc : xs = l ++ .invoke x :: r)
    (delivered : SharedSeries.Direct l k req) : ∃ d, Source xs k req k d := by
  obtain ⟨d,mem,release⟩ := delivered
  refine ⟨d,?_,release⟩
  rw [loc,show events (l ++ .invoke x :: r) = events l ++ events r by simp [events]]
  exact List.mem_append_left _ mem

theorem earliest (loc : xs = l ++ .invoke x :: r) {d : Delivery (p.context i)}
    (first : SharedSafety.Earliest l k req i d) : Source xs k req i d := by
  obtain ⟨prior,later,split,_⟩ := first.2
  refine ⟨?_,first.1⟩
  rw [loc,show events (l ++ .invoke x :: r) = events l ++ events r by simp [events],split]
  simp

theorem posted_source (history : EdHistory.Report s xs) (hit : b ∈ posted s xs) :
    ∃ (m : Nat) (q : Accepted), b.tag = some (m,q.val) ∧ ∃ d, Source xs m q m d := by
  obtain ⟨l,x,r,t,loc,rfl,ran,active⟩ := EdHistory.occurrence hit
  obtain ⟨m,q,tag,delivery,_⟩ := history.postedCalls l x r t loc ran active
  exact ⟨m,q,by simp [batch,tag],direct loc delivery⟩

theorem message (checked : All (events xs)) {d : Delivery (p.context i)}
    (source : Source xs k req i d) :
    signed (p.sha k) req.val = http d.sent := by
  obtain ⟨_,verified,_⟩ := checked.1 _ _ source.1
  exact source.2.2.2.2.1.trans (RequestDigests.messages verified.inputs).2

def Separated (xs : List (Step p n)) (k : Nat) (req : Accepted) (m : Nat) (q : Accepted) :=
  ∀ i (d : Delivery (p.context i)) j (e : Delivery (p.context j)),
    Source xs k req i d → Source xs m q j e →
    http d.sent ≠ http e.sent ∧
    (d.sent.wire.headers.signature = e.sent.wire.headers.signature →
      Collision (p.verification k) (http d.sent) (http e.sent) d.sent.wire.headers.signature)

theorem separate (checked : All (events xs)) (key : p.verification m = p.verification k)
    (different : signed (p.sha m) q.val ≠ signed (p.sha k) req.val) :
    Separated xs k req m q := by
  intro i d j e left right
  have ne : http d.sent ≠ http e.sent := by
    rw [← message checked left,← message checked right]
    exact Ne.symm different
  refine ⟨ne,?_⟩
  obtain ⟨_,first,_⟩ := checked.1 _ _ left.1
  obtain ⟨_,second,_⟩ := checked.1 _ _ right.1
  obtain ⟨bound,_,a⟩ := RequestPairs.fields first
  obtain ⟨_,_,b⟩ := RequestPairs.fields second
  have same : (p.context j).pk = (p.context i).pk :=
    right.2.2.1.trans (key.trans left.2.2.1.symm)
  intro eq
  rw [same,← eq] at b
  rw [← left.2.2.1]
  exact (SignatureReuse.explain bound a b).resolve_left ne

def Ordered (s : State n) (xs : List (Step p n)) : Prop :=
  ∀ l x r t, xs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t → x.inv.ops ≠ [] →
    ∃ k req, x.tag = some (k,req) ∧ (∃ d, Source xs k req k d) ∧
      ∀ b ∈ posted t r, ∃ (m : Nat) (q : Accepted), b.tag = some (m,q.val) ∧ (∃ d, Source xs m q m d) ∧
        (p.verification m = p.verification k → q.val ≠ req.val ∧ Separated xs k req m q)

theorem ordered (history : EdHistory.Report s xs) (checked : All (events xs)) :
    Ordered s xs := by
  intro l x r t loc ran active
  obtain ⟨k,req,tag,delivery,unique,_⟩ := history.postedCalls l x r t loc ran active
  obtain ⟨d,first⟩ := direct loc delivery
  refine ⟨k,req,tag,⟨d,first⟩,?_⟩
  intro b later
  have hit : b ∈ posted s xs := by
    rw [PostedHistory.occurrence loc ran active]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ later)
  obtain ⟨m,q,other,e,second⟩ := posted_source history hit
  refine ⟨m,q,other,⟨e,second⟩,?_⟩
  intro same
  have aliasKey := (history.aliases m k (.inl ⟨_,second.1⟩) (.inl ⟨_,first.1⟩)).mp same
  obtain ⟨reqNe,msgNe⟩ := unique b later m q.val other aliasKey
  exact ⟨reqNe,separate checked same msgNe⟩

end SoraSwap.PaymentHeaders
