/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SharedObserver
import SoraSwap.SharedCheck

/-!
Link public comparisons on the full receipt to the ideal observer who
can combine releases across credentials. No equality of hash functions
across profiles or assumption that a public key uniquely names a secret
is needed. The verifier has to use the correct public key for each
credential, including at exposure events.
-/
namespace SoraSwap.SharedSafety
open MultiSigner (Step Call ledger events)
open CanonicalRequest (Accepted signed)
open SignerTimeline (Population Event)
open BrowserSubmission (Delivery Bound)
open SharedObserver (Same Before)
open SharedCheck (Clear accepted cleared)
open PostedHistory (Batch posted batch)

variable {p : Population} {n : Nat} {k j : Nat} {req : Accepted} {s t : Ledger.State n}
  {x : Call n} {xs l r : List (Step p n)}

/-- A one-way requirement on the public directory. -/
def Consistent (p : Population) :=
  ∀ i j, Same p i j → p.verification i = p.verification j

theorem derived (derive : SigningBoundary.Seed → SigningBoundary.Seed)
    (exactKeys : ∀ i, p.verification i = derive (p.secret i)) : Consistent p := by
  intro i j h
  rw [exactKeys,exactKeys,show p.secret i = p.secret j from h]

/-- Only HTTP releases and key exposures participate in the key comparisons.
    Detached messages are in the shorter transaction domain. -/
def Active (es : List (Event p)) (i : Nat) :=
  Event.exposeKey i ∈ es ∨ ∃ e, Event.send i e ∈ es

def Aligned (es : List (Event p)) (i : Nat) :=
  ∀ j, Active es j → Same p i j → p.verification i = p.verification j

def Coherent (es : List (Event p)) :=
  ∀ i, Active es i → Aligned es i

theorem Active.weaken {es fs : List (Event p)} (h : Active es k) (sub : es ⊆ fs) :
    Active fs k := by
  rcases h with h | ⟨e,h⟩
  · exact .inl (sub h)
  · exact .inr ⟨e,sub h⟩

theorem Aligned.restrict {es fs : List (Event p)} (ok : Aligned es k) (sub : fs ⊆ es) :
    Aligned fs k := by
  exact fun j h => ok j (h.weaken sub)

theorem Coherent.restrict {es fs : List (Event p)} (ok : Coherent es) (sub : fs ⊆ es) :
    Coherent fs := by
  exact fun i h => (ok i (h.weaken sub)).restrict sub

theorem Consistent.coherent (ok : Consistent p) (es : List (Event p)) :
    Coherent es := by
  exact fun i _ j _ => ok i j

/-- Even after combining aliases, access to the key or the ability to
    sign arbitrary messages is impossible at every event cutoff. -/
def Protected (xs : List (Step p n)) (k : Nat) :=
  ∀ i, ¬ Before (events xs) i (.key k) ∧
    ¬ ∀ m, Before (events xs) i (.signature k m)

theorem protected_key (directory : Aligned (events xs) k) (good : Clear xs k req) : Protected xs k := by
  intro i
  rw [SharedObserver.key,SharedObserver.arbitrary]
  have secret : ¬ ∃ j, Same p k j ∧ Event.exposeKey j ∈ (events xs).take i := by
    rintro ⟨j,aliasKey,hit⟩
    exact good.clean j (directory j (.inl (List.mem_of_mem_take hit)) aliasKey).symm (List.mem_of_mem_take hit)
  exact ⟨secret,secret⟩

def Released (p : Population) (k : Nat) (req : Accepted) (j : Nat)
    (delivery : Delivery (p.context j)) :=
  Same p k j ∧ p.verification j = p.verification k ∧
  req.val = delivery.sent.req ∧
  signed (p.sha k) req.val = signed (p.sha j) delivery.sent.req ∧
  ∃ sig, Bound delivery sig ∧ p.fields j req.val.body "signature_b64" = some sig

private theorem evidence {ys : List (Event p)} (directory : Aligned (events xs) k) (good : Clear xs k req)
    (subset : ys ⊆ events xs) (same : Same p k j)
    {e : BrowserSubmission.Event (p.context j)} (mem : .send j e ∈ ys)
    (msg : signed (p.sha k) req.val = signed (p.sha j) e.project.req) :
    ∃ d, e = .browser d ∧ Released p k req j d := by
  have keys := (directory j (.inr ⟨e,subset mem⟩) same).symm
  obtain ⟨d,rfl,eq⟩ := good.browser j e (subset mem) keys msg.symm
  obtain ⟨sig,bound⟩ := BrowserSubmission.submitted d
  exact ⟨d,rfl,same,keys,eq,msg,sig,bound,by rw [eq]; exact bound.evidence.signature⟩

/-- Every possible origin, including one seen through another profile,
    must be a complete browser release of the same request. -/
theorem available (directory : Aligned (events xs) k) (good : Clear xs k req) (i : Nat) :
    Before (events xs) i (.signature k (signed (p.sha k) req.val)) ↔
      ∃ j d, Event.send j (.browser d) ∈ (events xs).take i ∧ Released p k req j d := by
  rw [SharedObserver.shared_request]
  constructor
  · rintro (leak | ⟨j,same,e,hit,eq⟩)
    · exact False.elim ((protected_key directory good i).1 leak)
    · obtain ⟨d,rfl,release⟩ := evidence directory good (List.take_subset _ _) same hit eq
      exact ⟨j,d,hit,release⟩
  · rintro ⟨j,d,hit,release⟩
    exact Or.inr ⟨j,release.1,.browser d,hit,release.2.2.2.1⟩

def Earliest (l : List (Step p n)) (k : Nat) (req : Accepted) (j : Nat)
    (d : Delivery (p.context j)) :=
  Released p k req j d ∧
  ∃ left right, events l = left ++ .send j (.browser d) :: right ∧
    ∀ i, Before (events l) i (.signature k (signed (p.sha k) req.val)) ↔ left.length < i

theorem earliest (directory : Aligned (events xs) k) (good : Clear xs k req)
    (subset : events l ⊆ events xs) (origin : SpendAudit.Origin k l req) :
    ∃ j d, Earliest l k req j d := by
  obtain ⟨_,d,left,right,whereAt,_,_,_,cut⟩ := origin
  have seen : Before (events l) (left.length + 1) (.signature k (signed (p.sha k) req.val)) :=
    SharedObserver.signature.mpr ⟨k,rfl,(cut _).mpr (Nat.lt_succ_self _)⟩
  obtain ⟨pre,e,post,j,split,_,aliasKey,threshold,path⟩ :=
    SharedObserver.first_request (p.sha k) req seen
  have mem : e ∈ events l := by rw [split]; simp
  rcases path with rfl | ⟨a,rfl,eq⟩
  · exact False.elim (good.clean _ (directory j (.inl (subset mem)) aliasKey).symm (subset mem))
  · obtain ⟨alias,rfl,sent⟩ := evidence directory good subset aliasKey mem eq
    exact ⟨j,alias,sent,pre,post,split,threshold⟩

/-- Re-reading the very same request with the same decoder determines
    the authority, destination, arguments and detached signature. -/
theorem agreement {a : Delivery (p.context k)} {b : Delivery (p.context j)}
    {sig : String} (codec : ∀ i, p.fields i = BodyCodec.decode)
    (released : Released p k req j b) (direct : req.val = a.sent.req) (bound : Bound a sig) :
    Bound b sig ∧ b.prep.raw.scope.account = a.prep.raw.scope.account ∧
    b.prep.stable.target.address = a.prep.stable.target.address ∧
    b.prep.stable.target.entrypoint = a.prep.stable.target.entrypoint ∧
    b.prep.payload = a.prep.payload ∧
    b.prep.raw.payload = a.prep.raw.payload := by
  obtain ⟨_,_,same,_,sig',other,attached⟩ := released
  have equal : (p.context j).fields b.sent.req.body = (p.context k).fields a.sent.req.body := by
    change p.fields j _ = p.fields k _
    rw [codec,codec,← same,← direct]
  have eq : sig' = sig := Option.some.inj
    (other.evidence.signature.symm.trans ((congrFun equal _).trans bound.evidence.signature))
  subst sig'
  refine ⟨other,Option.some.inj (other.authority.symm.trans ((congrFun equal _).trans bound.authority)),
    Option.some.inj (other.address.symm.trans ((congrFun equal _).trans bound.address)),
    Option.some.inj (other.entry.symm.trans ((congrFun equal _).trans bound.entry)),
    other.payload.symm.trans ((congrFun equal _).trans bound.payload),?_⟩
  have payload := Option.some.inj (other.transaction.symm.trans ((congrFun equal _).trans bound.transaction))
  exact SignatureEncoding.encode_injective payload

def Unused (t : Ledger.State n) (r : List (Step p n)) (k : Nat) (req : Accepted) :=
  ∀ b ∈ posted t r, ∀ j q, b.tag = some (j,q) → p.verification j = p.verification k →
    q ≠ req.val ∧ signed (p.sha j) q ≠ signed (p.sha k) req.val

structure Secure (xs l r : List (Step p n)) (t : Ledger.State n) (k : Nat) (req : Accepted) : Prop where
  clear : Clear xs k req
  privateKey : Protected xs k
  first : ∃ j d, Earliest l k req j d
  all : ∀ i, Before (events xs) i (.signature k (signed (p.sha k) req.val)) ↔
    ∃ j d, Event.send j (.browser d) ∈ (events xs).take i ∧ Released p k req j d
  unused : Unused t r k req

theorem secure (directory : Coherent (events xs)) (ok : accepted s xs = true)
    (loc : xs = l ++ .invoke x :: r)
    (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t)
    (active : x.inv.ops ≠ []) (tag : x.tag = some (k,req)) (origin : SpendAudit.Origin k l req) :
    Secure xs l r t k req := by
  have good := cleared ok loc ran active tag
  have subset : events l ⊆ events xs := by
    rw [loc,show events (l ++ .invoke x :: r) = events l ++ events r by simp [events]]
    exact List.subset_append_left _ _
  have current : Active (events xs) k := by
    obtain ⟨_,d,left,right,eq,_⟩ := origin
    exact .inr ⟨.browser d,subset (by rw [eq]; simp)⟩
  have directory := directory k current
  exact ⟨good,protected_key directory good,earliest directory good subset origin,
    available directory good,fun _ h _ _ other => SharedCheck.no_reuse ok loc ran active tag h other⟩

def accept (users : MultiSigner.Directory) (s : Ledger.State n) (xs : List (Step p n))
    (allow : EffectAudit.Permits n) :=
  accepted s xs && EffectAudit.accept users s xs allow

variable {users : MultiSigner.Directory} {allow : EffectAudit.Permits n}

theorem atCall (directory : Coherent (events xs)) (ok : accept users s xs allow = true)
    (loc : xs = l ++ .invoke x :: r)
    (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t) (active : x.inv.ops ≠ []) :
    ∃ k req, x.tag = some (k,req) ∧ allow k req.val = some x.inv.ops ∧
      SpendAudit.Origin k l req ∧ Secure xs l r t k req := by
  obtain ⟨preflight,approved⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨k,req,tag,ops,origin,_⟩ := EffectAudit.atCall approved loc ran active
  exact ⟨k,req,tag,ops,origin,secure directory preflight loc ran active tag origin⟩

end SoraSwap.SharedSafety
