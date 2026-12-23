/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BrowserKnowledge

/-!
A time-ordered observer for ideal signing. Credential IDs identify distinct
secret values across all applications. Include earlier uses of reused keys
and every exposure. The cutoff counts events, not clock time. A completed
request makes its signatures observable. Include a separate detached event
if its transaction signature was already observable at an earlier point.
-/
namespace SoraSwap.SignerTimeline

open SignerIsolation (World Known Item Bytes)
open DetachedSigning.Projection (digest)
open CanonicalRequest (Accepted signed)

/-- The transaction hash algorithm is shared, as required by Protocol.History.
    Key pairs, HTTP hashing and field codecs are specific to each signer. -/
structure Population where
  blake : Bytes → Bytes
  secret : Nat → SigningBoundary.Seed
  verification : Nat → SigningBoundary.Seed
  sha : Nat → Bytes → Bytes
  json : Nat → Submission.Fields → Bytes
  fields : Nat → Bytes → Submission.Fields

def Population.context (p : Population) (k : Nat) : SignedCalls.Context :=
  ⟨p.secret k,p.verification k,p.blake,p.sha k,p.json k,p.fields k⟩

inductive Event (p : Population)
  | send (k : Nat) (event : BrowserSubmission.Event (p.context k))
  | detached (k : Nat) (x : Protocol.Exchange (digest p.blake))
  | exposeKey (k : Nat)
  | exposePassword (id : Nat)

variable {p : Population} {xs ys : List (Event p)} {k id i j : Nat} {m : Bytes}

def sent (k : Nat) : Event p → Option (BrowserSubmission.Event (p.context k))
  | .send who event => if eq : who = k then some (eq ▸ event) else none
  | _ => none

def detached (k : Nat) : Event p → Option (Protocol.Exchange (digest p.blake))
  | .detached who x => if who = k then some x else none
  | _ => none

def world (xs : List (Event p)) : World (digest p.blake) where
  history k := BrowserSubmission.history (xs.filterMap (sent k)) (xs.filterMap (detached k))
  exposedKey k := .exposeKey k ∈ xs
  exposedPassword id := .exposePassword id ∈ xs

def Before (xs : List (Event p)) (i : Nat) := Known (world (xs.take i))

theorem credentials (xs : List (Event p)) (i k id : Nat) :
    (Before xs i (.key k) ↔ .exposeKey k ∈ xs.take i) ∧
    (Before xs i (.password id) ↔ .exposePassword id ∈ xs.take i) :=
  ⟨SignerIsolation.key_iff, SignerIsolation.password_iff⟩

/-- No modeled application signs a message shorter than a transaction
    digest. Such a signature distinguishes arbitrary signing capability
    from any amount of ordinary observation. -/
theorem arbitrary (xs : List (Event p)) (i k : Nat) :
    (∀ m, Before xs i (.signature k m)) ↔ .exposeKey k ∈ xs.take i := by
  constructor
  · intro any
    rcases SignerIsolation.signature_iff [] |>.mp (any []) with leak | ⟨r,_,eq⟩ | ⟨x,_,eq⟩
    · exact leak
    · have impossible := Protocol.separate_domains r.network r.target r.networkSize
      rw [← eq] at impossible
      contradiction
    · have impossible := ((Privacy.reaches_signing ..).mp x.reached).2.1
      rw [← eq] at impossible
      contradiction
  · exact fun leak m => .sign m (.leakKey _ leak)

private theorem sent_iff {s : BrowserSubmission.Event (p.context k)} :
    s ∈ xs.filterMap (sent k) ↔ .send k s ∈ xs := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e,mem,eq⟩
    cases e with
    | send who event =>
      by_cases same : who = k
      · subst who
        have he : event = s := by simpa [sent] using eq
        exact he ▸ mem
      · simp [sent,same] at eq
    | _ => contradiction
  · intro mem
    exact ⟨_,mem,by simp [sent]⟩

private theorem detached_iff {x : Protocol.Exchange (digest p.blake)} :
    x ∈ xs.filterMap (detached k) ↔ .detached k x ∈ xs := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e,mem,eq⟩
    cases e with
    | detached who event =>
      by_cases same : who = k
      · subst who
        have he : event = x := by simpa [detached] using eq
        exact he ▸ mem
      · simp [detached,same] at eq
    | _ => contradiction
  · intro mem
    exact ⟨_,mem,by simp [detached]⟩

open BrowserKnowledge (messages output)

/-- A test on one original event. Browser messages are computed from its
    released signatures, public fields and network using the signing codecs. -/
def Offers (k : Nat) (m : Bytes) (e : Event p) : Prop :=
  e = .exposeKey k ∨
  (∃ x, e = .detached k x ∧ x.draft.signingMessage = m) ∨
  ∃ s, e = .send k s ∧
    let pair := messages (p.json k) (p.sha k) p.blake (output s)
    pair.1 = m ∨ pair.2 = some m

theorem signature :
    Known (world xs) (.signature k m) ↔ ∃ e ∈ xs, Offers k m e := by
  refine (BrowserKnowledge.signature (c := p.context k) (w := world xs) (k := k) (events := xs.filterMap (sent k))
    (extra := xs.filterMap (detached k)) rfl m).trans ?_
  constructor
  · rintro (leak | tx | ⟨out,seen,msg⟩)
    · exact ⟨_,leak,.inl rfl⟩
    · obtain ⟨x,mem,eq⟩ := List.mem_map.mp tx
      exact ⟨_,detached_iff.mp mem,.inr (.inl ⟨_,rfl,eq⟩)⟩
    · obtain ⟨s,mem,rfl⟩ := List.mem_map.mp seen
      exact ⟨_,sent_iff.mp mem,.inr (.inr ⟨_,rfl,msg⟩)⟩
  · rintro ⟨e,mem,rfl | ⟨x,rfl,msg⟩ | ⟨s,rfl,msg⟩⟩
    · exact .inl mem
    · exact .inr (.inl (List.mem_map.mpr ⟨_,detached_iff.mpr mem,msg⟩))
    · exact .inr (.inr ⟨output s,List.mem_map_of_mem (sent_iff.mpr mem),msg⟩)

/-- Even knowledge of a pair composed from unrelated signers is retained.
    Reordering and repeating releases can affect when, but not whether,
    the observer eventually obtains an item. -/
theorem retain (inc : xs ⊆ ys) (item : Item) :
    Known (world xs) item → Known (world ys) item := by
  induction item with
  | data => exact fun _ => .data _
  | key => rw [SignerIsolation.key_iff,SignerIsolation.key_iff]; exact fun mem => inc mem
  | password => rw [SignerIsolation.password_iff,SignerIsolation.password_iff]; exact fun mem => inc mem
  | signature =>
    rw [signature,signature]
    rintro ⟨e,mem,why⟩
    exact ⟨e,inc mem,why⟩
  | pair _ _ left right => exact fun t => .pair (left (.left t)) (right (.right t))

theorem monotone (le : i ≤ j) (item : Item) : Before xs i item → Before xs j item := by
  apply retain
  rw [← Nat.min_eq_left le, ← List.take_take]
  exact List.take_subset _ _

/-- Any future, including the exposure of every credential, is irrelevant
    to the observer at the cut. The suffixes can have different lengths. -/
theorem future (xs ys zs : List (Event p)) (le : i ≤ xs.length) (item : Item) :
    Before (xs ++ ys) i item ↔ Before (xs ++ zs) i item := by
  simp only [Before,List.take_append_of_le_length le]

private theorem earliest (h : ∃ e ∈ xs, Offers k m e) :
    ∃ l e r, xs = l ++ e :: r ∧ Offers k m e ∧ ¬ Known (world l) (.signature k m) := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hit : Offers k m x
    · exact ⟨[],x,xs,rfl,hit,by simp [signature]⟩
    · obtain ⟨e,mem,why⟩ := h
      have rest : e ∈ xs := (List.mem_cons.mp mem).resolve_left fun eq => hit (eq ▸ why)
      obtain ⟨l,y,r,split,offer,prior⟩ := ih ⟨e,rest,why⟩
      refine ⟨x :: l,y,r,by rw [split]; rfl,offer,?_⟩
      rw [signature] at prior ⊢
      rintro ⟨z,hz,ok⟩
      rcases List.mem_cons.mp hz with rfl | old
      · exact hit ok
      · exact prior ⟨z,old,ok⟩

/-- The witnessing occurrence precedes the cutoff. Its boundary describes
    every cutoff in the whole history, including those after later leaks. -/
theorem first (seen : Before xs i (.signature k m)) :
    ∃ l e r, xs = l ++ e :: r ∧ l.length < i ∧ Offers k m e ∧
      ∀ j, Before xs j (.signature k m) ↔ l.length < j := by
  have eventual := retain (List.take_subset i xs) _ seen
  obtain ⟨l,e,r,split,offer,no⟩ := earliest (signature.mp eventual)
  have threshold (j : Nat) : Before xs j (.signature k m) ↔ l.length < j := by
    rw [Before,split]
    constructor
    · intro observed
      apply Nat.lt_of_not_le
      intro early
      rw [List.take_append_of_le_length early] at observed
      exact no (retain (List.take_subset j l) _ observed)
    · intro late
      refine signature.mpr ⟨e,?_,offer⟩
      rw [List.take_append]
      apply List.mem_append_right
      obtain ⟨d,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show j - l.length ≠ 0 by omega)
      rw [eq]
      exact List.mem_cons_self
  exact ⟨l,e,r,split,(threshold i).mp seen,offer,threshold⟩

/-- A transaction alone cannot account for a framed HTTP signature. -/
theorem request (xs : List (Event p)) (k : Nat) (r : Accepted) :
    Known (world xs) (.signature k (signed (p.sha k) r.val)) ↔
      .exposeKey k ∈ xs ∨ ∃ event, .send k event ∈ xs ∧
        signed (p.sha k) r.val = signed (p.sha k) event.project.req := by
  refine (SignedCalls.known_iff (c := p.context k) (w := world xs) (k := k)
    (events := (xs.filterMap (sent k)).map BrowserSubmission.Event.project)
    (extra := xs.filterMap (detached k)) rfl r).trans ?_
  apply or_congr_right
  constructor
  · rintro ⟨_,mem,msg⟩
    obtain ⟨s,seen,rfl⟩ := List.mem_map.mp mem
    exact ⟨s,sent_iff.mp seen,msg⟩
  · rintro ⟨s,seen,msg⟩
    exact ⟨_,List.mem_map_of_mem (sent_iff.mpr seen),msg⟩

/-- The body collision alternative must involve the very same first
    HTTP release and an identical canonical signing message. -/
def Cause (k : Nat) (r : Accepted) (sig : String) (e : Event p) : Prop :=
  e = .exposeKey k ∨
  (∃ event, e = .send k event ∧
    signed (p.sha k) r.val = signed (p.sha k) event.project.req ∧
    r.val.body ≠ event.project.req.body ∧ p.sha k r.val.body = p.sha k event.project.req.body) ∨
  (∃ s, e = .send k (.other (.call s)) ∧ r.val = s.req ∧ s.Evidence sig) ∨
  ∃ d, e = .send k (.browser d) ∧ r.val = d.sent.req ∧ BrowserSubmission.Bound d sig

/-- Apply submission origin to one event in isolation. Later key exposure,
    replay or reclassification of the same request cannot explain that cut. -/
theorem origin (r : Accepted) (sig : String)
    (path : r.val.path = Submission.callPath)
    (attached : p.fields k r.val.body "signature_b64" = some sig)
    (seen : Before xs i (.signature k (signed (p.sha k) r.val))) :
    ∃ l e right, xs = l ++ e :: right ∧ l.length < i ∧ Cause k r sig e ∧
      ∀ j, Before xs j (.signature k (signed (p.sha k) r.val)) ↔ l.length < j := by
  obtain ⟨l,e,right,split,cut,offer,when⟩ := first seen
  refine ⟨l,e,right,split,cut,?_,when⟩
  have one : Known (world [e]) (.signature k (signed (p.sha k) r.val)) :=
    signature.mpr ⟨_,List.mem_cons_self,offer⟩
  by_cases exposed : .exposeKey k ∈ [e]
  · exact .inl (List.mem_singleton.mp exposed).symm
  have source := ((request [e] k r).mp one).resolve_left exposed
  have atEvent {s} (mem : s ∈ [e].filterMap (sent k)) : e = .send k s :=
    (List.mem_singleton.mp (sent_iff.mp mem)).symm
  rcases BrowserSubmission.origin (c := p.context k) (world := world [e]) (key := k)
      (events := [e].filterMap (sent k)) (extra := [e].filterMap (detached k))
      rfl exposed r sig path attached one with
    ⟨s,mem,different,hash⟩ | ⟨s,mem,eq,evidence⟩ | ⟨d,mem,eq,bound⟩
  · obtain ⟨x,hx,same⟩ := source
    have equal : x = s := by
      have step := (List.mem_singleton.mp hx).trans (atEvent mem)
      cases step
      rfl
    subst x
    exact .inr (.inl ⟨s,atEvent mem,same,different,hash⟩)
  · exact .inr (.inr (.inl ⟨s,atEvent mem,eq,evidence⟩))
  · exact .inr (.inr (.inr ⟨d,atEvent mem,eq,bound⟩))

/-- The exchange must have been released by this occurrence, either
    independently or along with an HTTP request. -/
def ExchangeAt (k : Nat) (x : Protocol.Exchange (digest p.blake)) (e : Event p) : Prop :=
  e = .detached k x ∨ ∃ s, e = .send k s ∧ s.project.transaction = some x

/-- Transaction-sized messages have their own origin, including signing
    even if sending was abandoned. Keep the digest collision alternative. -/
theorem transaction (payload : Bytes) (size : (digest p.blake payload).length = 32)
    (seen : Before xs i (.signature k (digest p.blake payload))) :
    ∃ l e right, xs = l ++ e :: right ∧ l.length < i ∧
      (∀ j, Before xs j (.signature k (digest p.blake payload)) ↔ l.length < j) ∧
      (e = .exposeKey k ∨ ∃ x, ExchangeAt k x e ∧ x.draft.scope.Bound ∧
        x.draft.scope.requestedEnv ≠ "" ∧ x.draft.initialAccount = x.selected ∧
        x.draft.outbound = x.selected ∧ x.draft.scope.account = x.selected ∧
        x.draft.scope.network = x.nativeNetwork ∧ x.keyBound ∧ x.feeValid ∧
        x.code = x.artifact ∧ x.canonical = x.arguments ∧
        x.draft.beforeSign < x.draft.expires ∧
        digest p.blake payload = digest p.blake x.draft.payload ∧
        (payload = x.localPayload ∨
          (payload ≠ x.localPayload ∧ digest p.blake payload = digest p.blake x.localPayload))) := by
  obtain ⟨l,e,right,split,cut,offer,when⟩ := first seen
  refine ⟨l,e,right,split,cut,when,?_⟩
  have one : Known (world [e]) (.signature k (digest p.blake payload)) :=
    signature.mpr ⟨_,List.mem_cons_self,offer⟩
  by_cases exposed : .exposeKey k ∈ [e]
  · exact .inl (List.mem_singleton.mp exposed).symm
  obtain ⟨x,mem,facts⟩ := Protocol.transaction_origin payload size
    (SignerIsolation.own_signature exposed one)
  refine .inr ⟨x,?_,facts⟩
  rcases List.mem_append.mp mem with sentWith | extra
  · obtain ⟨_,used,eq⟩ := List.mem_filterMap.mp sentWith
    obtain ⟨s,here,rfl⟩ := List.mem_map.mp used
    exact .inr ⟨s,(List.mem_singleton.mp (sent_iff.mp here)).symm,eq⟩
  · exact .inl (List.mem_singleton.mp (detached_iff.mp extra)).symm

end SoraSwap.SignerTimeline
