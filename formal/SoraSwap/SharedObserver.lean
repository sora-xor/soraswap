/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SignerTimeline

/-!
Different signer profiles may use the same signing credential. Their
history entries keep the original index, decoder and signing context.
The ideal observer also recognizes keys and signatures under any index
for the same secret. Passwords keep their own identity space. Equality
of secrets is a semantic relation, never a request to export key bytes.
-/
namespace SoraSwap.SharedObserver
open SignerIsolation (Bytes Item Known)
open SignerTimeline (Event Population Offers world)
open CanonicalRequest (Accepted signed)

def Same (p : Population) (i j : Nat) : Prop := p.secret i = p.secret j

variable {p : Population} {xs ys : List (Event p)} {i j k id : Nat} {m : Bytes} {item : Item}

/-- Close the observations from all the original labelled public and
    wire projections under credential sharing and ideal deduction. -/
inductive Pooled (xs : List (Event p)) : Item → Prop where
  | base {a : Item} (seen : Known (world xs) a) : Pooled xs a
  | useKey {k j : Nat} (same : Same p k j) (seen : Pooled xs (.key j)) : Pooled xs (.key k)
  | useSignature {k j : Nat} {m : Bytes} (same : Same p k j) (seen : Pooled xs (.signature j m)) :
      Pooled xs (.signature k m)
  | pair {a b : Item} (left : Pooled xs a) (right : Pooled xs b) : Pooled xs (.pair a b)
  | left {a b : Item} (seen : Pooled xs (.pair a b)) : Pooled xs a
  | right {a b : Item} (seen : Pooled xs (.pair a b)) : Pooled xs b
  | sign {k : Nat} (m : Bytes) (seen : Pooled xs (.key k)) : Pooled xs (.signature k m)
  | readMessage {k : Nat} {m : Bytes} (seen : Pooled xs (.signature k m)) : Pooled xs (.data m)

def Before (xs : List (Event p)) (i : Nat) (item : Item) : Prop := Pooled (xs.take i) item

/-- Atoms of a pair can originate under unrelated indices. Each
    signature requires its *own* source under an equal credential. -/
def Source (xs : List (Event p)) : Item → Prop
  | .data _ => True
  | .password id => Event.exposePassword id ∈ xs
  | .key k => ∃ j, Same p k j ∧ Event.exposeKey j ∈ xs
  | .signature k m => ∃ j, Same p k j ∧ Known (world xs) (.signature j m)
  | .pair a b => Source xs a ∧ Source xs b

private theorem original (h : Known (world xs) item) : Source xs item := by
  induction item with
  | data => trivial
  | password => exact SignerIsolation.password_iff.mp h
  | key k => exact ⟨k,rfl,SignerIsolation.key_iff.mp h⟩
  | signature k m => exact ⟨k,rfl,h⟩
  | pair _ _ left right => exact ⟨left (.left h),right (.right h)⟩

theorem closure : Pooled xs item ↔ Source xs item := by
  constructor
  · intro seen
    induction seen with
    | base h => exact original h
    | useKey eq _ ih | useSignature eq _ ih =>
      obtain ⟨j,same,event⟩ := ih
      exact ⟨j,Eq.trans eq same,event⟩
    | pair _ _ left right => exact ⟨left,right⟩
    | left _ ih => exact ih.1
    | right _ ih => exact ih.2
    | sign m _ ih =>
      obtain ⟨j,same,event⟩ := ih
      exact ⟨j,same,.sign m (.leakKey j event)⟩
    | readMessage => trivial
  · intro source
    induction item with
    | data => exact .base (.data _)
    | password => exact .base (.leakPassword _ source)
    | key =>
      obtain ⟨j,same,hit⟩ := source
      exact .useKey same (.base (.leakKey j hit))
    | signature =>
      obtain ⟨_,same,seen⟩ := source
      exact .useSignature same (.base seen)
    | pair _ _ left right => exact .pair (left source.1) (right source.2)

theorem key : Before xs i (.key k) ↔ ∃ j, Same p k j ∧ Event.exposeKey j ∈ xs.take i := by
  exact closure

theorem password : Before xs i (.password id) ↔ Event.exposePassword id ∈ xs.take i := by
  exact closure

theorem signature : Before xs i (.signature k m) ↔
    ∃ j, Same p k j ∧ SignerTimeline.Before xs i (.signature j m) := by
  exact closure

theorem arbitrary : (∀ msg, Before xs i (.signature k msg)) ↔
    ∃ j, Same p k j ∧ Event.exposeKey j ∈ xs.take i := by
  constructor
  · intro any
    obtain ⟨j,same,empty⟩ := signature.mp (any [])
    refine ⟨j,same,?_⟩
    rcases SignerIsolation.signature_iff [] |>.mp empty with leak | ⟨r,_,eq⟩ | ⟨x,_,eq⟩
    · exact leak
    · have impossible := Protocol.separate_domains r.network r.target r.networkSize
      rw [← eq] at impossible
      contradiction
    · have impossible := ((Privacy.reaches_signing ..).mp x.reached).2.1
      rw [← eq] at impossible
      contradiction
  · exact fun exposed msg => .sign msg (key.mpr exposed)

/-- One release in the log, regardless of the index used to record it. -/
def Provides (k : Nat) (m : Bytes) (e : Event p) : Prop :=
  ∃ j, Same p k j ∧ Offers j m e

theorem event : Pooled xs (.signature k m) ↔ ∃ e ∈ xs, Provides k m e := by
  rw [closure,Source]
  constructor
  · rintro ⟨j,same,known⟩
    obtain ⟨e,mem,offer⟩ := SignerTimeline.signature.mp known
    exact ⟨e,mem,j,same,offer⟩
  · rintro ⟨e,mem,j,same,offer⟩
    exact ⟨j,same,SignerTimeline.signature.mpr ⟨e,mem,offer⟩⟩

theorem monotone (le : i ≤ j) (a : Item) : Before xs i a → Before xs j a := by
  induction a with
  | data => exact fun _ => .base (.data _)
  | key =>
    rw [key,key]
    rintro ⟨other,same,hit⟩
    exact ⟨other,same,(List.take_sublist_take_left le).subset hit⟩
  | password =>
    rw [password,password]
    exact fun hit => (List.take_sublist_take_left le).subset hit
  | signature =>
    rw [signature,signature]
    rintro ⟨other,same,hit⟩
    exact ⟨other,same,SignerTimeline.monotone le _ hit⟩
  | pair _ _ left right => exact fun seen => .pair (left (.left seen)) (right (.right seen))

theorem future (xs ys zs : List (Event p)) (early : i ≤ xs.length) (a : Item) :
    Before (xs ++ ys) i a ↔ Before (xs ++ zs) i a := by
  simp only [Before,List.take_append_of_le_length early]

private theorem earliest (hit : ∃ e ∈ xs, Provides k m e) :
    ∃ l e r, xs = l ++ e :: r ∧ Provides k m e ∧ ¬ Pooled l (.signature k m) := by
  induction xs with
  | nil => simp at hit
  | cons a xs ih =>
    by_cases offers : Provides k m a
    · exact ⟨[],a,xs,rfl,offers,by simp [event]⟩
    obtain ⟨e,mem,proof⟩ := hit
    have seen := (List.mem_cons.mp mem).resolve_left fun h => offers (h ▸ proof)
    obtain ⟨l,b,r,eq,why,no⟩ := ih ⟨e,seen,proof⟩
    refine ⟨a :: l,b,r,by rw [eq]; rfl,why,?_⟩
    rw [event] at no ⊢
    rintro ⟨c,hc,prior⟩
    rcases List.mem_cons.mp hc with rfl | old
    · exact offers prior
    · exact no ⟨_,old,prior⟩

/-- The first observation across the whole credential class explains all
    the prefixes at which its signature can be obtained, even after leaks. -/
theorem first (seen : Before xs i (.signature k m)) :
    ∃ l e r, xs = l ++ e :: r ∧ l.length < i ∧ Provides k m e ∧
      ∀ t, Before xs t (.signature k m) ↔ l.length < t := by
  obtain ⟨a,ha,why⟩ := event.mp seen
  obtain ⟨l,e,r,split,release,no⟩ := earliest ⟨a,List.take_subset i xs ha,why⟩
  have threshold (t : Nat) : Before xs t (.signature k m) ↔ l.length < t := by
    rw [Before,split,event]
    constructor
    · rintro ⟨b,hit,proof⟩
      apply Nat.lt_of_not_le
      intro le
      rw [List.take_append_of_le_length le] at hit
      exact no (event.mpr ⟨b,List.take_subset t l hit,proof⟩)
    · intro later
      refine ⟨e,?_,release⟩
      rw [List.take_append]
      apply List.mem_append_right
      obtain ⟨_,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show t - l.length ≠ 0 by omega)
      rw [eq]
      exact List.mem_cons_self
  exact ⟨l,e,r,split,(threshold i).mp seen,release,threshold⟩

/-- Fix only the exposure and releases made under matching credentials.
    Profiles using other credentials may change freely. -/
def Relevant (k : Nat) : Event p → Prop
  | .send j _ | .detached j _ | .exposeKey j => Same p k j
  | .exposePassword _ => False

theorem independent (agree : ∀ e, Relevant k e → (e ∈ xs.take i ↔ e ∈ ys.take j)) (msg : Bytes) :
    Before xs i (.signature k msg) ↔ Before ys j (.signature k msg) := by
  have only (e : Event p) (why : Provides k msg e) : Relevant k e := by
    rcases why with ⟨other,same,rfl | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩⟩ <;> exact same
  rw [Before,Before,event,event]
  exact ⟨fun ⟨e,h,w⟩ => ⟨e,(agree e (only e w)).mp h,w⟩,
    fun ⟨e,h,w⟩ => ⟨e,(agree e (only e w)).mpr h,w⟩⟩

def index : Event p → Option Nat
  | .send k _ | .detached k _ | .exposeKey k => some k
  | .exposePassword _ => none

def Merged (xs : List (Event p)) (k : Nat) : Prop :=
  ∀ e ∈ xs, Relevant k e → index e = some k

/-- The original observer is recovered for this profile if the prefix
    uses its index consistently. No uniqueness assumption on unused
    profiles or future events is necessary. -/
theorem distinct (unique : Merged (xs.take i) k) :
    (Before xs i (.key k) ↔ SignerTimeline.Before xs i (.key k)) ∧
    ∀ msg, Before xs i (.signature k msg) ↔ SignerTimeline.Before xs i (.signature k msg) := by
  refine ⟨⟨?_,Pooled.base⟩,fun msg => ⟨?_,Pooled.base⟩⟩
  · intro known
    obtain ⟨j,same,hit⟩ := key.mp known
    have eq : j = k := Option.some.inj (unique _ hit same)
    subst j
    exact .leakKey _ hit
  · intro known
    obtain ⟨e,hit,j,same,offers⟩ := event.mp known
    have eq : j = k := by
      rcases offers with rfl | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ <;> exact Option.some.inj (unique _ hit same)
    subst j
    exact SignerTimeline.signature.mpr ⟨e,hit,offers⟩

/-- Compare the actual signed bytes even when the profile hash functions
    differ. An isolated transaction signature cannot sign a framed request. -/
private theorem request_at (sha : Bytes → Bytes) (r : Accepted) :
    Known (world xs) (.signature j (signed sha r.val)) ↔
      Event.exposeKey j ∈ xs ∨ ∃ e, Event.send j e ∈ xs ∧
        signed sha r.val = signed (p.sha j) e.project.req := by
  rw [SignerIsolation.signature_iff]
  constructor
  · rintro (leak | ⟨req,mem,eq⟩ | ⟨tx,_,eq⟩)
    · exact .inl leak
    · change req ∈ ((xs.filterMap (SignerTimeline.sent j)).map BrowserSubmission.Event.project).map
        SignedCalls.Event.record at mem
      obtain ⟨_,seen,rfl⟩ := List.mem_map.mp mem
      obtain ⟨e,listed,rfl⟩ := List.mem_map.mp seen
      obtain ⟨a,member,entry⟩ := List.mem_filterMap.mp listed
      have hit : a = Event.send j e := by
        cases a with
        | send who x =>
          by_cases h : who = j
          · subst who
            have hx : x = e := by simpa [SignerTimeline.sent] using entry
            rw [hx]
          · simp [SignerTimeline.sent,h] at entry
        | _ => contradiction
      exact .inr ⟨e,hit ▸ member,eq.trans e.project.message⟩
    · have size := ((Privacy.reaches_signing ..).mp tx.reached).2.1
      exact False.elim (CanonicalRequest.distinct_from_transaction r.property sha size eq)
  · rintro (leak | ⟨e,mem,eq⟩)
    · exact .inl leak
    · have hit : e ∈ xs.filterMap (SignerTimeline.sent j) :=
        List.mem_filterMap.mpr ⟨_,mem,by simp [SignerTimeline.sent]⟩
      exact .inr (.inl ⟨e.project.record,
        List.mem_map.mpr ⟨e.project,List.mem_map.mpr ⟨e,hit,rfl⟩,rfl⟩,
        eq.trans e.project.message.symm⟩)

theorem shared_request (sha : Bytes → Bytes) (r : Accepted) :
    Before xs i (.signature k (signed sha r.val)) ↔
      Before xs i (.key k) ∨ ∃ j, Same p k j ∧ ∃ e, Event.send j e ∈ xs.take i ∧
        signed sha r.val = signed (p.sha j) e.project.req := by
  rw [key,signature]
  constructor
  · rintro ⟨j,same,known⟩
    rcases (request_at sha r).mp known with leak | seen
    · exact .inl ⟨j,same,leak⟩
    · exact .inr ⟨j,same,seen⟩
  · rintro (⟨j,same,leak⟩ | ⟨j,same,seen⟩)
    · exact ⟨j,same,(request_at sha r).mpr (.inl leak)⟩
    · exact ⟨j,same,(request_at sha r).mpr (.inr seen)⟩

theorem first_request (sha : Bytes → Bytes) (r : Accepted)
    (seen : Before xs i (.signature k (signed sha r.val))) :
    ∃ l e right j, xs = l ++ e :: right ∧ l.length < i ∧ Same p k j ∧
      (∀ t, Before xs t (.signature k (signed sha r.val)) ↔ l.length < t) ∧
      (e = Event.exposeKey j ∨
        ∃ a, e = Event.send j a ∧ signed sha r.val = signed (p.sha j) a.project.req) := by
  obtain ⟨l,e,right,split,cut,⟨j,same,offered⟩,threshold⟩ := first seen
  refine ⟨l,e,right,j,split,cut,same,threshold,?_⟩
  have one : Known (world [e]) (.signature j (signed sha r.val)) :=
    SignerTimeline.signature.mpr ⟨e,List.mem_cons_self,offered⟩
  rcases (request_at _ r).mp one with leaked | ⟨a,mem,eq⟩
  · exact .inl (List.mem_singleton.mp leaked).symm
  · exact .inr ⟨a,(List.mem_singleton.mp mem).symm,eq⟩

/-- The first source of a submission signature is an exposure or an
    HTTP release at a matching profile. For a release, keep configuration
    disagreement explicit unless the queried hash and field lookups agree. -/
theorem origin (r : Accepted) (sig : String)
    (path : r.val.path = Submission.callPath)
    (attached : p.fields k r.val.body "signature_b64" = some sig)
    (seen : Before xs i (.signature k (signed (p.sha k) r.val))) :
    ∃ l e right j, xs = l ++ e :: right ∧ l.length < i ∧ Same p k j ∧
      (∀ t, Before xs t (.signature k (signed (p.sha k) r.val)) ↔ l.length < t) ∧
      (e = Event.exposeKey j ∨
        (∃ a, e = Event.send j a ∧ signed (p.sha k) r.val = signed (p.sha j) a.project.req) ∧
        (p.sha k r.val.body ≠ p.sha j r.val.body ∨
          p.fields k r.val.body "signature_b64" ≠ p.fields j r.val.body "signature_b64" ∨
          SignerTimeline.Cause j r sig e)) := by
  obtain ⟨l,e,right,j,split,cut,same,threshold,source⟩ := first_request _ r seen
  refine ⟨l,e,right,j,split,cut,same,threshold,?_⟩
  rcases source with leaked | ⟨a,found,eq⟩
  · exact .inl leaked
  refine .inr ⟨⟨a,found,eq⟩,?_⟩
  have one : Known (world [e]) (.signature j (signed (p.sha k) r.val)) :=
    (request_at _ r).mpr (.inr ⟨a,(List.mem_singleton.mpr found.symm),eq⟩)
  by_cases hashes : p.sha k r.val.body = p.sha j r.val.body
  · by_cases codecs : p.fields k r.val.body "signature_b64" = p.fields j r.val.body "signature_b64"
    · have signedHere : signed (p.sha k) r.val = signed (p.sha j) r.val := by
        rw [CanonicalRequest.signed,CanonicalRequest.signed,hashes]
      rw [signedHere] at one
      have localSeen : SignerTimeline.Before [e] 1 (.signature j (signed (p.sha j) r.val)) := one
      obtain ⟨_,b,_,single,_,cause,_⟩ := SignerTimeline.origin r sig path
        (codecs.symm.trans attached) localSeen
      have sameEvent : b ∈ [e] := by rw [single]; simp
      exact .inr (.inr (List.mem_singleton.mp sameEvent ▸ cause))
    · exact .inr (.inl codecs)
  · exact .inl hashes

/-- The detached domain preserves the actual exchange, timing and
    commitment evidence of the first contributing alias. -/
theorem transaction (payload : Bytes)
    (size : (DetachedSigning.Projection.digest p.blake payload).length = 32)
    (seen : Before xs i (.signature k (DetachedSigning.Projection.digest p.blake payload))) :
    ∃ l e right j, xs = l ++ e :: right ∧ l.length < i ∧ Same p k j ∧
      (∀ t, Before xs t (.signature k (DetachedSigning.Projection.digest p.blake payload)) ↔
        l.length < t) ∧
      (e = Event.exposeKey j ∨ ∃ x, SignerTimeline.ExchangeAt j x e ∧ x.draft.scope.Bound ∧
        x.draft.scope.requestedEnv ≠ "" ∧ x.draft.initialAccount = x.selected ∧
        x.draft.outbound = x.selected ∧ x.draft.scope.account = x.selected ∧
        x.draft.scope.network = x.nativeNetwork ∧ x.keyBound ∧ x.feeValid ∧
        x.code = x.artifact ∧ x.canonical = x.arguments ∧
        x.draft.beforeSign < x.draft.expires ∧
        DetachedSigning.Projection.digest p.blake payload =
          DetachedSigning.Projection.digest p.blake x.draft.payload ∧
        (payload = x.localPayload ∨
          (payload ≠ x.localPayload ∧ DetachedSigning.Projection.digest p.blake payload =
            DetachedSigning.Projection.digest p.blake x.localPayload))) := by
  obtain ⟨l,e,right,split,cut,⟨j,same,offered⟩,threshold⟩ := first seen
  have one : SignerTimeline.Before [e] 1
      (.signature j (DetachedSigning.Projection.digest p.blake payload)) :=
    SignerTimeline.signature.mpr ⟨e,List.mem_cons_self,offered⟩
  obtain ⟨_,b,_,single,_,_,source⟩ := SignerTimeline.transaction payload size one
  have sameEvent : b ∈ [e] := by rw [single]; simp
  exact ⟨l,e,right,j,split,cut,same,threshold,List.mem_singleton.mp sameEvent ▸ source⟩

end SoraSwap.SharedObserver
