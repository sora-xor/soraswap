/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SignerAudit

/-!
A closed spending audit for one asset and one account over a complete
mixed history. The permit list and its limits are independent inputs.
Check the actual gross debit of each atomic invocation. No incoming
transfer, including a full refund, replenishes a permit.
-/
namespace SoraSwap.SpendAudit

open MultiSigner (Step Directory Charged events project ledger journal)
open SignedBudget (Charge charges Reuse)
open JointBudget (Books Limits outside incoming spend allowance)
open SignerTimeline (Event Population Before)
open CanonicalRequest (Request signed)
open Ledger (State Asset)

variable {n : Nat} {p : Population}

private def same (r q : Request) : Bool :=
  decide (r.network = q.network ∧ r.method = q.method ∧ r.path = q.path ∧
    r.pairs = q.pairs ∧ r.body = q.body ∧ r.timestamp = q.timestamp ∧ r.nonce = q.nonce)

private theorem same_iff (r q : Request) : same r q = true ↔ r = q := by
  cases r; cases q; simp [same]

def protectedKey (k : Nat) : Event p → Bool
  | .exposeKey j => decide (j ≠ k)
  | _ => true

/-- A release for the same credential and signing message must be a
    browser delivery of the entire request. A matching digest alone is
    insufficient. Detached signatures are excluded by SignerTimeline. -/
def matchesRequest (k : Nat) (r : Request) (e : Event p) : Bool :=
  match SignerTimeline.sent k e with
  | none => true
  | some event =>
    if signed (p.sha k) r = signed (p.sha k) event.project.req then
      match event with
      | .browser d => same r d.sent.req
      | .other _ => false
    else true

private def permit (k : Nat) (es : List (Event p)) (limit : Limits) (book : Books)
    (c : Charge) : Bool :=
  (book k).any (same c.request.val) && decide (c.value ≤ limit k c.request.val) &&
    es.all (matchesRequest k c.request.val)

private def auditKey (a : Asset) (i : Fin n) (s : State n) (xs : List (Step p n))
    (limit : Limits) (book : Books) (k : Nat) : Bool :=
  let cs := charges a i s (project k xs)
  (events xs).all (protectedKey k) &&
    decide (((book k).map (signed (p.sha k))).Nodup) &&
    decide ((cs.map (fun c => signed (p.sha k) c.request.val)).Nodup) &&
    cs.all (permit k (events xs) limit book)

/-- The result discloses one bit. The signer audit covers even refused
    calls. Only positive committed debits consume a permit. -/
def accept (users : Directory) (keys : List Nat) (a : Asset) (i : Fin n)
    (s : State n) (xs : List (Step p n)) (limit : Limits) (book : Books) : Bool :=
  SignerAudit.accept users xs && decide keys.Nodup &&
    decide (outside keys a i (journal s xs) = 0) &&
    keys.all (auditKey a i s xs limit book)

variable {users : Directory} {keys : List Nat} {a : Asset} {i : Fin n} {s : State n}
  {xs l : List (Step p n)} {limit : Limits} {book : Books} {k : Nat} {c : Charge}

private theorem noReplay (sha : CanonicalRequest.Bytes → CanonicalRequest.Bytes)
    {cs : List Charge} (nd : (cs.map (fun c => signed sha c.request.val)).Nodup) :
    ¬ Reuse sha cs := by
  rintro ⟨front,u,middle,v,back,rfl,eq⟩
  rw [List.map_append,List.map_append,List.append_assoc] at nd
  have unique := (List.nodup_append.mp nd).2.1
  simp only [List.map_cons,List.cons_append,List.nodup_cons] at unique
  apply unique.1
  simp [eq]

private theorem permit_iff :
    permit k (events xs) limit book c = true ↔
      (c.request.val ∈ book k ∧ c.value ≤ limit k c.request.val) ∧
      ∀ e ∈ events xs, matchesRequest k c.request.val e = true := by
  simp [permit,List.any_eq_true,same_iff,List.all_eq_true]

/-- For each charged occurrence this is evidence at its own cutoff.
    The boundary refers to all observation cutoffs in the prefix. -/
def Origin (k : Nat) (l : List (Step p n)) (req : CanonicalRequest.Accepted) : Prop :=
  ∃ sig d left right,
    events l = left ++ .send k (.browser d) :: right ∧
    p.fields k req.val.body "signature_b64" = some sig ∧
    req.val = d.sent.req ∧ BrowserSubmission.Bound d sig ∧
    ∀ j, Before (events l) j (.signature k (signed (p.sha k) req.val)) ↔
      left.length < j

theorem originOf {x : MultiSigner.Call n} {r : List (Step p n)}
    {req : CanonicalRequest.Accepted} (valid : MultiSigner.Timed users xs)
    (safe : ∀ e ∈ events xs, protectedKey k e = true)
    (allowed : ∀ e ∈ events xs, matchesRequest k req.val e = true)
    (split : xs = l ++ .invoke x :: r) (tag : x.tag = some (k,req)) : Origin k l req := by
  obtain ⟨path,known,sig,_,_,_,attached,_⟩ := valid l x r split k req tag
  have seen : Before (events l) (events l).length
      (.signature k (signed (p.sha k) req.val)) := by
    rw [Before,List.take_length]
    exact known
  obtain ⟨left,e,right,whereAt,_,cause,cut⟩ :=
    SignerTimeline.origin (p := p) (k := k) req sig path attached seen
  have mem : e ∈ events xs := by
    have eq : events xs = events l ++ events r := by simp [split,events]
    simp [eq,whereAt]
  have exactReq := allowed e mem
  rcases cause with rfl | ⟨event,rfl,sameSig,diff,_⟩ | ⟨other,rfl,eq,_⟩ | ⟨d,rfl,eq,bound⟩
  · have := safe _ mem
    simp [protectedKey] at this
  · simp [matchesRequest,SignerTimeline.sent,sameSig] at exactReq
    cases event with
    | other => contradiction
    | browser d =>
      have eq := (same_iff ..).mp exactReq
      exact False.elim (diff (congrArg Request.body eq))
  · simp [matchesRequest,SignerTimeline.sent,BrowserSubmission.Event.project,
      SignedCalls.Event.req,eq] at exactReq
  · exact ⟨sig,d,left,right,whereAt,attached,eq,bound,cut⟩

/-- Every permit-consuming occurrence has evidence at its own prefix.
    There is no requirement to give a permit to an unrelated release. -/
structure Protected (k : Nat) (a : Asset) (i : Fin n) (s : State n)
    (xs : List (Step p n)) (limit : Limits) (book : Books) : Prop where
  secret : ∀ j, ¬ Before (events xs) j (.key k)
  restricted : ∀ j, ¬ ∀ m, Before (events xs) j (.signature k m)
  permits : ((book k).map (signed (p.sha k))).Nodup
  single : ¬ Reuse (p.sha k) (charges a i s (project k xs))
  evidence : ∀ c ∈ charges a i s (project k xs),
    c.request.val ∈ book k ∧ c.value ≤ limit k c.request.val ∧
    (∃ l, Charged k a i s xs l c) ∧ (∀ l, Charged k a i s xs l c → Origin k l c.request)
  bound : spend a i s xs k ≤ allowance limit book k

private theorem protected_of (valid : MultiSigner.Timed users xs)
    (pass : auditKey a i s xs limit book k = true) :
    Protected k a i s xs limit book := by
  simp only [auditKey,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at pass
  obtain ⟨⟨⟨safe,books⟩,nd⟩,ok⟩ := pass
  have unexposed (j : Nat) : Event.exposeKey k ∉ (events xs).take j := by
    intro seen
    have forbidden := safe _ (List.take_subset _ _ seen)
    simp [protectedKey] at forbidden
  have unique := noReplay _ nd
  refine ⟨fun j h => unexposed j ((SignerTimeline.credentials _ j k 0).1.mp h),
    fun j h => unexposed j ((SignerTimeline.arbitrary _ j k).mp h),
    books,unique,?_,SignedBudget.cover (p.sha k) _ _ unique ?_⟩
  · intro c mem
    obtain ⟨prior,y,posted⟩ := SignedBudget.locate mem
    obtain ⟨l,_,real⟩ := MultiSigner.charged posted
    have covered := (permit_iff.mp (ok c mem)).1
    refine ⟨covered.1,covered.2,⟨l,real⟩,?_⟩
    rintro _ ⟨x,r,_,split,tag,_⟩
    exact originOf valid safe (permit_iff.mp (ok c mem)).2 split tag
  · exact fun c mem => (permit_iff.mp (ok c mem)).1

/-- This counts all incoming credits and includes every debit, even a
    debit followed by an equal credit in the same committed batch. -/
structure Covered (users : Directory) (keys : List Nat) (a : Asset) (i : Fin n)
    (s : State n) (xs : List (Step p n)) (limit : Limits) (book : Books) : Prop where
  routed : MultiSigner.Timed users xs
  distinct : keys.Nodup
  complete : outside keys a i (journal s xs) = 0
  each : ∀ k ∈ keys, Protected k a i s xs limit book
  exactFlow : (ledger s xs).balance a i + (keys.map (spend a i s xs)).sum =
    s.balance a i + incoming a i (journal s xs)
  total : s.balance a i + incoming a i (journal s xs) ≤
    (ledger s xs).balance a i + (keys.map (allowance limit book)).sum

theorem sound (pass : accept users keys a i s xs limit book = true) :
    Covered users keys a i s xs limit book := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    SignerAudit.accept_iff] at pass
  obtain ⟨⟨⟨valid,unique⟩,closed⟩,ok⟩ := pass
  have each := fun k (seen : k ∈ keys) => protected_of valid (ok k seen)
  have flow := JointBudget.balance keys unique a i s xs
  rw [closed,Nat.add_zero] at flow
  refine ⟨valid,unique,closed,each,flow,?_⟩
  rw [← flow]
  apply Nat.add_le_add_left
  clear ok flow unique closed
  induction keys with
  | nil => exact Nat.le_refl _
  | cons k keys ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (each k List.mem_cons_self).bound
      (ih (fun j mem => each j (List.mem_cons_of_mem _ mem)))

private theorem journalPrefix (l r : List (Step p n)) (s : State n) :
    ∃ tail, journal s (l ++ r) = journal s l ++ tail := by
  induction l generalizing s with
  | nil => exact ⟨_,rfl⟩
  | cons y l ih =>
    cases y with
    | observe => exact ih s
    | invoke x =>
      simp only [List.cons_append,journal]
      split
      · exact ih s
      · rename_i t _
        obtain ⟨tail,h⟩ := ih t
        exact ⟨tail,by rw [h,List.append_assoc]⟩

private theorem collectPrefix (l r : List (SignedHistory.Call n)) (s : State n) :
    ∃ tail, SignedBudget.collect a i s (l ++ r) = SignedBudget.collect a i s l ++ tail := by
  induction l generalizing s with
  | nil => exact ⟨_,rfl⟩
  | cons x l ih =>
    simp only [List.cons_append,SignedBudget.collect]
    split
    · exact ih s
    · rename_i t _
      obtain ⟨tail,h⟩ := ih t
      refine ⟨tail,?_⟩
      rw [h]
      cases x.tag <;> simp
      split <;> rfl

/-- An audit that passes cannot hide a bad prefix behind later approvals,
    refunds, rejected retries or new deposits. -/
theorem accept_prefix {r : List (Step p n)} (pass : accept users keys a i s (l ++ r) limit book = true) :
    accept users keys a i s l limit book = true := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    SignerAudit.accept_iff] at pass ⊢
  obtain ⟨⟨⟨valid,unique⟩,closed⟩,ok⟩ := pass
  refine ⟨⟨⟨?_,unique⟩,?_⟩,?_⟩
  · intro left x right split
    apply valid left x (right ++ r)
    rw [split,List.append_assoc,List.cons_append]
  · obtain ⟨tail,append⟩ := journalPrefix l r s
    rw [append] at closed
    simp only [outside,List.map_append,List.sum_append] at closed ⊢
    omega
  · intro k seen
    have checked := ok k seen
    have es : events (l ++ r) = events l ++ events r := by simp [events]
    have later : ∃ tail, charges a i s (project k (l ++ r)) =
        charges a i s (project k l) ++ tail := by
      have eq : TimedHistory.calls (project k (l ++ r)) =
          TimedHistory.calls (project k l) ++ TimedHistory.calls (project k r) := by
        simp [TimedHistory.calls,project]
      unfold charges
      rw [eq]
      exact collectPrefix _ _ _
    obtain ⟨tail,append⟩ := later
    simp only [auditKey,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
      es,append,List.map_append] at checked ⊢
    obtain ⟨⟨⟨safe,books⟩,nd⟩,allowed⟩ := checked
    refine ⟨⟨⟨fun e mem => safe e (List.mem_append_left _ mem),books⟩,
      (List.nodup_append.mp nd).1⟩,?_⟩
    intro c mem
    have yes := allowed c (List.mem_append_left _ mem)
    simp only [permit,List.all_append,Bool.and_eq_true] at yes ⊢
    exact ⟨yes.1,yes.2.1⟩

/-!
A second input format for the spending check. Neither replay function
takes a seed, key pair, browser draft or password. The HTTP requests,
route labels, ledger, host policies and exposure notices are sensitive.
-/
open SignerAudit (Input inputs Hashes Decoders)

private def calls (ys : List (Input n)) :=
  ys.filterMap fun y => match y with
    | .invoke x => some x
    | _ => none

private def posted (s : State n) : List (MultiSigner.Call n) → List (MultiSigner.Row n)
  | [] => []
  | x :: rest =>
    match Ledger.run x.inv.auth s x.inv.ops with
    | none => posted s rest
    | some t => x.inv.ops.map (MultiSigner.Row.mk x.tag x.inv.entry) ++ posted t rest

def unexposed (k : Nat) : Input n → Bool
  | .exposure j => decide (j ≠ k)
  | _ => true

def consistent (sha : Hashes) (k : Nat) (r : Request) : Input n → Bool
  | .release j q browser =>
    if j = k ∧ signed (sha k) r = signed (sha k) q then browser && same r q else true
  | _ => true

private def replayKey (sha : Hashes) (a : Asset) (i : Fin n) (s : State n)
    (ys : List (Input n)) (limit : Limits) (book : Books) (k : Nat) : Bool :=
  let cs := SignedBudget.collect a i s ((calls ys).map (MultiSigner.Call.project k))
  ys.all (unexposed k) &&
    decide (((book k).map (signed (sha k))).Nodup) &&
    decide ((cs.map (fun c => signed (sha k) c.request.val)).Nodup) &&
    cs.all fun c =>
      (book k).any (same c.request.val) && decide (c.value ≤ limit k c.request.val) &&
      ys.all (consistent sha k c.request.val)

def replay (sha : Hashes) (fields : Decoders) (users : Directory) (keys : List Nat)
    (a : Asset) (i : Fin n) (s : State n) (ys : List (Input n))
    (limit : Limits) (book : Books) : Bool :=
  SignerAudit.replay sha fields users ys && decide keys.Nodup &&
    decide (outside keys a i (posted s (calls ys)) = 0) &&
    keys.all (replayKey sha a i s ys limit book)

private theorem charges_eq (xs : List (Step p n)) (k : Nat) :
    (calls (inputs xs)).map (MultiSigner.Call.project k) = TimedHistory.calls (project k xs) := by
  rw [calls,inputs,List.filterMap_filterMap,List.map_filterMap,project,TimedHistory.calls,
    List.filterMap_map]
  congr 1
  funext y
  cases y with
  | invoke => rfl
  | observe e =>
    cases e with
    | send j event => cases event <;> rfl
    | _ => rfl

private theorem posted_eq (s : State n) (xs : List (Step p n)) :
    posted s (calls (inputs xs)) = journal s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | observe e =>
      cases e with
      | send j event => cases event <;> exact ih s
      | _ => exact ih s
    | invoke x =>
      change posted s (x :: calls (inputs ys)) = _
      simp only [posted,journal,ih]
      cases Ledger.run x.inv.auth s x.inv.ops <;> rfl

theorem unexposed_eq (xs : List (Step p n)) (k : Nat) :
    (inputs xs).all (unexposed k) = (events xs).all (protectedKey k) := by
  rw [inputs,events,List.all_filterMap,List.all_filterMap]
  congr 1
  funext y
  cases y with
  | invoke => rfl
  | observe e =>
    cases e with
    | send j event => cases event <;> rfl
    | _ => rfl

theorem consistent_eq (xs : List (Step p n)) (k : Nat) (r : Request) :
    (inputs xs).all (consistent p.sha k r) = (events xs).all (matchesRequest k r) := by
  rw [inputs,events,List.all_filterMap,List.all_filterMap]
  congr 1
  funext y
  cases y with
  | invoke => rfl
  | observe e =>
    cases e with
    | send j event =>
      by_cases h : j = k
      · subst j
        by_cases yes : signed (p.sha k) r = signed (p.sha k) event.project.req <;>
          cases event <;> simp [SignerAudit.projectStep,consistent,matchesRequest,
            SignerTimeline.sent,BrowserSubmission.Event.project,SignedCalls.Event.req] at yes ⊢ <;>
          simp [yes]
      · cases event <;> simp [SignerAudit.projectStep,consistent,matchesRequest,
          SignerTimeline.sent,h]
    | _ => rfl

private theorem replayKey_eq (a : Asset) (i : Fin n) (s : State n) (xs : List (Step p n))
    (limit : Limits) (book : Books) :
    replayKey p.sha a i s (inputs xs) limit book = auditKey a i s xs limit book := by
  funext k
  simp only [replayKey,auditKey,unexposed_eq,charges_eq,charges,consistent_eq]
  rfl

theorem replay_eq (users : Directory) (keys : List Nat) (a : Asset) (i : Fin n)
    (s : State n) (xs : List (Step p n)) (limit : Limits) (book : Books) :
    replay p.sha p.fields users keys a i s (inputs xs) limit book =
    accept users keys a i s xs limit book := by
  rw [replay,SignerAudit.replay_eq,posted_eq,replayKey_eq]
  rfl

/-- Also covers refusals. Even the credentials, password exposures and
    detached signature history may differ between populations. -/
theorem independent {q : Population} {ys : List (Step q n)}
    (hashes : p.sha = q.sha) (fields : p.fields = q.fields)
    (observed : inputs xs = inputs ys) :
    accept users keys a i s xs limit book = accept users keys a i s ys limit book := by
  rw [← replay_eq,← replay_eq,hashes,fields,observed]


def Checked (entries : List AssetAccess.Entry) : Prop :=
  ∀ {n : Nat} {p : Population} (users : Directory) (keys : List Nat)
    (a : Asset) (i : Fin n) (s : State n) (xs : List (Step p n)) (limit : Limits) (book : Books),
    AssetTrace.Mapped entries (MultiSigner.invocations xs) →
    replay p.sha p.fields users keys a i s (inputs xs) limit book = true →
    ∀ l r, xs = l ++ r →
      MultiSigner.Recorded entries users s l ∧ Covered users keys a i s l limit book

theorem checked {entries : List AssetAccess.Entry} (approved : AssetAccess.approved entries) :
    Checked entries := by
  intro n p users keys a i s xs limit book mapped pass l r split
  subst xs
  rw [replay_eq] at pass
  have covered := sound (accept_prefix pass)
  refine ⟨MultiSigner.recorded approved ?_ covered.routed,covered⟩
  intro x mem
  apply mapped x
  simp only [MultiSigner.invocations,List.filterMap_append]
  exact List.mem_append_left _ mem

end SoraSwap.SpendAudit
