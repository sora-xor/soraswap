/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.JointBudget

/-!
Decide the routing and availability premise for a mixed history. The
per-key result contains one Boolean per tagged invocation. The complete
check returns just one Boolean. The intermediate messages stay local.
-/
namespace SoraSwap.SignerAudit

open MultiSigner (Directory Step Call events signer select)
open SignerTimeline (Population Event)
open CanonicalRequest (Accepted Bytes Request signed)
open AssetAccess (Entry)

variable {p : Population} {n : Nat}

abbrev Hashes := Nat → Bytes → Bytes
abbrev Decoders := Nat → Bytes → Submission.Fields

/-- Private replay data. Retain requests and the host admission functions.
    Drop detached exchanges, password events and the entire signing context. -/
inductive Input (n : Nat) where
  | release (k : Nat) (r : Request) (browser : Bool)
  | exposure (k : Nat)
  | invoke (x : Call n)

def projectStep : Step p n → Option (Input n)
  | .invoke x => some (.invoke x)
  | .observe (.exposeKey k) => some (.exposure k)
  | .observe (.send k (.browser d)) => some (.release k d.sent.req true)
  | .observe (.send k (.other e)) => some (.release k e.req false)
  | .observe _ => none

def inputs (xs : List (Step p n)) := xs.filterMap projectStep

private def binding (fields : Decoders) (users : Directory) (k : Nat) (e : Entry)
    (r : Accepted) : Bool :=
  let f := fields k r.val.body
  decide (r.val.path = Submission.callPath) &&
    (f "signature_b64").isSome &&
    decide (f "authority" = some (users k).account) &&
    match f "contract_address", f "entrypoint" with
    | some address, some method =>
      match (users k).resolve address with
      | some name => decide (e.name = name ++ "." ++ method)
      | none => false
    | _, _ => false

private inductive Fact where
  | exposure
  | release (m : Bytes)
  | use (m : Bytes) (bound : Bool)
  deriving DecidableEq

private def fact (users : Directory) (k : Nat) : Step p n → Option Fact
  | .observe (.send id e) =>
    if id = k then some (.release (signed (p.sha k) e.project.req)) else none
  | .observe (.exposeKey id) => if id = k then some .exposure else none
  | .observe _ => none
  | .invoke x => (select k x.tag).map fun req =>
    .use (signed (p.sha k) req.val) (binding p.fields users k x.inv.entry req)

private def trace (users : Directory) (k : Nat) (xs : List (Step p n)) :=
  xs.filterMap (fact users k)

private def available (prior : List Fact) (m : Bytes) : Bool :=
  decide (Fact.exposure ∈ prior ∨ Fact.release m ∈ prior)

private def scan (prior : List Fact) : List Fact → List Bool
  | [] => []
  | f :: rest =>
    let tail := scan (prior ++ [f]) rest
    match f with
    | .use m ok => (ok && available prior m) :: tail
    | _ => tail

def report (users : Directory) (k : Nat) (xs : List (Step p n)) : List Bool :=
  scan [] (trace users k xs)

private def keys (xs : List (Step p n)) :=
  xs.filterMap fun y => match y with
    | .invoke x => x.tag.map Prod.fst
    | .observe _ => none

def accept (users : Directory) (xs : List (Step p n)) : Bool :=
  (keys xs).eraseDups.all fun k => (report users k xs).all id

variable {users : Directory} {k : Nat} {xs l r : List (Step p n)}

private theorem supply (users : Directory) (k : Nat) (xs : List (Step p n)) (m : Bytes) :
    available (trace users k xs) m = true ↔
    .exposeKey k ∈ events xs ∨ ∃ e, .send k e ∈ events xs ∧
      m = signed (p.sha k) e.project.req := by
  simp only [available,decide_eq_true_eq]
  induction xs with
  | nil => simp [trace,events]
  | cons step xs ih =>
    cases step with
    | invoke x =>
      cases tag : select k x.tag <;> simp [trace,events,fact,tag] at ih ⊢ <;> exact ih
    | observe e =>
      cases e with
      | exposePassword | detached => simpa [events,trace,fact] using ih
      | exposeKey j =>
        by_cases same : j = k
        · subst j; simp [trace,events,fact]
        · simp [trace,events,fact,same,Ne.symm same] at ih ⊢; exact ih
      | send j e =>
        by_cases same : j = k
        · subst j
          simp only [trace,events,List.filterMap_cons,fact,ite_true,List.mem_cons,
            Fact.release.injEq,Event.send.injEq] at ih ⊢
          grind
        · simp [trace,events,fact,same,Ne.symm same] at ih ⊢; exact ih

private theorem routed (users : Directory) (k : Nat) (xs : List (Step p n)) (entry : Entry)
    (req : Accepted) :
    (binding p.fields users k entry req &&
      available (trace users k xs) (signed (p.sha k) req.val)) = true ↔
    SignedHistory.Routed (TimedHistory.channel (signer users k) (events xs)) entry req := by
  rw [Bool.and_eq_true,supply,← SignerTimeline.request]
  simp only [binding,Bool.and_eq_true,decide_eq_true_eq,SignedHistory.Routed,
    TimedHistory.channel,signer,SignerTimeline.Population.context]
  cases p.fields k req.val.body "contract_address" <;>
    cases p.fields k req.val.body "entrypoint" <;> simp
  split <;> simp_all
  cases h : p.fields k req.val.body "signature_b64" <;> simp <;> grind

private def Good (users : Directory) (k : Nat) (l : List (Step p n)) : Step p n → Prop
  | .observe _ => True
  | .invoke x => ∀ req, select k x.tag = some req →
      SignedHistory.Routed (TimedHistory.channel (signer users k) (events l)) x.inv.entry req

private def pass (users : Directory) (k : Nat) (l xs : List (Step p n)) : Prop :=
  (scan (trace users k l) (trace users k xs)).all id = true

private theorem cons (users : Directory) (k : Nat) (l : List (Step p n))
    (s : Step p n) (xs : List (Step p n)) :
    pass users k l (s :: xs) ↔ Good users k l s ∧ pass users k (l ++ [s]) xs := by
  cases s with
  | observe e =>
    cases e with
    | send j _ | exposeKey j =>
      by_cases same : j = k <;> simp [pass,trace,Good,fact,same,scan]
    | detached | exposePassword => simp [pass,trace,Good,List.filterMap_cons,fact]
  | invoke x =>
    cases h : select k x.tag with
    | none => simp [pass,trace,Good,fact,h]
    | some req =>
      have route := routed users k l x.inv.entry req
      simp only [trace] at route
      simp [pass,trace,Good,fact,h,scan,← route,and_assoc]

private theorem pass_iff (users : Directory) (k : Nat) (l xs : List (Step p n)) :
    pass users k l xs ↔
    ∀ a s b, xs = a ++ s :: b → Good users k (l ++ a) s := by
  induction xs generalizing l with
  | nil => simp [pass,trace,scan]
  | cons s xs ih =>
    rw [cons,ih]
    constructor
    · rintro ⟨head,tail⟩ (_|⟨y,a⟩) z b split
      · obtain ⟨rfl,rfl⟩ := List.cons.inj split
        simpa using head
      · obtain ⟨rfl,e⟩ := List.cons.inj split
        simpa using tail a z b e
    · intro all
      refine ⟨by simpa using all [] s xs rfl,?_⟩
      intro a z b e
      simpa using all (s :: a) z b (by rw [e]; rfl)

/-- The per-key verdicts test every tagged occurrence, including
    repeated and rejected calls. -/
theorem report_iff (users : Directory) (k : Nat) (xs : List (Step p n)) :
    (report users k xs).all id = true ↔
    ∀ l x r, xs = l ++ .invoke x :: r → ∀ req, x.tag = some (k,req) →
      SignedHistory.Routed (TimedHistory.channel (signer users k) (events l)) x.inv.entry req := by
  change pass users k [] xs ↔ _
  rw [pass_iff]
  constructor
  · intro all l x r eq req tag
    exact all l (.invoke x) r eq req (MultiSigner.select_iff.mpr tag)
  · intro all l step r eq
    cases step with
    | observe => trivial
    | invoke x =>
      intro req tag
      exact all l x r eq req (MultiSigner.select_iff.mp tag)

/-- The finite check requires no registry of all possible key IDs. -/
theorem accept_iff (users : Directory) (xs : List (Step p n)) :
    accept users xs = true ↔ MultiSigner.Timed users xs := by
  rw [accept,List.all_eq_true]
  constructor
  · intro all l x r eq k req tag
    have mem : k ∈ (keys xs).eraseDups := by simp [keys,eq,tag]
    exact (report_iff users k xs).mp (all k mem) l x r eq req tag
  · intro valid k _
    exact (report_iff users k xs).mpr fun l x r eq req => valid l x r eq k req

/-- Only the selected key's HTTP releases, exposures and tagged
    invocations can influence its per-invocation report. -/
def relevant (k : Nat) : Step p n → Bool
  | .observe (.send id _) | .observe (.exposeKey id) => id == k
  | .observe _ => false
  | .invoke x => x.tag.map Prod.fst == some k

private theorem keep (users : Directory) (k : Nat) (xs : List (Step p n)) :
    trace users k (xs.filter (relevant k)) = trace users k xs := by
  induction xs with
  | nil => rfl
  | cons s rest ih =>
    have absent (skip : relevant k s = false) : fact users k s = none := by
      cases s with
      | observe e => cases e <;> simp [fact,relevant] at skip ⊢ <;> exact skip
      | invoke x =>
        cases h : x.tag with
        | none => simp [fact,h,select]
        | some tag =>
          obtain ⟨id,req⟩ := tag
          simp [relevant,h] at skip
          simp [fact,h,select,skip]
    unfold trace at ih ⊢
    rw [List.filter_cons]
    cases yes : relevant k s <;> simp [List.filterMap_cons,ih]
    rw [absent yes]

/-- Holds for invalid histories as well, even when the two logs have
    different numbers of foreign events before each tagged use. -/
theorem independent {ys : List (Step p n)} (users : Directory)
    (same : xs.filter (relevant k) = ys.filter (relevant k)) :
    report users k xs = report users k ys := by
  unfold report
  rw [← keep users k xs,same,keep]

/-- The only observable size of the per-key verdict list. -/
def attempts (k : Nat) (xs : List (Step p n)) :=
  (keys xs).count k

private theorem count (users : Directory) (k : Nat) (xs : List (Step p n)) (prior : List Fact) :
    (scan prior (trace users k xs)).length = attempts k xs := by
  induction xs generalizing prior with
  | nil => rfl
  | cons s rest ih =>
    simp only [trace,attempts,keys] at ih ⊢
    cases s with
    | observe e =>
      cases e with
      | send j _ | exposeKey j =>
        by_cases eq : j = k <;> simp [fact,eq,scan,ih]
      | detached | exposePassword => exact ih prior
    | invoke x =>
      cases tag : x.tag with
      | none => simp [fact,tag,select,ih]
      | some pair =>
        obtain ⟨id,req⟩ := pair
        by_cases same : id = k
        · subst id
          simp [fact,tag,select,scan,ih]
        · simp [fact,tag,select,ih,same]

theorem length (users : Directory) (k : Nat) (xs : List (Step p n)) :
    (report users k xs).length = attempts k xs := count users k xs []

theorem accepted (ok : accept users xs = true) (k : Nat) :
    report users k xs = List.replicate (attempts k xs) true := by
  have valid := (accept_iff ..).mp ok
  have all := (report_iff users k xs).mpr (fun l x r eq req => valid l x r eq k req)
  apply List.eq_replicate_iff.mpr
  exact ⟨length ..,List.all_eq_true.mp all⟩

/-- The populations, raw credentials, field codecs, directories, bodies
    and ledgers can differ. No equality of keys or key IDs is required. -/
theorem same_accepted {q : Population} {m : Nat} {others : Directory}
    {ys : List (Step q m)} {j : Nat} (ok : accept users xs = true)
    (other : accept others ys = true) (size : attempts k xs = attempts j ys) :
    report users k xs = report others j ys := by
  rw [accepted ok,accepted other,size]

private def visible (sha : Hashes) (fields : Decoders) (users : Directory)
    (k : Nat) : Input n → Option Fact
  | .release j r _ => if j = k then some (.release (signed (sha k) r)) else none
  | .exposure j => if j = k then some .exposure else none
  | .invoke x => (select k x.tag).map fun req =>
    .use (signed (sha k) req.val) (binding fields users k x.inv.entry req)

private def auditKeys (ys : List (Input n)) :=
  ys.filterMap fun y => match y with
    | .invoke x => x.tag.map Prod.fst
    | _ => none

def replay (sha : Hashes) (fields : Decoders) (users : Directory) (ys : List (Input n)) :=
  (auditKeys ys).eraseDups.all fun k =>
    (scan [] (ys.filterMap (visible sha fields users k))).all id

def retain (keep : Nat → Bool) : Input n → Bool
  | .release k _ _ | .exposure k => keep k
  | .invoke _ => true

def tagCovered (keep : Nat → Bool) : Input n → Bool
  | .invoke x => match x.tag with
    | some (k,_) => keep k
    | none => true
  | _ => true

/-- Every tagged attempt must have its key in scope, even if it fails.
    Filtering observations of other keys then preserves both verdicts. -/
theorem filter_replay (sha : Hashes) (fields : Decoders) (users : Directory)
    (keep : Nat → Bool) (ys : List (Input n)) (scope : ys.all (tagCovered keep) = true) :
    replay sha fields users (ys.filter (retain keep)) = replay sha fields users ys := by
  have tags : auditKeys (ys.filter (retain keep)) = auditKeys ys := by
    unfold auditKeys
    rw [List.filterMap_filter]
    congr 1
    funext y
    cases y with
    | invoke => rfl
    | release j _ _ | exposure j => cases h : keep j <;> simp [retain,h]
  have history (k : Nat) (mem : k ∈ (auditKeys ys).eraseDups) :
      (ys.filter (retain keep)).filterMap (visible sha fields users k) =
        ys.filterMap (visible sha fields users k) := by
    have kept : keep k = true := by
      obtain ⟨y,seen,h⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp mem)
      cases y with
      | invoke x =>
        change x.tag.map Prod.fst = some k at h
        obtain ⟨⟨j,req⟩,tag,rfl⟩ := Option.map_eq_some_iff.mp h
        simpa [tagCovered,tag] using List.all_eq_true.mp scope _ seen
      | _ => cases h
    rw [List.filterMap_filter]
    congr 1
    funext y
    cases y with
    | invoke => rfl
    | release j _ _ | exposure j =>
      by_cases same : j = k <;> simp [retain,visible,same,kept]
  rw [replay,replay,tags,Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
  exact forall_congr' fun k => forall_congr' fun mem => by rw [history k mem]

/-- Only the hash, decoder and directory entry for each attempted
    invocation's tag can affect the timing and routing decision. -/
theorem replay_scope {sha sha' : Hashes} {fields fields' : Decoders} {users users' : Directory}
    {keep : Nat → Bool} {ys : List (Input n)} (scope : ys.all (tagCovered keep) = true)
    (same : ∀ k, keep k = true →
      sha k = sha' k ∧ fields k = fields' k ∧ users k = users' k) :
    replay sha fields users ys = replay sha' fields' users' ys := by
  rw [replay,replay,Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
  refine forall_congr' fun k => forall_congr' fun mem => ?_
  have kept : keep k = true := by
    obtain ⟨y,seen,h⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp mem)
    cases y with
    | invoke x =>
      change x.tag.map Prod.fst = some k at h
      obtain ⟨⟨j,req⟩,tag,rfl⟩ := Option.map_eq_some_iff.mp h
      simpa [tagCovered,tag] using List.all_eq_true.mp scope _ seen
    | _ => cases h
  obtain ⟨hash,decode,user⟩ := same k kept
  have eq : (visible sha fields users k : Input n → Option Fact) =
      visible sha' fields' users' k := by
    funext y
    cases y <;> simp only [visible,binding,hash,decode,user]
  rw [eq]

theorem replay_eq (users : Directory) (xs : List (Step p n)) :
    replay p.sha p.fields users (inputs xs) = accept users xs := by
  have tags : auditKeys (inputs xs) = keys xs := by
    rw [auditKeys,inputs,List.filterMap_filterMap,keys]
    congr 1
    funext y
    cases y with
    | invoke => rfl
    | observe e =>
      cases e with
      | send j event => cases event <;> rfl
      | _ => rfl
  have history (k : Nat) :
      (inputs xs).filterMap (visible p.sha p.fields users k) = trace users k xs := by
    rw [inputs,List.filterMap_filterMap,trace]
    congr 1
    funext y
    cases y with
    | invoke => rfl
    | observe e =>
      cases e with
      | send j event => cases event <;> rfl
      | _ => rfl
  simp only [replay,tags,history,accept,report]

/-- Turn a successful finite audit into the timing evidence used by the
    mixed journal and joint spending theorems for an approved plan. -/
def Checked (entries : List Entry) : Prop :=
  ∀ {n : Nat} {p : Population} (users : Directory) (s : Ledger.State n)
    (xs : List (Step p n)), AssetTrace.Mapped entries (MultiSigner.invocations xs) →
    accept users xs = true →
    MultiSigner.Recorded entries users s xs ∧
    (∀ k, MultiSigner.Report entries users k s xs) ∧
    ∀ keys : List Nat, keys.Nodup → ∀ a i limit book,
      (∀ k ∈ keys, SignedBudget.released k (MultiSigner.project k xs) ⊆ book k) →
      JointBudget.Excess keys a i s xs limit book →
      ∃ k ∈ keys, JointBudget.ExceptionFor users a i s xs limit k

theorem checked {entries : List Entry} (ok : AssetAccess.approved entries) :
    Checked entries := by
  intro n p users s xs mapped success
  have valid := (accept_iff ..).mp success
  obtain ⟨recorded,each⟩ := MultiSigner.checked ok users s xs mapped valid
  exact ⟨recorded,each,(JointBudget.checked ok users s xs mapped valid).2⟩

/-- The finite request data used by replay with a common field decoder.
    Exposure events do not consult a profile. Releases use only the hash
    of the released body. The resolver is read at the decoded address. -/
def Reads (sha sha' : Hashes) (fields : Decoders) (users users' : Directory) : Input n → Prop
  | .release k r _ => sha k r.body = sha' k r.body
  | .exposure _ => True
  | .invoke x => ∀ k req, x.tag = some (k,req) →
      sha k req.val.body = sha' k req.val.body ∧
      (users k).account = (users' k).account ∧
      (∀ addr, fields k req.val.body "contract_address" = some addr →
        (users k).resolve addr = (users' k).resolve addr)

theorem replay_reads {sha sha' : Hashes} {fields : Decoders} {users users' : Directory}
    {ys : List (Input n)} (same : ∀ y ∈ ys, Reads sha sha' fields users users' y) :
    replay sha fields users ys = replay sha' fields users' ys := by
  have history (k : Nat) : ys.filterMap (visible sha fields users k) =
      ys.filterMap (visible sha' fields users' k) := by
    induction ys with
    | nil => rfl
    | cons y tail ih =>
      have read := same y (.head _)
      have rest := ih (fun z hz => same z (.tail _ hz))
      have eq : visible sha fields users k y = visible sha' fields users' k y := by
        cases y with
        | exposure => rfl
        | release j r browser =>
          by_cases h : j = k
          · subst j
            simp only [Reads] at read
            simp only [visible,signed,read]
          · simp [visible,h]
        | invoke x =>
          cases tag : select k x.tag with
          | none => simp [visible,tag]
          | some req =>
            obtain ⟨hash,account,resolve⟩ := read k req (MultiSigner.select_iff.mp tag)
            simp only [visible,tag,Option.map_some,signed,hash,binding,account]
            cases addr : fields k req.val.body "contract_address" with
            | none => rfl
            | some a => cases fields k req.val.body "entrypoint" <;> simp only [resolve a addr]
      rw [List.filterMap_cons,List.filterMap_cons,eq,rest]
  simp only [replay,history]

end SoraSwap.SignerAudit
