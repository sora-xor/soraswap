/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BrowserSubmission

/-!
Local deployment selection before the browser calls the native verifier.
Work over the decoded records of one environment and the resolved project
entries. A malformed record for the selected address must fail closed.
The native process can reopen a signer configuration. This module also
covers the choice to invoke it when no transaction is finally sent.
-/
namespace SoraSwap.DeploymentIntent

open CallBudget (Code)
open BrowserSubmission (Preparation Delivery)
open SignedCalls (Context)

structure Deployment where
  filename : String
  environment : String
  address : String
  key : String
  alias : String
  code : Code
  deriving DecidableEq

structure Contract where
  name : String
  alias : String
  artifact : String
  sourceFile : Bool
  sourceSuffix : String
  compiled : Bool
  suffix : String
  deriving DecidableEq

structure Query where
  environment : String
  address : String
  code : Code

structure Choice where
  record : Deployment
  contract : Contract
  deriving DecidableEq

def part (s : List Char) := !s.isEmpty && s.all fun c =>
  ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') || c == '_'

def keyOK (name : String) :=
  let parts := name.toList.splitOn '.'
  decide (2 ≤ parts.length) && parts.all part

def valid (r : Deployment) (environment : String) :=
  keyOK r.key && r.filename == r.key ++ ".deploy.json" && r.environment == environment

def usable (c : Contract) :=
  c.sourceFile && c.sourceSuffix == ".ko" && c.compiled && c.suffix == ".to"

def project (cs : List Contract) :=
  decide (cs.map Contract.name).Nodup && decide (cs.map Contract.artifact).Nodup && cs.all usable

/-- Check cardinality on all address matches, including malformed records.
    Validating a matching malformed record earlier also leads to rejection. -/
def select (ds : List Deployment) (cs : List Contract) (q : Query) : Option Choice := do
  let [r] := ds.filter (fun d => d.address == q.address) | none
  guard (valid r q.environment && r.code == q.code)
  guard (project cs)
  let c ← cs.find? (fun item => item.name == r.key)
  guard (c.alias == r.alias)
  return ⟨r,c⟩

variable {ds : List Deployment} {cs : List Contract} {q : Query} {x : Choice}

private theorem unique {α : Type} {f : α → String} {a b : α} {xs : List α}
    (distinct : (xs.map f).Nodup) (one : a ∈ xs) (two : b ∈ xs) (eq : f a = f b) : a = b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.map_cons,List.nodup_cons] at distinct
    rcases List.mem_cons.mp one with rfl | ha <;> rcases List.mem_cons.mp two with rfl | hb
    · rfl
    · exact False.elim (distinct.1 (List.mem_map.mpr ⟨b,hb,eq.symm⟩))
    · exact False.elim (distinct.1 (List.mem_map.mpr ⟨a,ha,eq⟩))
    · exact ih distinct.2 ha hb

theorem project_iff : project cs = true ↔
    (cs.map Contract.name).Nodup ∧ (cs.map Contract.artifact).Nodup ∧
    ∀ c ∈ cs, usable c = true := by
  simp [project,and_assoc]

private theorem found {c : Contract} {key : String} (ok : project cs = true) :
    cs.find? (fun item => item.name == key) = some c ↔ c ∈ cs ∧ c.name = key := by
  constructor
  · intro eq
    exact ⟨List.mem_of_find?_eq_some eq,by simpa using List.find?_some eq⟩
  · rintro ⟨member,rfl⟩
    cases answer : cs.find? (fun item => item.name == c.name) with
    | none => exact False.elim ((List.find?_eq_none.mp answer) c member (by simp))
    | some row =>
      exact congrArg some (unique (project_iff.mp ok).1
        (List.mem_of_find?_eq_some answer) member (by simpa using List.find?_some answer))

structure Local (ds : List Deployment) (cs : List Contract) (q : Query) (x : Choice) : Prop where
  only : ds.filter (fun d => d.address == q.address) = [x.record]
  key : keyOK x.record.key = true
  filename : x.record.filename = x.record.key ++ ".deploy.json"
  environment : x.record.environment = q.environment
  code : x.record.code = q.code
  manifest : project cs = true
  listed : x.contract ∈ cs
  name : x.contract.name = x.record.key
  alias : x.contract.alias = x.record.alias

theorem selected : select ds cs q = some x ↔ Local ds cs q x := by
  constructor
  · intro ok
    unfold select at ok
    split at ok
    · rename_i r single
      by_cases checked : valid r q.environment && r.code == q.code
      · by_cases loaded : project cs
        · cases hit : cs.find? (fun item => item.name == r.key) with
          | none => simp [guard,checked,loaded,hit] at ok
          | some c =>
            have row := (found loaded).mp hit
            by_cases alias : c.alias = r.alias
            · simp [guard,checked,loaded,hit,alias] at ok
              subst x
              simp [valid] at checked
              exact ⟨single,checked.1.1.1,checked.1.1.2,checked.1.2,checked.2,loaded,
                row.1,row.2,alias⟩
            · simp [guard,checked,loaded,hit,alias] at ok; contradiction
        · simp [guard,checked,loaded] at ok; contradiction
      · simp [guard,checked] at ok; contradiction
    · contradiction
  · intro ok
    have hit := (found ok.manifest).mpr ⟨ok.listed,ok.name⟩
    simp [select,ok.only,valid,ok.key,ok.filename,ok.environment,ok.code,ok.manifest,
      hit,ok.alias,guard]

theorem Local.address (ok : Local ds cs q x) : x.record ∈ ds ∧ x.record.address = q.address := by
  have member : x.record ∈ ds.filter (fun d => d.address == q.address) := by simp [ok.only]
  simpa using member

theorem Local.file (ok : Local ds cs q x) :
    x.contract.sourceFile ∧ x.contract.sourceSuffix = ".ko" ∧
    x.contract.compiled ∧ x.contract.suffix = ".to" := by
  simpa [usable,and_assoc] using (project_iff.mp ok.manifest).2.2 _ ok.listed

theorem Local.owner (ok : Local ds cs q x) (c : Contract) (seen : c ∈ cs) :
    c.artifact = x.contract.artifact ↔ c.name = x.record.key := by
  obtain ⟨names,paths,_⟩ := project_iff.mp ok.manifest
  constructor
  · intro same
    rw [unique paths seen ok.listed same,ok.name]
  · intro same
    rw [unique names seen ok.listed (same.trans ok.name.symm)]

private theorem order {dt : List Deployment} {ct : List Contract}
    (records : ds.Perm dt) (entries : cs.Perm ct) (ok : Local ds cs q x) :
    Local dt ct q x := by
  have one := records.symm.filter (fun d => d.address == q.address)
  rw [ok.only] at one
  obtain ⟨names,paths,files⟩ := project_iff.mp ok.manifest
  exact ⟨List.perm_singleton.mp one,ok.key,ok.filename,ok.environment,ok.code,
    project_iff.mpr ⟨(entries.map _).nodup_iff.mp names,(entries.map _).nodup_iff.mp paths,
      fun c mem => files c (entries.mem_iff.mpr mem)⟩,
    entries.mem_iff.mp ok.listed,ok.name,ok.alias⟩

/-- The directory enumeration order and project dependency ordering cannot
    choose a different file or transform an ambiguous match into a success. -/
theorem invariant {dt : List Deployment} {ct : List Contract}
    (records : ds.Perm dt) (entries : cs.Perm ct) :
    select ds cs q = select dt ct q := by
  cases h : select ds cs q with
  | some x => exact (selected.mpr (order records entries (selected.mp h))).symm
  | none =>
    cases h' : select dt ct q with
    | none => rfl
    | some x =>
      have yes := selected.mpr (order records.symm entries.symm (selected.mp h'))
      rw [h] at yes
      contradiction

/-- The same local directory cannot authorize a changed code or ABI hash
    for the same address. -/
theorem pinned {q' : Query} {y : Choice}
    (first : Local ds cs q x) (later : Local ds cs q' y)
    (address : q.address = q'.address) :
    q.environment = q'.environment ∧ q.code = q'.code ∧ x = y := by
  have row : x.record = y.record := by
    have eq := first.only
    rw [address,later.only] at eq
    simpa using eq.symm
  have same := unique (project_iff.mp first.manifest).1 first.listed later.listed
    (first.name.trans (row ▸ later.name.symm))
  exact ⟨by rw [← first.environment,← later.environment,row],
    by rw [← first.code,← later.code,row],by cases x; cases y; simp_all⟩

open Privacy (reaches passed)
open Privacy.Source (stages)
open DetachedSigning.Projection (digest)

def query (p : Preparation) : Query :=
  ⟨p.raw.scope.requestedEnv,p.target.address,p.stable.code⟩

/-- Reaching the local verification stage is distinct from launching the
    native process. The latter additionally needs a selected artifact.
    Assume permission to mutate and an available helper executable. -/
def invoke (ds : List Deployment) (cs : List Contract) (p : Preparation)
    (hash : List UInt8 → List UInt8) :=
  if reaches (passed hash p.draft) .verify stages then select ds cs (query p) else none

variable {p : Preparation} {hash : List UInt8 → List UInt8}

theorem launch : invoke ds cs p hash = some x ↔
    reaches (passed hash p.draft) .verify stages ∧ Local ds cs (query p) x := by
  unfold invoke
  split <;> simp_all [selected]

/-- These checks precede giving the native helper the configuration path.
    No success or later signing is assumed. -/
theorem launch_scope (called : invoke ds cs p hash = some x) :
    p.raw.scope.Bound ∧ p.raw.scope.requestedEnv ≠ "" ∧
    p.raw.initialAccount = p.raw.scope.account ∧ x.record.environment = p.raw.scope.signerEnv ∧
    p.raw.signingMessage.length = 32 ∧ p.raw.signingMessage = hash p.raw.payload := by
  obtain ⟨prior,ok⟩ := launch.mp called
  simp [stages,reaches,passed,Privacy.Source.denyDraft] at prior
  obtain ⟨bound,env,account⟩ := (Privacy.payload_binding ..).mp ⟨prior.1,prior.2.1⟩
  exact ⟨bound,env,account,ok.environment.trans bound.2.2.2.2.2.1,prior.2.2.1.2⟩

theorem verified (called : invoke ds cs p hash = some x) :
    p.stable.target = p.target ∧ p.raw.beforeVerify < p.stable.created + p.stable.ttl ∧
      ∀ r ∈ p.replies, r.target = p.target ∧ r.code = x.record.code := by
  obtain ⟨prior,localMatch⟩ := launch.mp called
  have need : p.draft.wellFormed ∧ p.draft.simulationMatches ∧
      p.draft.beforeVerify < p.draft.expires := by
    simp [stages,reaches,passed,Privacy.Source.expired] at prior
    grind
  simp only [Preparation.draft,CallBudget.checkedDraft,Bool.and_eq_true,decide_eq_true_eq] at need
  obtain ⟨⟨⟨_,target,created,_,ttl⟩,_⟩,estimate,time⟩ := need
  obtain ⟨_,_,_,matchesAll,_⟩ := CallBudget.simulated estimate
  refine ⟨target,by rwa [ttl,created],?_⟩
  intro r member
  have seen := matchesAll r member
  exact ⟨seen.1,seen.2.1.trans localMatch.code.symm⟩

theorem ambiguous (multiple :
    (ds.filter (fun d => d.address == p.target.address)).length ≠ 1) :
    invoke ds cs p hash = none := by
  cases called : invoke ds cs p hash with
  | none => rfl
  | some choice =>
    have only := (launch.mp called).2.only
    exact False.elim (multiple (congrArg List.length only))

/-- The boolean stands for the native verdict actually returned for
    the selected path. A failed selection never calls the callback. -/
def verdict (ds : List Deployment) (cs : List Contract) (p : Preparation)
    (hash : List UInt8 → List UInt8) (helper : String → Bool) :=
  ((invoke ds cs p hash).map fun approved => helper approved.contract.artifact).getD false

theorem before_key {helper : String → Bool}
    (checked : p.raw.localIntentVerified = verdict ds cs p hash helper)
    (reached : reaches (passed hash p.draft) .sign stages) :
    ∃ x, invoke ds cs p hash = some x ∧ Local ds cs (query p) x ∧
      helper x.contract.artifact = true := by
  have accepted : p.raw.localIntentVerified = true := (CallBudget.signing reached).2.2.2.1
  rw [checked,verdict] at accepted
  cases called : invoke ds cs p hash with
  | none => simp [called] at accepted
  | some x =>
    exact ⟨x,rfl,(launch.mp called).2,by simpa [called] using accepted⟩

theorem no_signature {helper : String → Bool}
    (checked : p.raw.localIntentVerified = verdict ds cs p hash helper)
    (unresolved : select ds cs (query p) = none) :
    reaches (passed hash p.draft) .sign stages = false := by
  apply Bool.eq_false_iff.mpr
  intro reached
  obtain ⟨x,_,ok,_⟩ := before_key checked reached
  rw [selected.mpr ok] at unresolved
  contradiction

variable {c : Context}

/-- Correspondence of the two separately modeled programs. The Python
    intent copies the prepared code hash. Rust computes the artifact
    code hash from its own file read. Neither assumption equates them. -/
structure Source (ds : List Deployment) (cs : List Contract) (d : Delivery c)
    (helper : String → Bool) (fileCode : String → String) : Prop where
  checked : d.prep.raw.localIntentVerified = verdict ds cs d.prep (digest c.blake) helper
  copied : d.exchange.code = d.prep.stable.code.codeHash
  read : ∀ x, invoke ds cs d.prep (digest c.blake) = some x →
    d.exchange.artifact = fileCode x.contract.artifact

theorem delivered {d : Delivery c} {helper : String → Bool} {fileCode : String → String}
    (src : Source ds cs d helper fileCode) :
    ∃ x, Local ds cs (query d.prep) x ∧ helper x.contract.artifact = true ∧
      fileCode x.contract.artifact = x.record.code.codeHash ∧
      c.fields d.sent.req.body "contract_address" = some x.record.address ∧
      c.fields d.sent.req.body "entrypoint" = some d.prep.target.entrypoint ∧
      (∀ r ∈ d.prep.replies, r.target = d.prep.target ∧ r.code = x.record.code) ∧
      d.exchange.selected = d.prep.raw.scope.account ∧
      d.exchange.nativeNetwork = d.prep.raw.scope.network := by
  obtain ⟨x,called,ok,yes⟩ := before_key src.checked ((Privacy.reaches_submission ..).mp d.gates).1
  obtain ⟨target,_,matchesAll⟩ := verified called
  obtain ⟨_,_,_,_,_,code,_⟩ := Privacy.intent_before_signature
    _ _ _ _ _ _ _ _ _ _ _ _ d.exchange.native d.exchange.reached
  obtain ⟨_,evidence⟩ := d.sent.evidence
  have bound := BrowserSubmission.bound evidence
  refine ⟨x,ok,yes,?_,?_,?_,matchesAll,bound.selected,bound.network⟩
  · rw [← src.read x called,← code,src.copied,ok.code]; rfl
  · rw [bound.address,target,ok.address.2]; rfl
  · rw [bound.entry,target]

end SoraSwap.DeploymentIntent
