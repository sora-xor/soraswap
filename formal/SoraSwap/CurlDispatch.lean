/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CurlJoined
import SoraSwap.CurlPrefixes

/-!
A second scan covers delivery order and each requested filename, including
nonconsecutive occurrences. The targets and bytes used for scanning are
the ones supplied to the writer. Observations stop at a write failure.
-/
namespace SoraSwap.CurlDispatch
open CurlDelivery (Entry Target Job Trace Delivery Observed targets deliver)
open CurlRelease (Capture Reading)
open CurlRelease.Projection (outputs release codecs)
open ClientEcho (Credentials utf8)
open ClientEcho.Projection (passed)
open CurlJoined (select bodies joined)
open ResponseTokens (Codecs)
open Privacy (Bytes)

def every : Target → Bool := fun _ => true
def named (path : String) := bodies (· == path)

def views (paths : List String) := every :: CurlJoined.streams :: paths.eraseDups.map named

def dispatch (paths : List String) (c : Codecs) (k : Credentials) (fd : Option Bytes)
    (x : Capture) (curlOK fanoutOK : Bool) : Option (List Bytes) :=
  (release c k fd x curlOK fanoutOK).bind fun out =>
  let jobs := (targets paths).zip out
  if (targets paths).length == out.length &&
      out.all (CurlPrefixes.guard (codecs c) k) &&
      (views paths).all (fun keep => CurlPrefixes.guard (codecs c) k (select keep jobs))
    then some out else none

variable {c : Codecs} {k : Credentials} {fd : Option Bytes} {x : Capture}
  {curlOK fanoutOK : Bool} {out : List Bytes} {paths : List String}
  {d : Delivery} {view : Bytes} {keep : Target → Bool}

theorem accepted :
    dispatch paths c k fd x curlOK fanoutOK = some out ↔
    release c k fd x curlOK fanoutOK = some out ∧
    (targets paths).length = out.length ∧
    (∀ payload ∈ out, CurlPrefixes.guard (codecs c) k payload = true) ∧
    ∀ keep ∈ views paths,
      CurlPrefixes.guard (codecs c) k (select keep ((targets paths).zip out)) = true := by
  rw [dispatch,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨vals,ok,h⟩
    dsimp only at h
    split at h
    · rename_i good
      cases h
      exact ⟨ok,by simpa [and_assoc] using good⟩
    contradiction
  · rintro ⟨ok,count,each,all⟩
    exact ⟨_,ok,by simpa [count] using And.intro each all⟩

theorem all_outputs (paths : List String) : every ∈ views paths :=
  List.mem_cons_self

theorem both_streams (paths : List String) : CurlJoined.streams ∈ views paths :=
  List.mem_cons_of_mem _ List.mem_cons_self

theorem filename {name : String} (mem : name ∈ paths) : named name ∈ views paths := by
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_map_of_mem (by simpa using mem : name ∈ paths.eraseDups)))

theorem delivery_order (count : (targets paths).length = out.length) :
    select every ((targets paths).zip out) = out.flatten := by
  have all : ∀ jobs : List Job, select every jobs = (jobs.map Prod.snd).flatten := by
    intro jobs
    induction jobs with
    | nil => rfl
    | cons head tail ih => simp [select,every] at ih ⊢; exact ih
  rw [all,List.map_snd_zip (Nat.le_of_eq count.symm)]

/-- Each name selects all of its payloads, in the supplied order. -/
theorem requested (name : String) (payloads : List Bytes) (stdout stderr : Bytes)
    (count : paths.length = payloads.length) :
    select (named name) ((targets paths).zip (payloads ++ [stdout,stderr])) =
      (paths.zip payloads).flatMap (fun j => if j.1 == name then j.2 else []) := by
  induction paths generalizing payloads with
  | nil => cases payloads <;> simp_all [targets,select,named,bodies]
  | cons path rest ih =>
    cases payloads with
    | nil => simp at count
    | cons payload tail =>
      simp only [List.length_cons,Nat.succ.injEq] at count
      specialize ih tail count
      simp [targets,select,named,bodies] at ih ⊢
      rw [ih]

theorem streams (payloads : List Bytes) (stdout stderr : Bytes)
    (count : paths.length = payloads.length) :
    select CurlJoined.streams ((targets paths).zip (payloads ++ [stdout,stderr])) =
      stdout ++ stderr := by
  induction paths generalizing payloads with
  | nil => cases payloads <;> simp_all [targets,select,CurlJoined.streams]
  | cons path rest ih =>
    cases payloads with
    | nil => simp at count
    | cons payload tail =>
      simp only [List.length_cons,Nat.succ.injEq] at count
      simpa [targets,select,CurlJoined.streams] using ih tail count

theorem rejected (d : Delivery)
    (refused : dispatch d.paths c k fd x curlOK fanoutOK = none) :
    deliver d (dispatch d.paths c k fd x curlOK fanoutOK) = (false,[]) := by
  rw [refused]
  rfl

theorem observation (permit : dispatch d.paths c k fd x curlOK fanoutOK = some out)
    (group : keep ∈ views d.paths)
    (seen : Observed (joined keep (deliver d (some out)).2) view) :
    ∃ fs whole, passed (codecs c) k fs = true ∧ Reading ((fs.map Prod.snd).flatten) whole ∧
      List.IsInfix view whole := by
  obtain ⟨_,count,_,all⟩ := accepted.mp permit
  obtain ⟨whole,reading,inside⟩ := seen.scan (CurlJoined.prefix_of_trace
    (CurlDelivery.delivered count) keep)
  have ok := all keep group
  rw [CurlPrefixes.guard,Bool.and_eq_true] at ok
  exact ⟨_,whole,ok.1,by simpa using reading,inside⟩

theorem entry {e : Entry}
    (hit : e ∈ (deliver d (dispatch d.paths c k fd x curlOK fanoutOK)).2) :
    ∃ out, dispatch d.paths c k fd x curlOK fanoutOK = some out ∧
      release c k fd x curlOK fanoutOK = some out ∧
      ∃ payload ∈ out, CurlDelivery.Honest d.user d.config e (e.target,payload) := by
  cases ok : dispatch d.paths c k fd x curlOK fanoutOK with
  | none => simp [ok,deliver] at hit
  | some out =>
    have permit := (accepted.mp ok).1
    rw [ok,← permit] at hit
    obtain ⟨ys,yes,body⟩ := CurlDelivery.entry hit
    rw [permit] at yes
    cases yes
    exact ⟨_,rfl,permit,body⟩

/-- Every prefix of a selected delivery trace passes a fresh scan.
    This includes decodes ending inside a short escape or surrogate pair. -/
theorem joined_prefix (permit : dispatch d.paths c k fd x curlOK fanoutOK = some out)
    (group : keep ∈ views d.paths)
    (seen : List.IsPrefix view (joined keep (deliver d (some out)).2)) :
    passed (codecs c) k [(true,view)] = true := by
  obtain ⟨_,count,_,all⟩ := accepted.mp permit
  have cut := CurlJoined.prefix_of_trace (CurlDelivery.delivered count) keep
  exact CurlPrefixes.initial (all keep group) (seen.trans cut)

theorem individual_prefix {e : Entry}
    (hit : e ∈ (deliver d (dispatch d.paths c k fd x curlOK fanoutOK)).2)
    (seen : List.IsPrefix view e.chunks.flatten) :
    passed (codecs c) k [(true,view)] = true := by
  obtain ⟨_,permit,_,payload,mem,honest⟩ := entry hit
  exact CurlPrefixes.initial ((accepted.mp permit).2.2.1 payload mem)
    (seen.trans honest.2.2.2)

theorem protected_output (permit : dispatch d.paths c k fd x curlOK fanoutOK = some out)
    (group : keep ∈ views d.paths)
    (seen : Observed (joined keep (deliver d (some out)).2) view) :
    (∀ token, ClientEcho.Covered (codecs c) k token → ¬ List.IsInfix (utf8 token) view) ∧
    (∀ token, ClientEcho.Seed (codecs c) k token → ∀ key,
      SigningKeys.Projection.parse .secret token = some key → CurlRelease.Hidden key view) := by
  obtain ⟨fs,whole,pass,reading,sub⟩ := observation permit group seen
  obtain ⟨tokens,keys⟩ := (CurlRelease.scan pass).2.2 whole reading
  refine ⟨fun word covered hit => tokens word covered (hit.trans sub), ?_⟩
  intro token selected key parsed
  obtain ⟨a,b,f,g,h,i⟩ := keys token selected key parsed
  exact ⟨fun hit => a (hit.trans sub), fun hit => b (hit.trans sub),
    fun hit => f (hit.trans sub), fun hit => g (hit.trans sub), fun hit => h (hit.trans sub),
    fun spelling hex hit => i spelling hex (hit.trans sub)⟩

open CurlBinding.Projection (read descriptor)
open CurlCredentials.Projection (Parsed Basic validate)

theorem protected_password {client scan : Parsed} {source reload : Basic} {login password : String}
    (first : validate client.scheme source = some (some (login,password)))
    (later : validate scan.scheme reload = some k.login)
    (permit : dispatch d.paths c k (read k.login (some (descriptor (some (login,password)))))
      x curlOK fanoutOK = some out)
    (group : keep ∈ views d.paths)
    (seen : Observed (joined keep (deliver d (some out)).2) view) :
    k.login = some (login,password) ∧ ¬ List.IsInfix (utf8 password) view := by
  have bound := CurlCredentials.bound (k := k) first later (accepted.mp permit).1
  have valid := CurlCredentials.valid first
  exact ⟨bound.matched.symm,(protected_output permit group seen).1 _
    ⟨valid.2.1, _, .password bound.matched.symm, .inl rfl⟩⟩

open SignerTimeline (Population)
open CredentialBinding (Derive Uses)
open PrivateHistory (Observation event)

/-- A reader may stop at any byte of a single write destination or a
    reviewed concatenation. The invocation must have reached the writer. -/
inductive Slice (paths : List String) (entries : List Entry) : Bytes → Prop where
  | single {e part} : e ∈ entries → List.IsPrefix part e.chunks.flatten → Slice paths entries part
  | group {e keep part} : e ∈ entries → keep ∈ views paths →
      List.IsPrefix part (joined keep entries) → Slice paths entries part

theorem prefix_scan (seen : Slice d.paths (deliver d (dispatch d.paths c k fd x curlOK fanoutOK)).2 view) :
    passed (codecs c) k [(true,view)] = true := by
  cases seen with
  | single hit cut => exact individual_prefix hit cut
  | group hit group cut =>
    obtain ⟨_,permit,_⟩ := entry hit
    rw [permit] at cut
    exact joined_prefix permit group cut

/-- A literal fragment, a fragment of the fresh decode, or a fragment
    of a complete quoted value extracted from the emitted prefix. -/
def Viewed (paths : List String) (entries : List Entry) (view : Bytes) :=
  ∃ part whole, Slice paths entries part ∧ Reading part whole ∧ List.IsInfix view whole

theorem joined_view {entries : List Entry} {e : Entry}
    (group : keep ∈ views paths) (hit : e ∈ entries)
    (seen : Observed (joined keep entries) view) : Viewed paths entries view := by
  have same : List.IsPrefix (joined keep entries) (joined keep entries) := ⟨[],List.append_nil _⟩
  obtain ⟨whole,reading,sub⟩ := seen.scan same
  exact ⟨_,whole,.group hit group same,reading,sub⟩

theorem checked_prefix {p : Population} {xs : List (Observation p)} {derive : Derive}
    {idle : List Nat} {text : List String}
    (history : PrivateHistory.passed derive xs = true)
    (account : InlineAccount.check derive k xs = true)
    (extra : PrivateCoverage.ready (p := p) (codecs c) k [] idle text = true)
    (seen : Viewed d.paths (deliver d (dispatch d.paths c k fd x curlOK fanoutOK)).2 view) :
    (∀ token, ClientEcho.Covered (codecs c) k token → ¬ List.IsInfix (utf8 token) view) ∧
    (∀ i, Uses (xs.map event) i ∨ i ∈ idle →
      CurlRelease.Hidden (p.secret i) view ∧
      ∀ word, SignerSpelling.Spelling (p.secret i) word → ¬ List.IsInfix word view) ∧
    (∀ t ∈ text, ∀ u ∈ ResponseTokens.forms (codecs c) t, u ≠ "" → ¬ List.IsInfix (utf8 u) view) := by
  obtain ⟨part,whole,slice,reading,sub⟩ := seen
  have pass := prefix_scan slice
  have provided : InlineEnrollment.Provided derive k xs := by
    have stable := history
    rw [PrivateHistory.split_check,Bool.and_eq_true,PrivateHistory.stable_iff] at stable
    exact ((InlineAccount.check_iff stable.1).mp account).2
  have covered := PrivateCoverage.ready_iff.mp
    ((InlineEnrollment.reduction provided history).trans extra)
  have actual : Reading ([(true,part)].map Prod.snd).flatten whole := by simpa using reading
  obtain ⟨tokens,keys⟩ := (CurlRelease.scan pass).2.2 whole actual
  refine ⟨fun t selected leak => tokens _ selected (leak.trans sub),?_,?_⟩
  · intro i use
    obtain ⟨token,selected,parsed⟩ := covered.2.1 i use
    have safe := SignerSpelling.history history provided extra pass use
    obtain ⟨a,b,f,g,h,hex⟩ := keys token selected _ parsed
    exact ⟨⟨fun l => a (l.trans sub),fun l => b (l.trans sub),fun l => f (l.trans sub),
      fun l => g (l.trans sub),fun l => h (l.trans sub),fun _ m l => hex _ m (l.trans sub)⟩,
      SignerSpelling.excludes_iff.mp
        (SignerSpelling.substream (SignerSpelling.reading safe actual) sub)⟩
  · have guarded := InlineCurl.guarded (PrivateCoverage.ready_iff.mp extra) pass
    exact fun t mem u form nonempty leak =>
      guarded.privateData t mem u form nonempty whole actual (leak.trans sub)

theorem checked {p : Population} {xs : List (Observation p)} {derive : Derive}
    {idle : List Nat} {text : List String} {e : Entry}
    (history : PrivateHistory.passed derive xs = true)
    (account : InlineAccount.check derive k xs = true)
    (extra : PrivateCoverage.ready (p := p) (codecs c) k [] idle text = true)
    (group : keep ∈ views d.paths)
    (hit : e ∈ (deliver d (dispatch d.paths c k fd x curlOK fanoutOK)).2)
    (seen : Observed (joined keep (deliver d (dispatch d.paths c k fd x curlOK fanoutOK)).2) view) :
    (∀ token, ClientEcho.Covered (codecs c) k token → ¬ List.IsInfix (utf8 token) view) ∧
    (∀ i, Uses (xs.map event) i ∨ i ∈ idle →
      CurlRelease.Hidden (p.secret i) view ∧
      ∀ word, SignerSpelling.Spelling (p.secret i) word → ¬ List.IsInfix word view) ∧
    (∀ t ∈ text, ∀ u ∈ ResponseTokens.forms (codecs c) t, u ≠ "" → ¬ List.IsInfix (utf8 u) view) := by
  exact checked_prefix history account extra (joined_view group hit seen)

end SoraSwap.CurlDispatch
