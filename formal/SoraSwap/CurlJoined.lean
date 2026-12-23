/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CurlDelivery

/-!
One observer can receive multiple writes from a protected curl invocation.
Join the actual chunks in delivery order. The scanner saw stdout and stderr
together, followed by headers, followed by the bodies. It need not have
seen an arbitrary subsequence of the outputs side by side.
-/
namespace SoraSwap.CurlJoined
open CurlDelivery (Entry Target Job Trace Delivery Observed targets deliver)
open CurlRelease (Capture Reading)
open CurlRelease.Projection (files outputs release codecs)
open ClientEcho (Credentials utf8)
open ResponseTokens (Codecs)
open Privacy (Bytes)

def select (keep : Target → Bool) (jobs : List Job) : Bytes :=
  jobs.flatMap fun j => if keep j.1 then j.2 else []

/-- Concatenate the emitted chunks of the selected destinations in order. -/
def joined (keep : Target → Bool) (entries : List Entry) : Bytes :=
  select keep (entries.map Entry.emitted)

def streams : Target → Bool
  | .body _ => false
  | .stdout | .stderr => true

def bodies (pick : String → Bool) : Target → Bool
  | .body path => pick path
  | .stdout | .stderr => false

/-- A name-based observer sees one consecutive block of the file jobs.
    This tests the requested paths alone, before any read or write. -/
def Block (pick : String → Bool) (paths : List String) : Prop :=
  ∃ left middle right, paths = left ++ middle ++ right ∧
    (∀ path ∈ left, pick path = false) ∧ (∀ path ∈ middle, pick path = true) ∧
    (∀ path ∈ right, pick path = false)

inductive Audience (paths : List String) : (Target → Bool) → Prop where
  | console : Audience paths streams
  | files {pick} : Block pick paths → Audience paths (bodies pick)

theorem all_bodies (paths : List String) : Audience paths (bodies fun _ => true) := by
  exact .files ⟨[], paths, [], by simp⟩

theorem one_path (path : String) (left right : List String) (n : Nat)
    (before : path ∉ left) (after : path ∉ right) :
    Audience (left ++ List.replicate n path ++ right) (bodies (· == path)) := by
  refine .files ⟨left, _, right, rfl, ?_, ?_, ?_⟩
  · intro p hit
    exact beq_eq_false_iff_ne.mpr (fun eq => before (eq ▸ hit))
  · intro p hit
    exact beq_iff_eq.mpr (List.mem_replicate.mp hit).2
  · intro p hit
    exact beq_eq_false_iff_ne.mpr (fun eq => after (eq ▸ hit))

variable {keep : Target → Bool} {entries : List Entry} {jobs : List Job}
  {user : Nat} {config : FileIdentity.Stamp} {ok : Bool}

/-- Failure stops the writer. Ignoring jobs at unobserved destinations
    therefore gives a prefix even when a write or a close fails. -/
theorem prefix_of_trace (trace : Trace user config jobs entries ok) (keep : Target → Bool) :
    List.IsPrefix (joined keep entries) (select keep jobs) := by
  unfold joined select
  induction trace with
  | finish | denied => exact List.nil_prefix
  | @stop j js e h =>
    have cut := h.2.2.2
    simp only [List.map_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Entry.emitted, h.1]
    cases choice : keep j.1
    · exact List.nil_prefix
    · exact cut.trans (List.prefix_append _ _)
  | next _ eq _ ih =>
    obtain ⟨suffix, same⟩ := ih
    exact ⟨suffix, by simp only [List.map_cons, List.flatMap_cons, eq, List.append_assoc, same]⟩

private theorem select_append (keep : Target → Bool) (xs ys : List Job) :
    select keep (xs ++ ys) = select keep xs ++ select keep ys := by
  exact List.flatMap_append

private theorem constant (keep : Target → Bool) (jobs : List Job) (flag : Bool)
    (all : ∀ target ∈ jobs.map Prod.fst, keep target = flag) :
    select keep jobs = if flag then (jobs.map Prod.snd).flatten else [] := by
  induction jobs with
  | nil => simp [select]
  | cons j js ih =>
    have head := all j.1 (by simp)
    have rest := ih (fun t mem => all t (by simp [mem]))
    rw [show select keep (j :: js) = (if keep j.1 then j.2 else []) ++ select keep js from rfl,
      head, rest]
    cases flag <;> simp

private theorem block_infix {pick : String → Bool} {paths : List String}
    (names : jobs.map Prod.fst = paths.map Target.body) (block : Block pick paths) :
    List.IsInfix (select (bodies pick) jobs) (jobs.map Prod.snd).flatten := by
  obtain ⟨left, middle, right, rfl, before, within, after⟩ := block
  simp only [List.map_append] at names
  obtain ⟨ab, c, rfl, abNames, cNames⟩ := List.map_eq_append_iff.mp names
  obtain ⟨a, b, rfl, aNames, bNames⟩ := List.map_eq_append_iff.mp abNames
  have group {xs : List Job} {ps : List String} {flag : Bool}
      (route : xs.map Prod.fst = ps.map Target.body)
      (selected : ∀ path ∈ ps, pick path = flag) :
      select (bodies pick) xs = if flag then (xs.map Prod.snd).flatten else [] := by
    apply constant
    rw [route]
    intro target hit
    obtain ⟨path, mem, rfl⟩ := List.mem_map.mp hit
    exact selected _ mem
  rw [select_append, select_append, group aNames before, group bNames within, group cNames after]
  simpa only [List.map_append, List.flatten_append, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, List.append_nil] using
    List.infix_append (a.map Prod.snd).flatten (b.map Prod.snd).flatten (c.map Prod.snd).flatten

variable {x : Capture} {d : Delivery} {out : List Bytes}
  {c : Codecs} {k : Credentials} {fd : Option Bytes} {curlOK fanoutOK : Bool}
  {view : Bytes}

theorem selected_capture (audience : Audience d.paths keep)
    (count : (targets d.paths).length = (outputs x).length) :
    List.IsInfix (select keep ((targets d.paths).zip (outputs x)))
      ((files x).map Prod.snd).flatten := by
  have sizes : (d.paths.map Target.body).length = (x.bodies.map Prod.snd).length := by
    simpa [targets, outputs] using count
  let js := (d.paths.map Target.body).zip (x.bodies.map Prod.snd)
  have names : js.map Prod.fst = d.paths.map Target.body := List.map_fst_zip (Nat.le_of_eq sizes)
  have values : js.map Prod.snd = x.bodies.map Prod.snd := List.map_snd_zip (Nat.le_of_eq sizes.symm)
  unfold targets outputs
  rw [List.zip_append sizes, select_append]
  cases audience with
  | console =>
    have skip : select streams js = [] := by
      refine constant streams js false ?_
      rw [names]
      intro target hit
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hit
      rfl
    rw [skip]
    exact ⟨[], x.headers.2 ++ (x.bodies.map Prod.snd).flatten,
      by simp [select, streams, files]⟩
  | files block =>
    have inside := block_infix names block
    rw [values] at inside
    have whole : List.IsInfix (x.bodies.map Prod.snd).flatten ((files x).map Prod.snd).flatten :=
      ⟨x.stdout.2 ++ x.stderr.2 ++ x.headers.2, [], by simp [files]⟩
    simpa [select, bodies, js] using inside.trans whole

/-- The aggregate scan covers the listener's entire sequence of received
    bytes, including any partial final write. A size mismatch emits nothing. -/
theorem cumulative (permit : release c k fd x curlOK fanoutOK = some out)
    (audience : Audience d.paths keep) :
    List.IsInfix (joined keep (deliver d (some out)).2) ((files x).map Prod.snd).flatten := by
  by_cases count : (targets d.paths).length = out.length
  · have first := (prefix_of_trace (CurlDelivery.delivered count) keep).isInfix
    apply first.trans
    rw [CurlRelease.exact_output permit] at count ⊢
    exact selected_capture audience count
  · simp [deliver, count, joined, select]

/-- Any literal substring or complete supported quoted field may cross
    multiple destination boundaries, as well as multiple write calls. -/
theorem observation (permit : release c k fd x curlOK fanoutOK = some out)
    (audience : Audience d.paths keep)
    (seen : Observed (joined keep (deliver d (some out)).2) view) :
    ∃ whole, Reading ((files x).map Prod.snd).flatten whole ∧ List.IsInfix view whole := by
  have inside := cumulative permit audience
  cases seen with
  | literal hit => exact ⟨_, .literal, hit.trans inside⟩
  | quoted hit encoded =>
    exact ⟨_, .quoted (hit.trans inside) encoded, ⟨[], [], by simp⟩⟩

theorem protected_output (permit : release c k fd x curlOK fanoutOK = some out)
    (audience : Audience d.paths keep)
    (seen : Observed (joined keep (deliver d (some out)).2) view) :
    (∀ token, ClientEcho.Covered (codecs c) k token → ¬ List.IsInfix (utf8 token) view) ∧
    (∀ token, ClientEcho.Seed (codecs c) k token → ∀ key,
      SigningKeys.Projection.parse .secret token = some key → CurlRelease.Hidden key view) := by
  obtain ⟨whole, reading, sub⟩ := observation permit audience seen
  obtain ⟨tokens, keys⟩ := (CurlRelease.all_guarded permit).1.2 whole reading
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
    (permit : release c k (read k.login (some (descriptor (some (login,password)))))
      x curlOK fanoutOK = some out)
    (audience : Audience d.paths keep)
    (seen : Observed (joined keep (deliver d (some out)).2) view) :
    k.login = some (login,password) ∧ ¬ List.IsInfix (utf8 password) view := by
  have bound := CurlCredentials.bound (k := k) first later permit
  have valid := CurlCredentials.valid first
  exact ⟨bound.matched.symm, (protected_output permit audience seen).1 _
    ⟨valid.2.1, _, .password bound.matched.symm, .inl rfl⟩⟩

open SignerTimeline (Population)
open CredentialBinding (Derive Uses)
open PrivateHistory (Observation event)

/-- Enrolled private text and the spellings of all checked and idle signers
    are protected in the same observation of the same delivery. -/
theorem protected_history {p : Population} {xs : List (Observation p)} {derive : Derive}
    {idle : List Nat} {text : List String}
    (accepted : PrivateHistory.passed derive xs = true)
    (provided : InlineEnrollment.Provided derive k xs)
    (extra : PrivateCoverage.ready (p := p) (codecs c) k [] idle text = true)
    (permit : release c k fd x curlOK fanoutOK = some out)
    (audience : Audience d.paths keep)
    (seen : Observed (joined keep (deliver d (some out)).2) view) :
    (∀ i, Uses (xs.map event) i ∨ i ∈ idle →
      ∀ word, SignerSpelling.Spelling (p.secret i) word → ¬ List.IsInfix word view) ∧
    (∀ t ∈ text, ∀ u ∈ ResponseTokens.forms (codecs c) t, u ≠ "" → ¬ List.IsInfix (utf8 u) view) := by
  obtain ⟨whole, reading, sub⟩ := observation permit audience seen
  have all := (CurlRelease.released_iff.mp permit).2.1
  constructor
  · intro i use
    have safe := SignerSpelling.history accepted provided extra all use
    exact SignerSpelling.excludes_iff.mp
      (SignerSpelling.substream (SignerSpelling.reading safe reading) sub)
  · have guarded := InlineCurl.guarded (PrivateCoverage.ready_iff.mp extra) all
    exact fun t mem u form nonempty hit =>
      guarded.privateData t mem u form nonempty whole reading (hit.trans sub)

/-- Starting with the actual release decision and any attempted delivery,
    the single-account check supplies the signing inputs. A rejected scan
    cannot have an entry, and no successful final status is required. -/
theorem checked {p : Population} {xs : List (Observation p)} {derive : Derive}
    {idle : List Nat} {text : List String} {e : Entry}
    (accepted : PrivateHistory.passed derive xs = true)
    (account : InlineAccount.check derive k xs = true)
    (extra : PrivateCoverage.ready (p := p) (codecs c) k [] idle text = true)
    (audience : Audience d.paths keep)
    (hit : e ∈ (deliver d (release c k fd x curlOK fanoutOK)).2)
    (seen : Observed (joined keep (deliver d (release c k fd x curlOK fanoutOK)).2) view) :
    (∀ token, ClientEcho.Covered (codecs c) k token → ¬ List.IsInfix (utf8 token) view) ∧
    (∀ i, Uses (xs.map event) i ∨ i ∈ idle →
      CurlRelease.Hidden (p.secret i) view ∧
      ∀ word, SignerSpelling.Spelling (p.secret i) word → ¬ List.IsInfix word view) ∧
    (∀ t ∈ text, ∀ u ∈ ResponseTokens.forms (codecs c) t, u ≠ "" → ¬ List.IsInfix (utf8 u) view) := by
  obtain ⟨out, permit, _⟩ := CurlDelivery.entry hit
  rw [permit] at seen
  have provided : InlineEnrollment.Provided derive k xs := by
    have stable := accepted
    rw [PrivateHistory.split_check, Bool.and_eq_true, PrivateHistory.stable_iff] at stable
    exact ((InlineAccount.check_iff stable.1).mp account).2
  have covered := PrivateCoverage.ready_iff.mp
    ((InlineEnrollment.reduction provided accepted).trans extra)
  obtain ⟨tokens, keys⟩ := protected_output permit audience seen
  obtain ⟨spellings, strings⟩ := protected_history accepted provided extra permit audience seen
  refine ⟨tokens, ?_, strings⟩
  intro i use
  obtain ⟨token, selected, parsed⟩ := covered.2.1 i use
  exact ⟨keys token selected _ parsed, spellings i use⟩

end SoraSwap.CurlJoined
