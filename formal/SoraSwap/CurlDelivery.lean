/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SignerSpelling
import SoraSwap.CurlCredentials

/-!
Protected curl output after the scanner's release decision. Model writes
in destination order, including aborts after a partial write or after the
last write but before close. Trust the sampled file metadata, descriptor
binding and the OS contract that a successful write consumes its reported
prefix. The trace describes emitted bytes, not the later file contents.
-/
namespace SoraSwap.CurlDelivery
open Privacy (Bytes)
open FileIdentity (Stamp)
open CurlRelease (Capture)
open CurlRelease.Projection (release codecs)
open ClientEcho (Credentials utf8)
open ResponseTokens (Codecs)

inductive Target where
  | body (path : String)
  | stdout
  | stderr
  deriving DecidableEq

abbrev Job := Target × Bytes

/-- None represents an open or stat failure. Counts describe consecutive
    writes. A zero, a missing count or an impossible count stops the loop. -/
structure Sample where
  opened : Option Stamp
  truncateOK : Bool
  counts : List Nat
  closeOK : Bool

/-- A file entry records an authorized truncate attempt. A stream entry
    has no stamp. Empty chunks can mean failure before the first byte. -/
structure Entry where
  target : Target
  stamp : Option Stamp
  chunks : List Bytes

def Entry.emitted (e : Entry) : Job := (e.target,e.chunks.flatten)

def targets (paths : List String) := paths.map Target.body ++ [.stdout,.stderr]

def permits (user : Nat) (config fd : Stamp) : Bool :=
  !(fd.kind != 32768 || fd.nlink != 1 || fd.uid != user ||
    (fd.dev == config.dev && fd.ino == config.ino))

def write : List Nat → Bytes → Bool × List Bytes
  | [], raw => (raw.isEmpty,[])
  | n :: ns, raw =>
    if raw.isEmpty then (true,[])
    else if n == 0 || n > raw.length then (false,[])
    else
      let rest := write ns (raw.drop n)
      (rest.1,raw.take n :: rest.2)

def issue (user : Nat) (config : Stamp) (sample : Sample) (job : Job) : Option (Bool × Entry) :=
  let result := write sample.counts job.2
  match job.1 with
  | .body path => do
    let opened ← sample.opened
    if permits user config opened then
      if sample.truncateOK then
        some (result.1 && sample.closeOK,⟨.body path,some opened,result.2⟩)
      else some (false,⟨.body path,some opened,[]⟩)
    else none
  | .stdout | .stderr => some (result.1,⟨job.1,none,result.2⟩)

/-- A write or close failure prevents all later writes. If opening or
    checking a target fails, the target itself has no truncate entry. -/
def run (user : Nat) (config : Stamp) : List Job → List Sample → Bool × List Entry
  | [], _ => (true,[])
  | _ :: _, [] => (false,[])
  | j :: js, s :: ss =>
    match issue user config s j with
    | none => (false,[])
    | some (false,e) => (false,[e])
    | some (true,e) =>
      let rest := run user config js ss
      (rest.1,e :: rest.2)

structure Delivery where
  user : Nat
  config : Stamp
  paths : List String
  samples : List Sample

def deliver (d : Delivery) (decision : Option (List Bytes)) : Bool × List Entry :=
  match decision with
  | none => (false,[])
  | some out =>
    if (targets d.paths).length == out.length then
      run d.user d.config ((targets d.paths).zip out) d.samples
    else (false,[])

def Allowed (user : Nat) (config : Stamp) (e : Entry) : Prop :=
  match e.target with
  | .body _ => ∃ fd, e.stamp = some fd ∧ fd.kind = 32768 ∧ fd.nlink = 1 ∧ fd.uid = user ∧
      (fd.dev ≠ config.dev ∨ fd.ino ≠ config.ino)
  | .stdout | .stderr => e.stamp = none

def Honest (user : Nat) (config : Stamp) (e : Entry) (j : Job) : Prop :=
  e.target = j.1 ∧ Allowed user config e ∧ (∀ part ∈ e.chunks, part ≠ []) ∧
    List.IsPrefix e.chunks.flatten j.2

variable {ns : List Nat} {raw : Bytes} {config fd : Stamp} {user : Nat} {sample : Sample}
  {j : Job} {e : Entry} {done : Bool} {jobs : List Job} {samples : List Sample}

theorem permits_iff :
    permits user config fd = true ↔
      fd.kind = 32768 ∧ fd.nlink = 1 ∧ fd.uid = user ∧
      (fd.dev ≠ config.dev ∨ fd.ino ≠ config.ino) := by
  simp [permits]
  grind

theorem written (ns : List Nat) (raw : Bytes) :
    (∀ part ∈ (write ns raw).2, part ≠ []) ∧
    List.IsPrefix (write ns raw).2.flatten raw ∧
    ((write ns raw).1 = true ↔ (write ns raw).2.flatten = raw) := by
  induction ns generalizing raw with
  | nil =>
    cases raw <;> simp [write]
  | cons n ns ih =>
    rw [write]
    split
    · rename_i empty
      simp_all
    · split
      · rename_i fail
        have h : raw ≠ [] := by simp_all
        simp [Ne.symm h]
      · rename_i ok
        obtain ⟨positive,⟨tail,cut⟩,complete⟩ := ih (raw.drop n)
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
        have nonempty : raw.take n ≠ [] := by
          intro empty
          have len := congrArg List.length empty
          simp only [List.length_take,List.length_nil] at len
          omega
        simp only [List.mem_cons, List.flatten_cons]
        refine ⟨?_,⟨tail,?_⟩,?_⟩
        · rintro part (rfl | mem)
          · exact nonempty
          · exact positive part mem
        · rw [List.append_assoc,cut,List.take_append_drop]
        · rw [complete]
          constructor
          · intro h; rw [h,List.take_append_drop]
          · intro h
            exact List.append_cancel_left (h.trans (List.take_append_drop n raw).symm)

theorem issued (ok : issue user config sample j = some (done,e)) :
    Honest user config e j ∧ (done = true → e.emitted = j) := by
  obtain ⟨target,data⟩ := j
  obtain ⟨pos,cut,complete⟩ := written sample.counts data
  cases target with
  | body path =>
    cases h : sample.opened with
    | none => simp [issue,h] at ok
    | some opened =>
      by_cases guard : permits user config opened = true
      · have valid := permits_iff.mp guard
        cases stage : sample.truncateOK
        · simp [issue,h,guard,stage] at ok
          obtain ⟨rfl,rfl⟩ := ok
          exact ⟨⟨rfl,⟨_,rfl,valid⟩,by simp,by simp⟩,by simp⟩
        · simp [issue,h,guard,stage] at ok
          obtain ⟨rfl,rfl⟩ := ok
          refine ⟨⟨rfl,⟨_,rfl,valid⟩,pos,cut⟩,fun finish => ?_⟩
          simp at finish
          simp [Entry.emitted,complete.mp finish.1]
      · simp [issue,h,guard] at ok
  | stdout | stderr =>
    simp [issue] at ok
    obtain ⟨rfl,rfl⟩ := ok
    refine ⟨⟨rfl,rfl,pos,cut⟩,fun finish => ?_⟩
    simp [Entry.emitted,complete.mp finish]

/-- Earlier destinations are complete. At most the final entry can be
    partial. No later destination receives even a truncate attempt. -/
inductive Trace (user : Nat) (config : Stamp) : List Job → List Entry → Bool → Prop where
  | finish : Trace user config [] [] true
  | denied {j js} : Trace user config (j :: js) [] false
  | stop {j js e} : Honest user config e j → Trace user config (j :: js) [e] false
  | next {j js e es ok} : Honest user config e j → e.emitted = j →
      Trace user config js es ok → Trace user config (j :: js) (e :: es) ok

theorem execution (user : Nat) (config : Stamp) (jobs : List Job) (samples : List Sample) :
    Trace user config jobs (run user config jobs samples).2 (run user config jobs samples).1 := by
  induction jobs generalizing samples with
  | nil => exact .finish
  | cons j js ih =>
    cases samples with
    | nil => exact .denied
    | cons s ss =>
      rw [run]
      split
      · exact .denied
      · rename_i h
        exact .stop (issued h).1
      · rename_i h
        exact .next (issued h).1 ((issued h).2 rfl) (ih ss)

variable {entries : List Entry} {d : Delivery} {out : List Bytes}

theorem Trace.exact (h : Trace user config jobs entries done) (finished : done = true) :
    entries.map Entry.emitted = jobs := by
  induction h with
  | finish => rfl
  | denied | stop => contradiction
  | next _ eq _ ih => rw [List.map_cons,eq,ih finished]

theorem Trace.entry (h : Trace user config jobs entries done) (hit : e ∈ entries) :
    ∃ j ∈ jobs, Honest user config e j := by
  induction h with
  | finish | denied => contradiction
  | stop certified =>
    obtain rfl := List.mem_singleton.mp hit
    exact ⟨_,List.mem_cons_self,certified⟩
  | next certified _ _ ih =>
    rcases List.mem_cons.mp hit with rfl | later
    · exact ⟨_,List.mem_cons_self,certified⟩
    obtain ⟨j,member,valid⟩ := ih later
    exact ⟨j,List.mem_cons_of_mem _ member,valid⟩

theorem delivered (count : (targets d.paths).length = out.length) :
    Trace d.user d.config ((targets d.paths).zip out)
      (deliver d (some out)).2 (deliver d (some out)).1 := by
  simp [deliver,count]
  exact execution _ _ _ _

variable {c : Codecs} {k : Credentials} {fdBytes : Option Bytes} {x : Capture}
  {curlOK fanoutOK : Bool}

theorem entry (hit : e ∈ (deliver d (release c k fdBytes x curlOK fanoutOK)).2) :
    ∃ out, release c k fdBytes x curlOK fanoutOK = some out ∧
      ∃ payload ∈ out, Honest d.user d.config e (e.target,payload) := by
  cases ok : release c k fdBytes x curlOK fanoutOK with
  | none => simp [ok,deliver] at hit
  | some out =>
    rw [ok] at hit
    by_cases count : (targets d.paths).length = out.length
    · obtain ⟨⟨target,raw⟩,member,valid⟩ := (delivered count).entry hit
      have eq : e.target = target := valid.1
      exact ⟨_,rfl,raw,(List.of_mem_zip member).2,eq.symm ▸ valid⟩
    · simp [deliver,count] at hit

theorem successful (completed : (deliver d (release c k fdBytes x curlOK fanoutOK)).1 = true) :
    d.paths.length = x.bodies.length ∧
    (deliver d (release c k fdBytes x curlOK fanoutOK)).2.map Entry.emitted =
      (targets d.paths).zip (x.bodies.map Prod.snd ++ [x.stdout.2,x.stderr.2]) := by
  cases ok : release c k fdBytes x curlOK fanoutOK with
  | none => simp [ok,deliver] at completed
  | some out =>
    rw [ok] at completed
    by_cases count : (targets d.paths).length = out.length
    · rw [← CurlRelease.exact_output ok]
      refine ⟨?_,(delivered count).exact completed⟩
      simpa [targets,CurlRelease.exact_output ok] using count
    · simp [deliver,count] at completed

/-- In particular, identity is checked before the attempt to truncate,
    even if no following write or close succeeds. -/
theorem no_config (hit : e ∈ (deliver d (release c k fdBytes x curlOK fanoutOK)).2)
    (opened : e.stamp = some fd) :
    fd.kind = 32768 ∧ fd.nlink = 1 ∧ fd.uid = d.user ∧
      (fd.dev ≠ d.config.dev ∨ fd.ino ≠ d.config.ino) := by
  obtain ⟨_,_,_,_,_,allowed,_⟩ := entry hit
  cases h : e.target <;> simp [Allowed,h,opened] at allowed
  exact allowed

/-- Select bytes visible at any point within this destination's write,
    even when the writer ultimately fails. A complete encoded value in
    those bytes is also covered. A decoder run on a truncated escape
    need not agree with the decoder run on the complete payload. -/
inductive Observed (sent : Bytes) : Bytes → Prop where
  | literal {part} : List.IsInfix part sent → Observed sent part
  | quoted {wire plain} : List.IsInfix (34 :: wire) sent →
      OutputEscapes.Encoded wire plain → Observed sent plain

variable {part view : Bytes}

theorem Observed.scan (seen : Observed part view) (cut : List.IsPrefix part raw) :
    ∃ whole, CurlRelease.Reading raw whole ∧ List.IsInfix view whole := by
  cases seen with
  | literal inside => exact ⟨_,.literal,inside.trans cut.isInfix⟩
  | quoted inside encoded =>
    exact ⟨_,.quoted (inside.trans cut.isInfix) encoded,⟨[],[],by simp⟩⟩

private theorem smaller {key : SigningBoundary.Seed}
    (safe : CurlRelease.Hidden key raw) (cut : List.IsInfix part raw) :
    CurlRelease.Hidden key part := by
  obtain ⟨a,b,c,d,f,g⟩ := safe
  exact ⟨fun h => a (h.trans cut),fun h => b (h.trans cut),fun h => c (h.trans cut),
    fun h => d (h.trans cut),fun h => f (h.trans cut),
    fun spelling hex h => g spelling hex (h.trans cut)⟩

theorem protected_output
    (hit : e ∈ (deliver d (release c k fdBytes x curlOK fanoutOK)).2)
    (seen : Observed e.chunks.flatten view) :
    (∀ token, ClientEcho.Covered (codecs c) k token → ¬ List.IsInfix (utf8 token) view) ∧
    (∀ token, ClientEcho.Seed (codecs c) k token → ∀ key,
      SigningKeys.Projection.parse .secret token = some key → CurlRelease.Hidden key view) := by
  obtain ⟨out,ok,payload,member,_,_,_,cut⟩ := entry hit
  obtain ⟨whole,reading,sub⟩ := seen.scan cut
  obtain ⟨tokens,keys⟩ := ((CurlRelease.all_guarded ok).2.2 payload member).2 whole reading
  exact ⟨fun token covered found => tokens token covered (found.trans sub),
    fun token selected key parsed => smaller (keys token selected key parsed) sub⟩

open CurlBinding.Projection (read descriptor)
open CurlCredentials.Projection (Parsed Basic validate)

/-- The password comes from the original Basic read. The two reads may
    have other unrelated differences. -/
theorem protected_password {client scan : Parsed} {source reload : Basic} {login password : String}
    (first : validate client.scheme source = some (some (login,password)))
    (later : validate scan.scheme reload = some k.login)
    (hit : e ∈ (deliver d (release c k (read k.login (some (descriptor (some (login,password)))))
      x curlOK fanoutOK)).2)
    (seen : Observed e.chunks.flatten view) :
    k.login = some (login,password) ∧ ¬ List.IsInfix (utf8 password) view := by
  obtain ⟨_,ok,_⟩ := entry hit
  have bound := CurlCredentials.bound (k := k) first later ok
  have valid := CurlCredentials.valid first
  exact ⟨bound.matched.symm,(protected_output hit seen).1 _
    ⟨valid.2.1,_,.password bound.matched.symm,.inl rfl⟩⟩

open SignerTimeline (Population)
open CredentialBinding (Derive Uses)
open PrivateHistory (Observation event)

theorem protected_signer {p : Population} {xs : List (Observation p)} {derive : Derive}
    {idle : List Nat} {text : List String} {i : Nat} {sent : ResponseTokens.Auth}
    (accepted : PrivateHistory.passed derive xs = true)
    (account : InlineAccount.check derive k xs = true)
    (extra : PrivateCoverage.ready (p := p) (codecs c) k [] idle text = true)
    (valid : CurlBinding.Valid sent) (scanValid : CurlBinding.Valid k.login)
    (use : Uses (xs.map event) i ∨ i ∈ idle)
    (hit : e ∈ (deliver d (release c k (read k.login (some (descriptor sent)))
      x curlOK fanoutOK)).2)
    (seen : Observed e.chunks.flatten view) :
    ∀ word, SignerSpelling.Spelling (p.secret i) word → ¬ List.IsInfix word view := by
  obtain ⟨_,ok,payload,member,_,_,_,cut⟩ := entry hit
  obtain ⟨whole,reading,sub⟩ := seen.scan cut
  have guarded := (SignerSpelling.checked accepted account extra valid scanValid ok use).2
  exact SignerSpelling.excludes_iff.mp
    (SignerSpelling.substream (SignerSpelling.reading (guarded.2.2 _ member) reading) sub)

/-- Declassify the release bit, output payloads and delivery choices.
    Changing other credentials and headers leaves the complete sequence
    of write attempts, chunks and final write status unchanged. -/
theorem same_observations (d : Delivery) {other : Credentials}
    {y : Capture} {otherFD : Option Bytes} {success fanout : Bool}
    (same : (release c k fdBytes x curlOK fanoutOK).isSome =
      (release c other otherFD y success fanout).isSome)
    (stdout : x.stdout.2 = y.stdout.2) (stderr : x.stderr.2 = y.stderr.2)
    (bodies : x.bodies.map Prod.snd = y.bodies.map Prod.snd) :
    deliver d (release c k fdBytes x curlOK fanoutOK) =
      deliver d (release c other otherFD y success fanout) := by
  cases left : release c k fdBytes x curlOK fanoutOK <;>
    cases right : release c other otherFD y success fanout <;>
    simp only [left,right] at same
  · rfl
  · contradiction
  · contradiction
  · rw [CurlRelease.same_capture left right stdout stderr bodies]

/-- A narrower observer receives destination names, sampled identities,
    write sizes and success. This observer need only know the lengths of
    the approved payloads, not their actual bytes. -/
def Entry.shape (e : Entry) := (e.target,e.stamp,e.chunks.map List.length)

def observe (result : Bool × List Entry) := (result.1,result.2.map Entry.shape)

private theorem equal_writes (ns : List Nat) {x y : Bytes} (same : x.length = y.length) :
    (write ns x).1 = (write ns y).1 ∧
    (write ns x).2.map List.length = (write ns y).2.map List.length := by
  have empty : x.isEmpty = y.isEmpty := by
    cases x <;> cases y <;> simp_all
  induction ns generalizing x y with
  | nil => simp [write,empty]
  | cons n ns ih =>
    rw [write,write,empty,same]
    split
    · simp
    split
    · simp
    have dropped : (x.drop n).length = (y.drop n).length := by simp [same]
    have eq := ih dropped (by cases a : x.drop n <;> cases b : y.drop n <;> simp_all)
    simp [eq.1,eq.2,same]

private theorem equal_issue (user : Nat) (config : Stamp) (s : Sample)
    (target : Target) {x y : Bytes} (same : x.length = y.length) :
    (issue user config s (target,x)).map (fun p => (p.1,p.2.shape)) =
      (issue user config s (target,y)).map (fun p => (p.1,p.2.shape)) := by
  obtain ⟨flag,sizes⟩ := equal_writes s.counts same
  cases target with
  | stdout | stderr => simp [issue,Entry.shape,flag,sizes]
  | body path =>
    cases opened : s.opened with
    | none => simp [issue,opened]
    | some fd =>
      cases check : permits user config fd <;> cases trunc : s.truncateOK <;>
        simp [issue,opened,check,trunc,Entry.shape,flag,sizes]

private theorem equal_run (user : Nat) (config : Stamp) (names : List Target)
    (samples : List Sample) {xs ys : List Bytes}
    (same : xs.map List.length = ys.map List.length) :
    observe (run user config (names.zip xs) samples) =
      observe (run user config (names.zip ys) samples) := by
  induction names generalizing xs ys samples with
  | nil => simp
  | cons name names ih =>
    cases xs <;> cases ys <;> simp at same
    · rfl
    rename_i x xs y ys
    cases samples with
    | nil => rfl
    | cons s ss =>
      have eq := equal_issue user config s name same.1
      have rest := ih ss same.2
      simp only [List.zip_cons_cons,run]
      cases a : issue user config s (name,x) <;> cases b : issue user config s (name,y) <;>
        simp [a,b] at eq
      · rfl
      rename_i left right
      obtain ⟨u,e⟩ := left
      obtain ⟨v,f⟩ := right
      simp at eq
      obtain ⟨rfl,mask⟩ := eq
      unfold observe at rest ⊢
      simp only [Prod.mk.injEq] at rest
      cases u <;> simp [mask,rest]

theorem lengths_suffice (d : Delivery) {xs ys : Option (List Bytes)}
    (same : xs.map (List.map List.length) = ys.map (List.map List.length)) :
    observe (deliver d xs) = observe (deliver d ys) := by
  cases xs <;> cases ys <;> simp at same
  · rfl
  rename_i left right
  have size : left.length = right.length := by
    simpa using congrArg List.length same
  simp only [deliver,size]
  split
  · exact equal_run _ _ _ _ same
  · rfl

end SoraSwap.CurlDelivery
