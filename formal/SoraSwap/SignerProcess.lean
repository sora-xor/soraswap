/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SignerDiagnostics
import SoraSwap.SigningResult
import SoraSwap.IntentCredentials

/-! Signer process boundaries after program and path selection. Assume
faithful Python exec, pipes and descriptor custody. A program can still
open files in its own right. Nothing here restricts such accesses. -/
namespace SoraSwap.SignerProcess

open SigningFiles (Bytes Attempt stage)
open SigningBoundary (Seed der Run contents observe)
open SigningResult.Projection (publicDer)
open FileIdentity (Stamp accepted privateFile)

inductive Site where
  | worktree | index | ignore | convert | verifyCall | openssl
  deriving DecidableEq

inductive Channel where
  | inherit | discard | pipe
  deriving DecidableEq

structure Policy where
  keepEnv : Bool
  input : Channel
  output : Channel
  error : Channel
  close : Bool
  pass : Bool

structure Reply where
  code : Int
  out : Bytes

namespace Source

def policy : Site → Policy
  | .worktree => ⟨false, .discard, .pipe, .discard, true, false⟩
  | .index => ⟨false, .discard, .pipe, .discard, true, false⟩
  | .ignore => ⟨false, .discard, .discard, .discard, true, false⟩
  | .convert => ⟨false, .discard, .pipe, .discard, true, false⟩
  | .verifyCall => ⟨false, .pipe, .pipe, .discard, true, false⟩
  | .openssl => ⟨false, .discard, .pipe, .discard, true, true⟩

def worktreeArgs (tool root : String) :=
  [tool, "-C", root, "rev-parse", "--is-inside-work-tree"]

def indexArgs (tool root file : String) :=
  [tool, "--literal-pathspecs", "-C", root, "ls-files", "-z", "--", file]

def ignoreArgs (tool root file : String) :=
  [tool, "-C", root, "check-ignore", "--no-index", "-q", "--", file]

def verifyCallArgs (tool config artifact : String) :=
  [tool, "verify-call", "--config", config, "--artifact", artifact]

def verifyArgs (tool : String) (pub msg sig : Nat) :=
  [tool, "pkeyutl", "-verify", "-rawin", "-pubin", "-inkey", "/dev/fd/" ++ toString pub, "-keyform", "DER", "-in", "/dev/fd/" ++ toString msg, "-sigfile", "/dev/fd/" ++ toString sig]

def repository (tree index ignore : Reply) : Bool :=
  !(tree.code != 0 || tree.out != "true\n".toUTF8.data.toList) &&
  !(index.code != 0 || index.out != []) && !(ignore.code != 0)

end Source

open Source

abbrev Descriptors := List (Nat × Bytes)

structure Parent where
  env : List (String × String)
  stdin : Bytes
  inheritable : Descriptors

structure Child where
  argv : List String
  env : List (String × String)
  stdin : Option Bytes
  stdout : Channel
  stderr : Channel
  files : Descriptors

/-- An entry in files represents an explicit nonstandard descriptor
and its contents. The standard output and error columns represent the
destinations selected by the caller, not bytes written by the child. -/
def launch (p : Parent) (site : Site) (argv : List String)
    (packet : Bytes) (extra : Descriptors) : Child :=
  let options := policy site
  let input := match options.input with
    | .inherit => some p.stdin
    | .discard => none
    | .pipe => some packet
  ⟨argv, if options.keepEnv then p.env else [], input, options.output, options.error,
    (if options.pass then extra else []) ++ (if options.close then [] else p.inheritable)⟩

theorem channels (p : Parent) (s : Site) (args : List String) (raw : Bytes) (fds : Descriptors) :
    launch p s args raw fds =
      ⟨args,[],if s = .verifyCall then some raw else none,
        if s = .ignore then .discard else .pipe,.discard,if s = .openssl then fds else []⟩ := by
  cases s <;> simp [launch,policy]

theorem independent (p q : Parent) (s : Site) (args : List String) (raw : Bytes) (fds : Descriptors) :
    launch p s args raw fds = launch q s args raw fds := by
  rw [channels,channels]

/-- Later calls can be chosen from previous results. For any sequence of
parent resources, equal explicit choices and a common child-response
function give exactly the same sequence of process interfaces. -/
structure Step (State : Type) where
  site : Site
  argv : List String
  packet : Bytes
  files : Descriptors
  next : Reply → State

def trace {State : Type} (plan : State → Option (Step State)) (answer : Child → Reply)
    (parent : Nat → Parent) : Nat → State → List Child
  | 0, _ => []
  | n+1, st =>
    match plan st with
    | none => []
    | some op =>
      let child := launch (parent n) op.site op.argv op.packet op.files
      child :: trace plan answer parent n (op.next (answer child))

theorem history {State : Type} (plan : State → Option (Step State)) (answer : Child → Reply)
    (a b : Nat → Parent) (n : Nat) (st : State) :
    trace plan answer a n st = trace plan answer b n st := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih =>
    rw [trace,trace]
    cases plan st with
    | none => rfl
    | some op =>
      dsimp only
      rw [independent (a n) (b n),ih]

def git (p : Parent) (tool root file : String) :=
  [launch p .worktree (worktreeArgs tool root) [] [],
   launch p .index (indexArgs tool root file) [] [],
   launch p .ignore (ignoreArgs tool root file) [] []]

theorem git_commands (p : Parent) (tool root file : String) :
    git p tool root file =
      [⟨[tool,"-C",root,"rev-parse","--is-inside-work-tree"],[],none,.pipe,.discard,[]⟩,
       ⟨[tool,"--literal-pathspecs","-C",root,"ls-files","-z","--",file],[],none,.pipe,.discard,[]⟩,
       ⟨[tool,"-C",root,"check-ignore","--no-index","-q","--",file],[],none,.discard,.discard,[]⟩] := by
  rfl

theorem repository_iff (a b c : Reply) :
    repository a b c = true ↔ a.code = 0 ∧ a.out = [116,114,117,101,10] ∧
      b.code = 0 ∧ b.out = [] ∧ c.code = 0 := by
  have h : "true\n".toUTF8.data.toList = [116,114,117,101,10] := by decide
  rw [repository,h]
  simp [and_assoc]

/-- A missing program or absent reply cannot justify a production read. -/
def gitOK (available : Bool) (a b c : Option Reply) :=
  available && (a.any fun tree => b.any fun index => c.any fun ignore => repository tree index ignore)

theorem git_iff (available : Bool) (a b c : Option Reply) :
    gitOK available a b c = true ↔ available = true ∧
      ∃ x y z, a = some x ∧ b = some y ∧ c = some z ∧
        x.code = 0 ∧ x.out = [116,114,117,101,10] ∧ y.code = 0 ∧ y.out = [] ∧ z.code = 0 := by
  simp [gitOK,Option.any_eq_true,repository_iff]

def production (available : Bool) (a b c : Option Reply) (uid : Nat)
    (before opened after : Stamp) (size : Nat) : Prop :=
  gitOK available a b c = true ∧ accepted .signer true uid before opened after size

theorem custody (available : Bool) (a b c : Option Reply) (uid : Nat)
    (before opened after : Stamp) (size : Nat) :
    production available a b c uid before opened after size ↔
      (available = true ∧ ∃ x y z, a = some x ∧ b = some y ∧ c = some z ∧
        x.code = 0 ∧ x.out = [116,114,117,101,10] ∧ y.code = 0 ∧ y.out = [] ∧ z.code = 0) ∧
      before = opened ∧ opened = after ∧ after.kind = 32768 ∧ privateFile after uid ∧
      size ≤ FileIdentity.maximum .signer := by
  rw [production,git_iff,FileIdentity.sampled_identity]
  simp [FileIdentity.restricted]

theorem converter (p : Parent) (tool chain pub : String) :
    launch p .convert (SignerDiagnostics.Projection.command tool chain pub) [] [] =
      ⟨[tool,"--output-format","text","tools","address","convert","--network-prefix",chain,pub],
        [],none,.pipe,.discard,[]⟩ := by
  rfl

def verifier (p : Parent) (tool config artifact : String) (raw : Bytes) :=
  launch p .verifyCall (verifyCallArgs tool config artifact) raw []

theorem verifier_exact (p : Parent) (tool config artifact : String) (raw : Bytes) :
    verifier p tool config artifact raw =
      ⟨[tool,"verify-call","--config",config,"--artifact",artifact],[],some raw,.pipe,.discard,[]⟩ := by
  rfl

theorem verifier_iff {p q : Parent} {tool t config c artifact a : String} {raw other : Bytes} :
    verifier p tool config artifact raw = verifier q t c a other ↔
    tool = t ∧ config = c ∧ artifact = a ∧ raw = other := by
  simp [verifier_exact,and_assoc]

open IntentCredentials (guard recover prefixRows Protected)
open IntentFields (Rows)
open NestedDisclosure (Copied)
open SignedCalls (Context Sent)

/-- Even a call that fails native verification is limited to this input.
The verifier separately reads the selected client and artifact. -/
theorem guarded {ctx : Context} {i : BrowserSubmission.Input ctx} {raw : Bytes}
    {json : Rows → Bytes} {read : Bytes → Option Rows}
    {lower : NestedDisclosure.Lower} {depth : Nat} {body : NestedDisclosure.Fields}
    (copy : Copied lower depth body i.prep.payload)
    (codec : read (json (prefixRows i)) = some (prefixRows i))
    (sent : guard lower body json i = some raw) (p : Parent) (tool config artifact : String) :
    let child := verifier p tool config artifact raw
    child.env = [] ∧ child.files = [] ∧ child.stderr = .discard ∧
    child.stdin.bind (recover read) = some (prefixRows i,i.prep.raw.payload) ∧
    Protected lower depth i (prefixRows i) := by
  obtain ⟨parsed,safe⟩ := IntentCredentials.recovered copy codec sent
  exact ⟨rfl,rfl,rfl,parsed,safe⟩

open SigningBoundary (input)

variable {uid : Nat} {inputs : List (Attempt uid)} {buffers : List Bytes} {fds : List Nat}

/-- Source calls supply two files to sign and three to verify. -/
def args (tool : String) : List Nat → List String
  | [k,m] => Privacy.Source.signingCommand tool k m
  | [k,m,s] => verifyArgs tool k m s
  | _ => []

def stageChild (p : Parent) (tool : String) (files : List (Attempt uid)) :=
  (stage files).passed.map fun ds =>
    launch p .openssl (args tool ds) [] (ds.zip (files.map contents))

inductive Matches : List Bytes → List (Attempt uid) → Prop where
  | nil : Matches [] []
  | cons {data attempt bs rest} : input data attempt → Matches bs rest →
      Matches (data :: bs) (attempt :: rest)

def Ready (buffers : List Bytes) (files : List (Attempt uid)) : Prop :=
  Matches buffers files ∧ (stage files).acquired.Nodup

theorem prepared (paired : Matches buffers inputs)
    (sent : (stage inputs).passed = some fds) :
    inputs.map contents = buffers ∧ ∀ k ∈ fds, 2 < k := by
  induction paired generalizing fds with
  | nil => simp [stage] at sent; simp [sent]
  | @cons data a bs rest related _ ih =>
    cases a with
    | unavailable => simp [stage] at sent
    | opened fd actual events valid writes =>
      change actual = data at related
      subst actual
      cases valid with
      | none => simp [stage] at sent
      | some sample =>
        obtain ⟨tail,ok,rfl⟩ := Option.map_eq_some_iff.mp sent
        obtain ⟨bytes,guarded⟩ := (SigningFiles.checked_prefix writes).2.1 sample rfl
        obtain ⟨remain,above⟩ := ih ok
        refine ⟨?_,?_⟩
        · exact List.cons.injEq .. |>.mpr ⟨bytes,remain⟩
        · intro k mem
          rcases List.mem_cons.mp mem with rfl | later
          · exact guarded.1
          · exact above k later

theorem no_partial (p : Parent) (tool : String) (failed : (stage inputs).passed = none) :
    stageChild p tool inputs = none ∧ (stage inputs).closed = (stage inputs).acquired.reverse := by
  exact ⟨by simp [stageChild,failed],SigningFiles.cleanup inputs⟩

theorem staging (p : Parent) (tool : String) (ready : Ready buffers inputs)
    (sent : (stage inputs).passed = some fds) :
    fds.Nodup ∧ (∀ k ∈ fds, 2 < k) ∧ fds.length = buffers.length ∧
    stageChild p tool inputs =
      some ⟨args tool fds,[],none,.pipe,.discard,fds.zip buffers⟩ ∧
    (stage inputs).closed = fds.reverse := by
  obtain ⟨bytes,above⟩ := prepared ready.1 sent
  obtain ⟨eq,size,_⟩ := SigningFiles.handoff _ sent
  refine ⟨eq.symm ▸ ready.2, above, ?_, ?_, ?_⟩
  · rw [← bytes,List.length_map,size]
  · simp [stageChild,sent,bytes,channels]
  · rw [eq,SigningFiles.cleanup]

open SigningResult.Projection (RunTool)

abbrev Log (uid : Nat) := List Bytes → List (Attempt uid)

/-- Realization premise for successful OpenSSL observations. The given
staging attempts agree with the requested buffers, acquisition is distinct
and the descriptor gate was reached. No successful result is assumed. -/
def Realized (log : Log uid) (run : RunTool) : Prop :=
  ∀ xs out err, run xs = .exited 0 out err →
    Ready xs (log xs) ∧ (stage (log xs)).passed.isSome

def Exposed (p : Parent) (log : Log uid) (tool : String) (values : List Bytes) : Prop :=
  ∃ ds : List Nat, ds.Nodup ∧ (∀ k ∈ ds, 2 < k) ∧ ds.length = values.length ∧
    stageChild p tool (log values) =
      some ⟨args tool ds,[],none,.pipe,.discard,ds.zip values⟩ ∧
    (stage (log values)).closed = ds.reverse

variable {log : Log uid}

theorem inputs_exact {run : RunTool} (observed : Realized log run)
    {out err : Bytes} (ok : run buffers = .exited 0 out err) (p : Parent) (tool : String) :
    Exposed p log tool buffers := by
  obtain ⟨ready,passed⟩ := observed buffers out err ok
  exact ⟨_,staging p tool ready (Option.some_get passed).symm⟩

def Pair (log : Log uid) (p q : Parent) (tool checker : String) (sk pk : Seed)
    (msg : Bytes) (sig : String) : Prop :=
  ∃ raw, raw.length = 64 ∧ sig = SignatureEncoding.encode raw ∧
    Exposed p log tool [der sk,msg] ∧ Exposed q log checker [publicDer pk,msg,raw]

theorem pair {run : RunTool} {sk pk : Seed} {msg : Bytes} {sig : String}
    (realized : Realized log run) (ok : DetachedSigning.Attested run sk pk msg sig)
    (p q : Parent) (tool checker : String) :
    Pair log p q tool checker sk pk msg sig := by
  obtain ⟨raw,err,out,status,signed,candidate,verified⟩ := ok
  obtain ⟨width,text⟩ := SignatureEncoding.candidate_iff.mp candidate
  exact ⟨raw,width,text,inputs_exact realized signed p tool,inputs_exact realized verified q checker⟩

/-- The four component observations need not inherit from the same caller
state, and need not select the same OpenSSL binary. -/
theorem submitted {c : Context} (s : Sent c)
    {inner outer : Log uid} (tx : Realized inner s.tx) (http : Realized outer s.http)
    (p q r w : Parent) (a b f g : String) :
    ∃ sig, c.fields s.req.body "signature_b64" = some sig ∧
      Pair inner p q a b c.sk c.pk (DetachedSigning.Projection.digest c.blake s.exchange.draft.payload) sig ∧
      Pair outer r w f g c.sk c.pk (CanonicalRequest.signed c.sha s.req) s.wire.headers.signature := by
  obtain ⟨sig,ok⟩ := s.evidence
  rw [← ok.matchPayload]
  exact ⟨sig,ok.signature,pair tx ok.inner p q a b,pair http ok.outer r w f g⟩

open SigningBoundary (Observation possible fileSize)

/-- A process observer sees environment, standard channels, command and
file numbers and lengths. Reading file contents and child memory are
excluded. In particular the signing child itself receives the seed. -/
structure Public where
  argv : List String
  env : List (String × String)
  stdin : Option Bytes
  stdout : Channel
  stderr : Channel
  sizes : List (Nat × Nat)

def visible (c : Child) : Public :=
  ⟨c.argv,c.env,c.stdin,c.stdout,c.stderr,c.files.map (fun f => (f.1,f.2.length))⟩

def summary (v : Observation) : Option Public := do
  let argv ← v.argv
  let ds ← v.descriptors.passed
  let k ← fileSize v.keyFile
  let m ← fileSize v.messageFile
  return ⟨argv,[],none,.pipe,.discard,ds.zip [k,m]⟩

theorem summary_eq {sk : Seed} {message : Bytes} {key msg : Attempt uid}
    (run : Run sk message key msg) (p : Parent) (tool : String) :
    (stageChild p tool [key,msg]).map visible = summary (observe tool key msg) := by
  cases passed : (observe tool key msg).descriptors.passed with
  | none =>
    have ht : (observe tool key msg).argv = none := by
      change SigningBoundary.command tool (observe tool key msg).descriptors.passed = _
      rw [passed]
      rfl
    change (stage [key,msg]).passed = none at passed
    rw [(no_partial p tool passed).1,summary,ht]
    rfl
  | some fds =>
    obtain ⟨a,b,k,m,x,y,rfl,_,_,_,_,arg⟩ := SigningBoundary.complete run passed
    rw [summary,arg,passed,k,m]
    change (stage [key,msg]).passed = some [x,y] at passed
    simp [stageChild,passed,channels,args,visible,a,b,SigningBoundary.der_length]

def Possible (uid : Nat) (p : Parent) (tool : String) (sk : Seed) (message : Bytes)
    (view : Observation) (exposed : Option Public) : Prop :=
  ∃ key msg : Attempt uid, Run sk message key msg ∧ observe tool key msg = view ∧
    (stageChild p tool [key,msg]).map visible = exposed

theorem possible_iff {p : Parent} {tool : String} {sk : Seed} {message : Bytes}
    {view : Observation} {exposed : Option Public} :
    Possible uid p tool sk message view exposed ↔
      possible uid tool sk message view ∧ summary view = exposed := by
  constructor
  · rintro ⟨key,msg,run,rfl,seen⟩
    exact ⟨⟨key,msg,run,rfl⟩,(summary_eq run p tool).symm.trans seen⟩
  · rintro ⟨⟨key,msg,run,rfl⟩,rfl⟩
    exact ⟨key,msg,run,rfl,summary_eq run p tool⟩

theorem traces (uid : Nat) (p q : Parent) (tool : String) (x y : Seed) (m n : Bytes) :
    (∀ view seen, Possible uid p tool x m view seen ↔ Possible uid q tool y n view seen) ↔
      m.length = n.length := by
  rw [← SigningBoundary.traces_iff_length uid tool x y m n]
  constructor
  · intro eq view
    simpa only [possible_iff,and_true] using eq view (summary view)
  · intro eq view seen
    rw [possible_iff,possible_iff,eq view]

theorem detached {hash : Bytes → Bytes} (a b : Protocol.Exchange hash)
    (uid : Nat) (p q : Parent) (tool : String) (x y : Seed) (view : Observation) (seen : Option Public) :
    Possible uid p tool x a.draft.signingMessage view seen ↔
      Possible uid q tool y b.draft.signingMessage view seen := by
  rw [possible_iff,possible_iff,SigningBoundary.detached_equivalence uid tool x y a b view]

end SoraSwap.SignerProcess
