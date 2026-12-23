/- SPDX-License-Identifier: Apache-2.0 -/
import NativeCurlEvidence
import SoraSwap.CurlDelivery

/-!
A successful offline payment audit identifies the initial capture verdict.
NativeCurlDispatch adds the final scan before applying this writer. Original file
arguments name the destinations, while the corresponding staged paths name
the captured bytes. A write failure cannot reverse a proved ledger event.

As in NativeCurlEvidence and CurlDelivery, assume faithful same-invocation
observations, including the config stamp, effective UID, argv, descriptor
routing and write replies. The proof concerns individual destinations, not
later file contents or a concatenation of unrelated output streams.
-/
namespace SoraSwap.NativeCurlDelivery
open NativeCurlEvidence (Evidence)
open NativeCurlPayment (Request)
open NativePortfolio (Plan)
open NativeSeries (Block Settings Runs steps)
open NativeProgram (Store)
open NativeCompact (Record)
open NativePrivateHistory (Linked)
open NativePortfolioProof (events)
open NativePrivatePayment (Charged)
open NativeWallet (paid)
open SignerTimeline (Population)
open CredentialBinding (Derive Uses)
open PrivateHistory (Observation)
open SigningFiles (Bytes)
open FileIdentity (Stamp)
open AssetAccess (Entry)
open AssetPath (Rule)
open CurlPlan.Projection (split file)
open CurlDelivery (Job Sample Trace Honest Observed targets deliver)
open CurlRelease.Projection (codecs)
open ClientEcho (utf8)

structure Writer where
  user : Nat
  config : Stamp
  samples : List Sample

def requested (e : Evidence) := (split e.args).filterMap file

def delivery (e : Evidence) (writer : Writer) : CurlDelivery.Delivery :=
  ⟨writer.user,writer.config,requested e,writer.samples⟩

def scan (a : Request) (e : Evidence) :=
  CurlRelease.Projection.release a.enc a.credentials
    (CurlBinding.Projection.read a.credentials.login e.scanPipe) a.capture a.curlOK a.fanoutOK

def trace (a : Request) (e : Evidence) (writer : Writer) :=
  deliver (delivery e writer) (scan a e)

/-- The zip uses the original file destinations and private capture
    paths in parallel. The routing theorem rules out any truncation. -/
def jobs (e : Evidence) : List Job :=
  ((requested e).zip (e.parts.filterMap file)).map
    (fun pair => (.body pair.1,e.observed pair.2)) ++
    [(.stdout,e.observed e.stdout),(.stderr,e.observed e.stderr)]

variable {n : Nat} {p : Population} {derive : Derive}
  {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}
  {bs : List (Block p n)} {xs : List (Observation p)}
  {d : Settings n} {plans : List (Plan n)} {s : Ledger.State n}
  {w z : Store} {os : List Record} {a : Request} {out : List Bytes} {e : Evidence}
  {writer : Writer}

theorem scanner
    (ok : NativeCurlEvidence.release table fs derive d plans s w bs xs a e = some (os,out)) :
    scan a e = some out := by
  obtain ⟨admitted,paid⟩ := NativeCurlEvidence.success.mp ok
  rw [scan,(NativeCurlEvidence.pipes admitted).2.2]
  exact (NativeCurlPayment.success.mp paid).2.2.1

private theorem pair_outputs (original staged : List String) (same : original.length = staged.length)
    (observed : String → Bytes) (stdout stderr : Bytes) :
    (targets original).zip (staged.map observed ++ [stdout,stderr]) =
      (original.zip staged).map (fun pair => (CurlDelivery.Target.body pair.1,observed pair.2)) ++
        [(.stdout,stdout),(.stderr,stderr)] := by
  induction original generalizing staged with
  | nil => cases staged <;> simp_all [targets]
  | cons head tail ih =>
    cases staged with
    | nil => simp at same
    | cons path rest =>
      have sizes := Nat.succ.inj same
      simp only [targets,List.map_cons,List.cons_append,List.zip_cons_cons] at ih ⊢
      rw [ih rest sizes]

theorem routing
    (report : NativeCurlEvidence.Report entries table fs derive d plans s w bs z os xs a e out) :
    (requested e).length = (e.parts.filterMap file).length ∧
    (targets (requested e)).length = out.length ∧
    (targets (requested e)).zip out = jobs e := by
  obtain ⟨_,_,_,_,_,_,staging,fresh,_⟩ := NativeCurlEvidence.admit_iff.mp report.admitted
  have same : (requested e).length = (e.parts.filterMap file).length := by
    rw [report.delivered.1]
    exact (CurlPlan.staged staging fresh).2.2.1
  rw [report.delivered.2]
  exact ⟨same, by simp [targets,same],pair_outputs _ _ same _ _ _⟩

/-- Position matters when the same filename occurs twice. Previous
    outputs are complete and the current bytes belong to this exact slot. -/
theorem position {user : Nat} {cfg : Stamp} {js : List Job} {writes : List CurlDelivery.Entry}
    {done : Bool} (ordered : Trace user cfg js writes done)
    {before after : List CurlDelivery.Entry} {entry : CurlDelivery.Entry}
    (atWrite : writes = before ++ entry :: after) :
    ∃ bytes rest, js = before.map CurlDelivery.Entry.emitted ++ (entry.target,bytes) :: rest ∧
      Honest user cfg entry (entry.target,bytes) ∧
      (after ≠ [] → entry.chunks.flatten = bytes) := by
  induction ordered generalizing before with
  | finish | denied => cases before <;> simp at atWrite
  | @stop job tail _ valid =>
    cases before with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj atWrite
      exact ⟨job.2,tail,by simp [valid.1],by rw [valid.1]; exact valid,by simp⟩
    | cons => simp at atWrite
  | @next job tail actual _ _ valid full _ ih =>
    cases before with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj atWrite
      exact ⟨job.2,tail,by simp [valid.1],by rw [valid.1]; exact valid,
        fun _ => congrArg Prod.snd full⟩
    | cons b prior =>
      obtain ⟨rfl,cut⟩ := List.cons.inj atWrite
      obtain ⟨bytes,rest,layout,ok,complete⟩ := ih cut
      exact ⟨bytes,rest,by simp [full,layout],ok,complete⟩

/-- The seed whose account is charged to this operation is the one
    inspected, enrolled and excluded from the observed bytes. -/
def Paid (derive : Derive) (d : Settings n) (plans : List (Plan n)) (bs : List (Block p n))
    (os : List Record) (a : Request) (e : Evidence) (view : Bytes) : Prop :=
  ∀ pre op post payer, events os = pre ++ op :: post → 0 < paid payer op →
    d.protect payer.account = true →
    ∃ i, InlineAdmission.read derive (e.strip e.secret.configKey) = some (p.secret i) ∧
      InlineAccount.selected derive a.credentials = some (p.secret i) ∧
      payer.account = NativeOwnerRules.owner d.encoding (derive (p.secret i)) ∧
      Charged d plans bs pre op payer ∧
      ∀ word, SignerSpelling.Spelling (p.secret i) word → ¬ List.IsInfix word view

def Excluded (bs : List (Block p n)) (a : Request) (e : Evidence) (view : Bytes) : Prop :=
  (¬ List.IsInfix (utf8 e.secret.password) view) ∧
  (∀ token, ClientEcho.Covered (codecs a.enc) a.credentials token →
    ¬ List.IsInfix (utf8 token) view) ∧
  (∀ t ∈ a.text, ∀ token ∈ ResponseTokens.forms (codecs a.enc) t, token ≠ "" →
    ¬ List.IsInfix (utf8 token) view) ∧
  (∀ i, Uses (MultiSigner.events (steps bs)) i ∨ i ∈ a.idle →
    CurlRelease.Hidden (p.secret i) view ∧
    ∀ word, SignerSpelling.Spelling (p.secret i) word → ¬ List.IsInfix word view)

variable {item : CurlDelivery.Entry} {view : Bytes}

theorem protects
    (report : NativeCurlEvidence.Report entries table fs derive d plans s w bs z os xs a e out)
    (decision : scan a e = some out)
    (hit : item ∈ (trace a e writer).2)
    (seen : Observed item.chunks.flatten view) :
    Excluded bs a e view ∧ Paid derive d plans bs os a e view := by
  unfold trace scan at hit
  unfold scan at decision
  obtain ⟨result,yes,payload,member,_,_,_,cut⟩ := CurlDelivery.entry hit
  have same := Option.some.inj (yes.symm.trans decision)
  subst result
  obtain ⟨whole,reading,sub⟩ := seen.scan cut
  have shield := (report.payment.privateOutput.released payload member).2
  have keySafe (key) (safe : SignerSpelling.Outputs key a.capture out) :
      ∀ word, SignerSpelling.Spelling key word → ¬ List.IsInfix word view :=
    SignerSpelling.excludes_iff.mp (SignerSpelling.substream
      (SignerSpelling.reading (safe.2.2 payload member) reading) sub)
  have tokens := (CurlDelivery.protected_output hit seen).1
  refine ⟨⟨?_,tokens,?_,?_⟩,?_⟩
  · have valid := CurlCredentials.valid (NativeCurlEvidence.admit_iff.mp report.admitted).2.1
    rw [report.credential.1] at valid
    exact tokens _ ⟨valid.2.1,_,.password report.credential.2,.inl rfl⟩
  · intro t included token form nonempty found
    exact shield.privateData t included token form nonempty whole reading (found.trans sub)
  · intro i use
    have hidden := (shield.views i use whole reading).1
    obtain ⟨raw,der,b64,truncated,encoded,hex⟩ := hidden
    exact ⟨⟨fun h => raw (h.trans sub),fun h => der (h.trans sub),fun h => b64 (h.trans sub),
      fun h => truncated (h.trans sub),fun h => encoded (h.trans sub),
      fun spelling digits h => hex spelling digits (h.trans sub)⟩,
      keySafe _ (report.payment.protectedKeys i use)⟩
  · intro pre op post payer atEvent pos guarded
    obtain ⟨_,_,_,_,_,_,_,_,_,j,_,_,_,_,_,_,_,alias,_,_,_,selected,safe,charge⟩ :=
      report.payment.every pre op post atEvent (NativeCurlPayment.positive pos)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,sameKey,_⟩ := NativeCurlEvidence.admit_iff.mp report.admitted
    obtain ⟨owner,limit⟩ := charge payer pos guarded
    rw [alias] at safe
    exact ⟨j,sameKey.trans selected,selected,owner,limit,keySafe _ safe⟩

structure Report (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (derive : Derive) (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n)
    (w : Store) (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) (a : Request) (e : Evidence) (out : List Bytes)
    (writer : Writer) : Prop where
  audit : NativeCurlEvidence.Report entries table fs derive d plans s w bs z os xs a e out
  decision : scan a e = some out
  count : (requested e).length = (e.parts.filterMap file).length
  ordered : Trace writer.user writer.config (jobs e)
    (trace a e writer).2 (trace a e writer).1
  completed : (trace a e writer).1 = true →
    (trace a e writer).2.map CurlDelivery.Entry.emitted = jobs e
  every : ∀ before item after, (trace a e writer).2 = before ++ item :: after →
    (∃ bytes rest, jobs e = before.map CurlDelivery.Entry.emitted ++ (item.target,bytes) :: rest ∧
      Honest writer.user writer.config item (item.target,bytes) ∧
      (after ≠ [] → item.chunks.flatten = bytes)) ∧
    ∀ view, Observed item.chunks.flatten view →
      Excluded bs a e view ∧ Paid derive d plans bs os a e view

theorem compose
    (report : NativeCurlEvidence.Report entries table fs derive d plans s w bs z os xs a e out)
    (ok : NativeCurlEvidence.release table fs derive d plans s w bs xs a e = some (os,out))
    (writer : Writer) :
    Report entries table fs derive d plans s w bs z os xs a e out writer := by
  have decision := scanner ok
  obtain ⟨count,size,layout⟩ := routing report
  have ordered : Trace writer.user writer.config (jobs e)
      (trace a e writer).2 (trace a e writer).1 := by
    rw [trace,decision,← layout]
    exact CurlDelivery.delivered (d := delivery e writer) size
  refine ⟨report,decision,count,ordered,ordered.exact,?_⟩
  intro before item after atWrite
  have hit : item ∈ (trace a e writer).2 := by rw [atWrite]; simp
  exact ⟨position ordered atWrite,fun _ seen => protects report decision hit seen⟩

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (derive : Derive) (d : Settings n) (plans : List (Plan n))
    (s : Ledger.State n) (w : Store) (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) (a : Request) (e : Evidence) (out : List Bytes) (writer : Writer),
    Linked derive bs xs → (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    Runs d s w bs z → NativeCurlEvidence.release table fs derive d plans s w bs xs a e = some (os,out) →
    Report entries table fs derive d plans s w bs z os xs a e out writer

theorem verified (full : NativeCurlEvidence.Checked entries table fs) :
    Checked entries table fs := by
  intro n p derive d plans s w bs z os xs a e out writer linked codec initial safe runs ok
  exact compose (full derive d plans s w bs z os xs a e out linked codec initial safe runs ok)
    ok writer

/-! The same audited one-unit payment accompanies both a successful
    short-write sequence and a failure after the byte 111 of "ok". -/
open NativeCurlEvidence (exchange witness)
open NativeCredentialExample (fixture)
open NativeInlineExample (log)
open NativeSeriesExample (fund settings)
open NativePortfolioExample (main idle)
open SignedFunding (start root)
open NativePolicyExample (opening)
open NativeFunding (transfer payer)
open NativeCurlExample (bytes)
open PermitFunding (people)

def stamp (ino : Nat) : Stamp := ⟨7,ino,9,0,32768,384,1,0,0,0⟩

def fixtureWriter (second : Nat) : Writer :=
  ⟨9,stamp 1,[⟨some (stamp 2),true,[1,second],true⟩,
    ⟨none,false,[],false⟩,⟨none,false,[],false⟩]⟩

def short : CurlDelivery.Entry := ⟨.body "output",some (stamp 2),[[111]]⟩

theorem writes (decision : scan exchange witness = some bytes) :
    trace exchange witness (fixtureWriter 1) =
      (true,[⟨.body "output",some (stamp 2),[[111],[107]]⟩,
        ⟨.stdout,none,[]⟩,⟨.stderr,none,[]⟩]) ∧
    trace exchange witness (fixtureWriter 0) = (false,[short]) := by
  unfold trace
  have selected : requested witness = ["output"] := by decide +kernel
  have encoded : bytes = [[111,107],[],[]] := by decide +kernel
  rw [decision,delivery,delivery,selected,encoded]
  exact ⟨rfl,rfl⟩

def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∃ source ∈ entries, source.name = root ∧ ∃ out, ∀ k v h, ∃ z, ∀ v' h' pad,
    let d := settings v' h' pad
    let bs := [fund source k v h z]
    events [out] = [transfer] ∧
    NativeCurlEvidence.release table fs fixture d [main,idle] start opening bs log exchange witness =
      some ([out],bytes) ∧
    (∀ writer, Report entries table fs fixture d [main,idle] start opening bs z [out] log
        exchange witness bytes writer) ∧
    (trace exchange witness (fixtureWriter 1)).1 = true ∧
    trace exchange witness (fixtureWriter 0) = (false,[short]) ∧
    Excluded bs exchange witness [111] ∧
    Charged d [main,idle] bs [] transfer payer ∧
    ∃ i, InlineAccount.selected fixture exchange.credentials = some (people.secret i) ∧
      payer.account = NativeOwnerRules.owner d.encoding (fixture (people.secret i)) ∧
      ∀ word, SignerSpelling.Spelling (people.secret i) word → ¬ List.IsInfix word [111]

theorem example_ok (prior : NativeCurlEvidence.Example entries table fs) :
    Example entries table fs := by
  obtain ⟨source,mem,name,out,each⟩ := prior
  refine ⟨source,mem,name,out,?_⟩
  intro k v h
  obtain ⟨z,test⟩ := each k v h
  refine ⟨z,?_⟩
  intro v' h' pad
  obtain ⟨movement,ok,audit,_⟩ := test v' h' pad
  have joint := compose audit ok (fixtureWriter 0)
  obtain ⟨yes,no⟩ := writes joint.decision
  have atWrite : (trace exchange witness (fixtureWriter 0)).2 = [] ++ short :: [] :=
    congrArg Prod.snd no
  have seen : Observed short.chunks.flatten [111] := .literal ⟨[],[],rfl⟩
  obtain ⟨excluded,charged⟩ := (joint.every [] short [] atWrite).2 [111] seen
  have pos : 0 < paid payer transfer := by simp [paid,transfer,SignedFunding.unit]
  obtain ⟨i,_,selected,owner,limit,safe⟩ := charged [] transfer [] payer movement pos rfl
  exact ⟨movement,ok,compose audit ok,congrArg Prod.fst yes,no,
    excluded,limit,i,selected,owner,safe⟩

end SoraSwap.NativeCurlDelivery
