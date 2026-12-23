/- SPDX-License-Identifier: Apache-2.0 -/
import NativeCurlPayment
import NativeCurlExample

/-!
Offline evidence for an authenticated invocation. The caller supplies two
decoded snapshots, the inspected lines, private pipe bytes and the file
contents observed at capture time. Treat these as sensitive inputs.
Assume faithful TOML and URL parsing, trimming, codecs, argv, private file
allocation, pipe delivery and observations of the same invocation. No DNS,
TLS, transfer success, final destination write or history is inferred from
curl. Native handler runs and signer observations have independent evidence.
The decoded inline key comparison is an extra offline audit check.
-/
namespace SoraSwap.NativeCurlEvidence

open NativeCurlPayment (Request)
open NativePrivateHistory (Linked output)
open NativePortfolio (Plan)
open NativeSeries (Block Settings Runs steps)
open NativeProgram (Store)
open NativeCompact (Record)
open SignerTimeline (Population)
open CredentialBinding (Derive Uses)
open PrivateHistory (Observation)
open AssetAccess (Entry)
open AssetPath (Rule)
open SigningFiles (Bytes)
open CurlCredentials.Projection (Basic Parsed validate origin authority request)
open CurlBinding.Projection (auth base64 saved descriptor read)
open CurlPlan (Part Fresh Safe)
open CurlPlan.Projection (accepted split stage target file)
open PublicKeyRole.Publication (publish)
open CurlRelease.Projection (files)
open ClientEcho (utf8)

structure Evidence where
  strip : String → String
  enc : ClientOutput.Encoders
  client : ClientOutput.Public
  secret : ClientOutput.Secret
  config : Parsed
  source : Basic
  scan : Parsed
  reload : Basic
  parse : String → Option Parsed
  configured : String
  line : String
  args : List String
  paths : List String
  parts : List Part
  configPipe : Option Bytes
  scanPipe : Option Bytes
  stdout : String
  stderr : String
  headers : String
  observed : String → Bytes

def wire (e : Evidence) := utf8 (saved e.line) ++ [10]

def names (e : Evidence) := e.stdout :: e.stderr :: e.headers :: e.paths

/-- Compare both pipes with the line from inspection. The scanner below
    reads its own pipe. It does not get a regenerated header. -/
def admit (derive : Derive) (a : Request) (e : Evidence) :=
  e.source != .absent &&
  validate e.config.scheme e.source == some a.sent &&
  a.sent == auth e.client e.secret &&
  origin true e.config == some (e.client.inputs.field "origin") &&
  publish e.strip { e.enc with base64 := base64 } e.client e.secret .curl ==
    some [e.configured,e.line] &&
  accepted (request e.parse) e.configured (split e.args) &&
  stage (split e.args) e.paths == some e.parts &&
  e.paths.all (fun path => path != "/dev/null" && path != "-") &&
  e.configPipe == some (wire e) && e.scanPipe == some (wire e) &&
  validate e.scan.scheme e.reload == some a.credentials.login &&
  InlineAdmission.read derive (e.strip e.secret.configKey) == InlineAccount.selected derive a.credentials &&
  files a.capture == (names e).map (fun path => (true,e.observed path))

def release (table : List Rule) (fs : List AssetBinding.Function) (derive : Derive)
    {p : Population} {n : Nat} (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n)
    (w : Store) (bs : List (Block p n)) (xs : List (Observation p)) (a : Request) (e : Evidence) :=
  if admit derive a e && InlineAccount.check derive a.credentials xs &&
      NativeInlineRelease.extra p (NativeCurlPayment.inspection a) then do
    let bytes ← CurlRelease.Projection.release a.enc a.credentials
      (read a.credentials.login e.scanPipe) a.capture a.curlOK a.fanoutOK
    let os ← output table fs derive d plans s w bs xs
    pure (os,bytes)
  else none

variable {n : Nat} {p : Population} {derive : Derive}
  {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}
  {bs : List (Block p n)} {xs : List (Observation p)}
  {d : Settings n} {plans : List (Plan n)} {s : Ledger.State n}
  {w z : Store} {os : List Record} {a : Request} {out : List Bytes} {e : Evidence}

theorem admit_iff :
    admit derive a e = true ↔
    e.source ≠ .absent ∧ validate e.config.scheme e.source = some a.sent ∧
    a.sent = auth e.client e.secret ∧ origin true e.config = some (e.client.inputs.field "origin") ∧
    publish e.strip { e.enc with base64 := base64 } e.client e.secret .curl =
      some [e.configured,e.line] ∧
    accepted (request e.parse) e.configured (split e.args) = true ∧
    stage (split e.args) e.paths = some e.parts ∧ Fresh e.paths ∧
    e.configPipe = some (wire e) ∧ e.scanPipe = some (wire e) ∧
    validate e.scan.scheme e.reload = some a.credentials.login ∧
    InlineAdmission.read derive (e.strip e.secret.configKey) = InlineAccount.selected derive a.credentials ∧
    files a.capture = (names e).map (fun path => (true,e.observed path)) := by
  simp only [admit,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,List.all_eq_true,Fresh,and_assoc]

theorem pipes (ok : admit derive a e = true) :
    wire e = descriptor a.sent ∧ e.configPipe = some (descriptor a.sent) ∧
    e.scanPipe = some (descriptor a.sent) := by
  obtain ⟨_,_,sent,_,pub,_,_,_,curl,scan,_⟩ := admit_iff.mp ok
  have same : wire e = descriptor a.sent := by
    rw [wire,(CurlBinding.published pub).2.2,sent]; rfl
  exact ⟨same,curl.trans (congrArg some same),scan.trans (congrArg some same)⟩

/-- The raw-pipe check agrees with the payment checker on every admitted
    input, even when either the payment or credential verdict fails. -/
theorem bridge (ok : admit derive a e = true) :
    release table fs derive d plans s w bs xs a e =
      NativeCurlPayment.release table fs derive d plans s w bs xs a := by
  rw [release,ok,Bool.true_and,(pipes ok).2.2]
  rfl

theorem success :
    release table fs derive d plans s w bs xs a e = some (os,out) ↔
    admit derive a e = true ∧
      NativeCurlPayment.release table fs derive d plans s w bs xs a = some (os,out) := by
  cases h : admit derive a e with
  | false => simp [release,h]
  | true => simp [bridge h]

/-- Even an otherwise successful payment verdict cannot release records
    if the later Basic read gives a different password, login or presence. -/
theorem changed
    (different : validate e.config.scheme e.source ≠ validate e.scan.scheme e.reload) :
    release table fs derive d plans s w bs xs a e = none := by
  cases h : admit derive a e with
  | false => simp [release,h]
  | true =>
    obtain ⟨_,first,_,_,_,_,_,_,_,_,later,_⟩ := admit_iff.mp h
    have bad : NativeCurlPayment.delivered a = none :=
      CurlCredentials.changed first later fun eq => different (by rw [first,eq,later])
    rw [bridge h]
    exact NativeCurlPayment.withheld bad

theorem altered (bad : e.configPipe ≠ some (descriptor a.sent) ∨
    e.scanPipe ≠ some (descriptor a.sent) ∨
    files a.capture ≠ (names e).map (fun path => (true,e.observed path))) :
    release table fs derive d plans s w bs xs a e = none := by
  have deny : admit derive a e = false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    obtain ⟨_,curl,scan⟩ := pipes ok
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,captured⟩ := admit_iff.mp ok
    exact bad.elim (· curl) (fun rest => rest.elim (· scan) (· captured))
  simp [release,deny]

theorem rekeyed (different : InlineAdmission.read derive (e.strip e.secret.configKey) ≠
    InlineAccount.selected derive a.credentials) :
    release table fs derive d plans s w bs xs a e = none := by
  have deny : admit derive a e = false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,same,_⟩ := admit_iff.mp ok
    exact different same
  simp [release,deny]

structure Report (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (derive : Derive) (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n)
    (w : Store) (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) (a : Request) (e : Evidence) (out : List Bytes) : Prop where
  admitted : admit derive a e = true
  payment : NativeCurlPayment.Report entries table fs derive d plans s w bs z os xs a out
  bound : CurlCredentials.Bound e.config e.scan a.sent a.credentials.login a.enc a.capture out
  credential : a.sent = some (e.secret.login,e.secret.password) ∧
    a.credentials.login = some (e.secret.login,e.secret.password)
  transport : e.config.scheme = "https" ∧ e.scan.scheme = "https" ∧ saved e.line ≠ "" ∧
    wire e = descriptor a.sent ∧ e.configPipe = some (descriptor a.sent) ∧
    e.scanPipe = some (descriptor a.sent)
  options : ∀ part ∈ e.parts, Safe part
  destination : ∃ url u, e.parts.filterMap target = [url] ∧ e.parse url = some u ∧
    u.scheme = "https" ∧ u.userinfo = false ∧ authority false u = authority true e.config
  captured : files a.capture = (names e).map (fun path => (true,e.observed path))
  delivered : e.parts.filterMap file = e.paths ∧
    out = (e.parts.filterMap file).map e.observed ++ [e.observed e.stdout,e.observed e.stderr]
  password : CurlBinding.Guarded (files a.capture) e.secret.password ∧
    (∀ f ∈ files a.capture, CurlBinding.Guarded [f] e.secret.password) ∧
    ∀ bytes ∈ out, CurlBinding.Guarded [(true,bytes)] e.secret.password
  signer : ∀ i, Uses (MultiSigner.events (steps bs)) i →
    InlineAdmission.read derive (e.strip e.secret.configKey) = some (p.secret i) ∧
    PrivateRecordPrivacy.TextSafe (p.secret i) (utf8 e.configured)

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (derive : Derive) (d : Settings n) (plans : List (Plan n))
    (s : Ledger.State n) (w : Store) (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) (a : Request) (e : Evidence) (out : List Bytes), Linked derive bs xs →
    (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    Runs d s w bs z → release table fs derive d plans s w bs xs a e = some (os,out) →
    Report entries table fs derive d plans s w bs z os xs a e out

theorem verified (full : NativeCurlPayment.Checked entries table fs) :
    Checked entries table fs := by
  intro n p derive d plans s w bs z os xs a e out linked codec initial safe runs ok
  obtain ⟨admitted,paid⟩ := success.mp ok
  obtain ⟨present,first,sent,address,pub,allow,built,fresh,_,_,later,key,captured⟩ :=
    admit_iff.mp admitted
  obtain ⟨report,bound⟩ := NativeCurlPayment.validated full linked first later codec initial safe runs paid
  rw [sent] at first
  obtain ⟨chosen,_,_,_,https,_,nonempty,options,destination⟩ :=
    CurlCredentials.prelaunch first present address pub allow built fresh
  have raw : CurlRelease.Projection.release a.enc a.credentials
      (read a.credentials.login (some (wire e))) a.capture a.curlOK a.fanoutOK = some out := by
    rw [(pipes admitted).1]
    exact (NativeCurlPayment.success.mp paid).2.2.1
  obtain ⟨matchLogin,_,httpsScan,password⟩ := CurlCredentials.password_safe first present pub later raw
  refine ⟨admitted,report,bound,⟨sent.trans chosen,matchLogin⟩,
    ⟨https,httpsScan,nonempty,pipes admitted⟩,options,destination,captured,?_,password,?_⟩
  · have staged := (CurlPlan.staged built fresh).2.1
    simp only [files,names,List.map_cons,List.cons.injEq] at captured
    refine ⟨staged,?_⟩
    rw [CurlRelease.exact_output raw,captured.1,captured.2.1,captured.2.2.2,staged]
    simp [Function.comp_def]
  · intro i used
    have active := key.trans (report.key i used)
    obtain ⟨normalized,parsed⟩ := InlineAdmission.redacted active
    refine ⟨active,SignerSpelling.field (CurlBinding.published pub).2.1 ?_⟩
    rw [SignerSpelling.redacted,normalized,Option.bind_some,parsed]

/-! A synthetic authenticated reserve transfer. Use the same identity
    text codecs and synthetic key derivation as NativeCurlExample. The
    second table lists the same credentials in reverse field order. -/
open InlineExamples (account pair)
open NativeCredentialExample (fixture)
open NativeInlineExample (log)
open CurlBinding.Projection (directive)

def endpoint : Parsed := ⟨"https","a.invalid",none,false,false,false⟩

def basic := some ("a","b:c")

def exchange : Request :=
  ⟨InlineCurlExample.c,{ account pair with login := basic },basic,
    InlineCurlExample.capture,true,true,[],[]⟩

def witness : Evidence where
  strip := id
  enc := ⟨fun _ => "",id,id⟩
  client := ⟨⟨fun _ => "https://a.invalid",false,true,"",""⟩,"","","",""⟩
  secret := ⟨pair,"","","a","b:c"⟩
  config := endpoint
  source := .table [("web_login",.text "a"),("password",.text "b:c")]
  scan := endpoint
  reload := .table [("password",.text "b:c"),("web_login",.text "a")]
  parse := fun url => if url == "https://a.invalid" then some endpoint else none
  configured := "https://a.invalid"
  line := directive basic
  args := ["-o","output","https://a.invalid"]
  paths := ["staged"]
  parts := [.pair "-o" "staged",.url "https://a.invalid"]
  configPipe := some (descriptor basic)
  scanPipe := some (descriptor basic)
  stdout := "out"
  stderr := "err"
  headers := "headers"
  observed := fun path => if path == "staged" then utf8 "ok" else []

theorem admitted : admit fixture exchange witness = true := by
  apply admit_iff.mpr
  refine ⟨?_,?_,?_,?_,?_,?_,?_,by simp [CurlPlan.Fresh,witness],?_,?_,?_,?_,?_⟩
  · decide
  · apply CurlCredentials.table_iff.mpr
    unfold CurlCredentials.Clean
    decide +kernel
  · rfl
  · apply CurlCredentials.origin_iff.mpr
    simp [CurlCredentials.Projection.authority,witness,endpoint]
    all_goals decide
  · decide +kernel
  · apply CurlPlan.accepted_iff.mpr
    have parts : CurlPlan.Projection.split witness.args =
        [.pair "-o" "output",.url "https://a.invalid"] := by decide +kernel
    rw [parts]
    refine ⟨?_,"https://a.invalid",rfl,?_⟩
    · simp [CurlPlan.Projection.allowed,CurlPlan.Projection.output]
      all_goals decide +kernel
    apply Option.bind_eq_some_iff.mpr
    refine ⟨endpoint,rfl,CurlCredentials.origin_iff.mpr ?_⟩
    simp [CurlCredentials.Projection.authority,witness,endpoint]
    all_goals decide
  · decide +kernel
  · rfl
  · rfl
  · apply CurlCredentials.table_iff.mpr
    unfold CurlCredentials.Clean
    decide +kernel
  · simp only [witness,exchange,InlineAccount.selected,account,Option.bind_some,id]
  · rfl

theorem delivered : NativeCurlPayment.delivered exchange = some NativeCurlExample.bytes := by
  decide +kernel

open NativeSeriesExample (fund settings)
open NativePortfolioExample (main idle)
open NativePortfolioProof (events)
open SignedFunding (start root)
open NativePolicyExample (opening)
open NativeFunding (transfer)
open NativeCurlExample (bytes)

def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out, ∀ k v h, ∃ z, ∀ v' h' pad,
    let d := settings v' h' pad
    let bs := [fund e k v h z]
    let run := release table fs fixture d [main,idle] start opening bs log
    events [out] = [transfer] ∧ run exchange witness = some ([out],bytes) ∧
    Report entries table fs fixture d [main,idle] start opening bs z [out] log exchange witness bytes ∧
    run exchange { witness with scanPipe := none } = none ∧
    run { exchange with credentials := account pair } { witness with reload := .absent } = none

theorem example_ok (prior : NativePortfolioExample.Example entries table fs)
    (full : Checked entries table fs) : Example entries table fs := by
  obtain ⟨e,mem,identity,out,each⟩ := prior
  refine ⟨e,mem,identity,out,?_⟩
  intro k v h
  obtain ⟨z,test⟩ := each k v h
  refine ⟨z,?_⟩
  intro v' h' pad
  let d := settings v' h' pad
  let bs := [fund e k v h z]
  obtain ⟨exec,movement,_,_,_,accepted,_⟩ := test v' h' pad
  have yes : output table fs fixture d [main,idle] start opening bs log = some [out] := by
    rw [output,NativeInlineExample.matching,NativeCredentials.run,ite_eq_left rfl]
    exact accepted
  have ok : release table fs fixture d [main,idle] start opening bs log exchange witness =
      some ([out],bytes) :=
    success.mpr ⟨admitted, NativeCurlPayment.success.mpr
      ⟨NativeCurlExample.included,rfl,delivered,yes⟩⟩
  have report := full fixture d [main,idle] start opening bs z [out] log exchange witness bytes
    (NativeInlineExample.linked e k v h z) (fun _ => rfl) NativeFunding.matches_initial
    NativeFunding.safe exec ok
  refine ⟨movement,ok,report,altered (.inr (.inl (by simp))),changed ?_⟩
  have first := (admit_iff.mp admitted).2.1
  change CurlCredentials.Projection.validate witness.config.scheme witness.source ≠ some none
  rw [first]
  decide

end SoraSwap.NativeCurlEvidence
