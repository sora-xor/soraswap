/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10HostReceipt
import SoraSwap.CodeC10IntervalOutput

/-! A private checker for a captured response. Resolve the selected
native slices against the verified receipt on both sides of the exact
guest result. Only the returned bytes are a candidate for publication. -/
namespace SoraSwap.NativeC10ReceiptOutput
open CodeC10ChildTree (Choice Env)
open CodeC10ChildLaunch (Registry)
open NativeC10Controller (History)
open NativeC10Consent (Users Limits)
open CodeC10Policy (Loaded)
open NativeC10Registry (Context Capture)
open NativeC10Routing (Domains)
open NativeC10Privacy (View)
open NativeC10Authority (Invocation)
open NativeOwnerRules (Encoding)
open NativeScale (Layout Matches)
open NativeProgram (Store)
open CodeC10HostQueue (Input State Pricing change)
open CodeC10Queue (Valid Catalog)
open CodeC10Exposure (Run Literals)
open CodeC10HostFrame (Word)
open SigningFiles (Bytes)
open NativeC10Package (Record)
open NativeC10JournalReceipt (Settled paths)
open CodeC10ArgumentBrowser (Seed)
open IdSyntax (Profile)

variable {n : Nat}

open NativeC10ChildReceipt (Pair Transcript Source Equivalent)
open CodeC10DeliveryTree (Hint)
open CodeC10ChildIsolation (Parallel)
open CodeC10ReturnTree (Trace)
open CodeC10MemoryPort (Mirrors)

variable {env : Env} {profile : Profile} {fuel : Nat} {hints : List Hint} {ss : List Trace}

open NativeC10PrincipalReceipt (Rules)
open CodeC10PriceDebit (Reading)
open CodeC10PriceSchedule (production)

open NativeC10PriceReceipt (Priced)

open NativeC10HostReceipt (fromRows)
open NativeC10Privacy (Codec Slice select source)
open CodeC10ChildJournal (Observation)
open CodeC10HostBuild (sample)
open CodeC10Slices (captured)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open MultiSigner (events)

structure Plan (n : Nat) where
  codec : Codec n
  before : List Slice
  after : List Slice
  reads : List (Bool × Bytes)
  forms : Codecs
  credentials : Credentials
  idle : List Nat
  texts : List String
  keys : List String

def matchesRead (plan : Plan n) (raw : Bytes) :=
  plan.reads.all Prod.fst && decide (captured plan.reads = raw)

def render (profile : Profile) (chain : UInt16) (fuel : Nat) (t : Transcript n)
    (tr : View n) (plan : Plan n) (result : List (Input n) × Priced) : Option Bytes := do
  let (xs,(((j,out),_),_)) := result
  let front ← select plan.codec tr plan.before
  let back ← select plan.codec tr plan.after
  let raw ← CodeC10IntervalOutput.release profile chain j (t.record xs) out.children fuel
    plan.forms plan.credentials plan.idle plan.texts plan.keys front back
  guard (matchesRead plan raw)
  return raw

def publish (profile : Profile) (e : Seed) (env : Env) (codes : List Nat)
    (ctx : Context) (hist : History) (states : Capture) (i : Invocation) (enc : Encoding)
    (chain : UInt16) (m : Layout n) (protect : Users) (limit : Limits) (strict : Bool)
    (d : Domains) (w : Store) (query : Option Catalog) (fees : Pricing n) (s : State n)
    (names : CodePublicFrame.Names n) (lit : Literals) (fuel : Nat) (choices : List Choice)
    (hints : List Hint) (ss : List Trace) (rules : Rules) (ms : List Reading)
    (t : Transcript n) (es : List Observation) (tr : View n) (plan : Plan n) : Option Bytes :=
  (fromRows profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr).bind
    (render profile chain fuel t tr plan)

variable {rules : Rules} {ms : List Reading} {chain : UInt16} {t : Transcript n} {xs : List (Input n)}
variable {e : Seed} {codes : List Nat}
    {ctx : Context} {hist : History} {states : Capture} {i : Invocation} {enc : Encoding}
    {m : Layout n} {protect : Users} {limit : Limits} {strict : Bool}
    {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n} {s : State n}
    {names : CodePublicFrame.Names n} {lit : Literals} {choices others : List Choice}
    {tr : View n} {mem : CodeC10Region.Memory}
variable {es : List Observation} {a : Priced} {plan : Plan n} {raw : Bytes}

theorem rendered :
    render profile chain fuel t tr plan (xs,a) = some raw ↔
    ∃ front back, select plan.codec tr plan.before = some front ∧
      select plan.codec tr plan.after = some back ∧
      CodeC10IntervalOutput.release profile chain a.1.1.1 (t.record xs) a.1.1.2.children fuel
        plan.forms plan.credentials plan.idle plan.texts plan.keys front back = some raw ∧
      (∀ f ∈ plan.reads, f.1 = true) ∧ captured plan.reads = raw := by
  rcases a with ⟨⟨⟨j,out⟩,bills⟩,prices⟩
  constructor
  · intro ok
    simp only [render,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨front,h,back,seen,raw,pass,_,read,rfl⟩ := ok
    have done : matchesRead plan raw = true := by
      unfold guard at read
      split at read <;> first | assumption | contradiction
    rw [matchesRead,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at done
    exact ⟨front,back,h,seen,pass,done⟩
  · rintro ⟨front,back,h,seen,pass,done,matchRead⟩
    simp [render,h,seen,pass,guard,matchesRead,matchRead,List.all_eq_true.mpr done]

theorem accepted :
    publish profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan = some raw ↔
    ∃ xs a, fromRows profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr = some (xs,a) ∧
      render profile chain fuel t tr plan (xs,a) = some raw := by
  simp only [publish,Option.bind_eq_some_iff,Prod.exists]

theorem refused
    (bad : fromRows profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr = none) :
    publish profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan = none := by
  rw [publish,bad,Option.bind_none]

theorem failedRead {bs} (bad : (false,bs) ∈ plan.reads) :
    publish profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan = none := by
  cases result : publish profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan with
  | none => rfl
  | some _ =>
    obtain ⟨_,_,_,out⟩ := accepted.mp result
    obtain ⟨_,_,_,_,_,all,_⟩ := rendered.mp out
    exact False.elim (by cases all _ bad)

theorem mismatch (different : captured plan.reads ≠ raw) :
    publish profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan ≠ some raw := by
  intro ok
  obtain ⟨_,_,_,out⟩ := accepted.mp ok
  obtain ⟨_,_,_,_,_,_,eq⟩ := rendered.mp out
  exact different eq

theorem unavailable {slice : Slice}
    (inPlan : slice ∈ plan.before ∨ slice ∈ plan.after)
    (missing : ∀ bytes, source plan.codec tr slice.channel = some bytes →
      bytes.length < slice.offset + slice.count) :
    publish profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan = none := by
  cases result : publish profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan with
  | none => rfl
  | some _ =>
    obtain ⟨_,_,_,out⟩ := accepted.mp result
    obtain ⟨_,_,l,r,_⟩ := rendered.mp out
    have hit := inPlan.elim ((NativeC10Privacy.lengths l).2 slice)
      ((NativeC10Privacy.lengths r).2 slice)
    obtain ⟨bytes,found,bound⟩ := hit
    exact False.elim (Nat.not_lt.mpr bound (missing bytes found))

theorem observed
    (coverage : CodeC10Coverage.Verified env.files env.bundle env.table)
    (source : CodeC10Exposure.Checked env.files env.bundle names lit (t.record xs))
    (valid : Valid change s.queued)
    (pass : fromRows profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr = some (xs,a)) :
    NativeC10Privacy.observe m d w query (production fees) s xs = some tr := by
  have ok := (NativeC10HostReceipt.rows.mp pass).2
  have built := (NativeC10HostReceipt.accepted.mp ok).1
  have fresh := CodeC10HostBuild.preparedInputs built
  have same := NativeC10HostReceipt.captured (pair := a.1.1) (t := t) built
  simp only [NativeC10HostReceipt.verify,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,gate,_,_,rfl,_⟩ := ok
  unfold guard at gate
  split at gate
  case isFalse => contradiction
  rename_i h
  rw [← same] at h
  simp only [NativeC10JournalReceipt.check,NativeC10Package.verify,
    NativeC10Payment.verify,NativeC10Registered.verify,
    NativeC10Invocation.verify,NativeC10Deployment.verify,Bool.and_eq_true] at h
  have seen := h.2.2.1.1.2.1.1.2.1.1
  exact ((NativeC10Verification.verified coverage source rfl fresh valid).mp seen).2.1

def recorded (t : Transcript n) (es : List Observation) : Run n Word :=
  ⟨t.p,t.s,t.xs,t.d,t.m,t.ticks,es⟩

structure Released (profile : Profile) (chain : UInt16) (pair : Pair) (r : Run n Word)
    (tr : View n) (plan : Plan n) (ticket : AssetIntent.Ticket) (raw : Bytes) : Prop where
  reads : (∀ f ∈ plan.reads, f.1 = true) ∧ captured plan.reads = raw
  slices : ∀ a ∈ plan.before ++ plan.after, ∃ bytes, source plan.codec tr a.channel = some bytes ∧
      a.offset + a.count ≤ bytes.length
  signer : CredentialBinding.Uses (events r.xs) ticket.key
  stream : ∃ front back, select plan.codec tr plan.before = some front ∧
    select plan.codec tr plan.after = some back ∧
    front.length = (plan.before.map Slice.count).sum ∧
    back.length = (plan.after.map Slice.count).sum ∧
    CodeC10IntervalOutput.Protected profile chain pair.1 r pair.2.children ticket
      plan.forms plan.credentials plan.idle plan.texts plan.keys front back raw

theorem released {ticket : AssetIntent.Ticket}
    (guarded : CodeC10ArgumentOutput.Guarded profile chain a.1.1.1 (t.record xs) ticket)
    (used : CredentialBinding.Uses (events t.xs) ticket.key)
    (out : render profile chain fuel t tr plan (xs,a) = some raw) :
    Released profile chain a.1.1 (t.record xs) tr plan ticket raw := by
  obtain ⟨front,back,l,r,pass,reads⟩ := rendered.mp out
  obtain ⟨left,one⟩ := NativeC10Privacy.lengths l
  obtain ⟨right,two⟩ := NativeC10Privacy.lengths r
  exact ⟨reads,fun u h => (List.mem_append.mp h).elim (one u) (two u),used,
    front,back,l,r,left,right,CodeC10IntervalOutput.protectedOutput guarded pass⟩

theorem signer {ticket : AssetIntent.Ticket} {pair : Pair} {r : Run n Word} {bs view part : Bytes}
    (out : Released profile chain pair r tr plan ticket raw) (hit : List.IsInfix bs raw)
    (seen : CurlRelease.Reading bs view) (cut : List.IsInfix part view) :
    PrivateCoverage.Protected (r.p.secret ticket.key) bs ∧
      ∀ word, SignerSpelling.Spelling (r.p.secret ticket.key) word → ¬List.IsInfix word part := by
  obtain ⟨_,_,_,_,_,_,ok⟩ := out.stream
  have guard := ((ok.intervals bs hit).2.1 ticket.key (.inl out.signer))
  exact ⟨guard.1,guard.2 _ _ seen cut⟩


def Sound (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (catalog : List CodeC10Selectors.Row) (messages : List Bytes) :=
  ∀ {n : Nat} {ctx : Context} {hist : History} {states : Capture} {i : Invocation}
    {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {limit : Limits}
    {strict : Bool} {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n}
    {s : State n} {names : CodePublicFrame.Names n} {lit : Literals}
    {profile : Profile} {e : Seed} {resolve : Registry} {fuel : Nat} {choices : List Choice} {hints : List Hint}
    {t : Transcript n} {tr : View n} {ss : List Trace} {rules : Rules} {ms : List Reading}
    {es : List Observation} {plan : Plan n} {raw : Bytes},
    let env : Env := ⟨files,bundle,table,resolve⟩
    i.catalog = catalog → Source bundle names lit (recorded t es) →
    Valid change s.queued → w.consistent →
    Matches m t.s w.numeric.ledger → NativePolicy.Aligned m t.s w →
    publish profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan = some raw →
    ∃ xs a v cs rs log call approval req,
      fromRows profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr = some (xs,a) ∧
      NativeC10Privacy.observe m d w query (production fees) s xs = some tr ∧
      tr.outcome = some ⟨none,log⟩ ∧
      Record files codes bundle table messages ctx hist states i enc chain
        m protect limit strict d w v (t.record xs) xs tr (paths a.1.1.2.principals)
        names lit cs rs log call approval req ∧
      Settled (t.record xs) xs a.1.1.2.principals s query (production fees) call tr ∧
      NativeC10HostReceipt.Origins files codes ctx hist states i enc w tr xs ∧
      Released profile chain a.1.1 (t.record xs) tr plan approval.ticket raw

theorem sound {files codes bundle table catalog messages}
    (coverage : CodeC10Coverage.Verified files bundle table)
    (cert : NativeC10HostReceipt.Sound files codes bundle table catalog messages) :
    Sound files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit
    profile e resolve fuel choices hints t tr ss rules ms es plan raw env
    exactCatalog src valid initial prior aligned pass
  obtain ⟨xs,⟨⟨⟨j,out⟩,bills⟩,prices⟩,checked,result⟩ := accepted.mp pass
  obtain ⟨tags,host⟩ := NativeC10HostReceipt.rows.mp checked
  have calls := (NativeC10HostReceipt.recovered.mp tags).1
  have eq : NativeC10HostReceipt.record t (xs.map sample) = recorded t es := by
    simp only [NativeC10HostReceipt.record,recorded,calls]
  rw [← eq] at src
  have proof := cert exactCatalog src valid initial prior aligned host
  obtain ⟨auth,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    v,cs,rs,log,call,approval,req,rec,_,settled,output,args,_⟩ := proof
  exact ⟨_,_,v,cs,rs,log,call,approval,req,checked,
    observed coverage rec.checked valid checked,rec.receipt.native.visible,rec,settled,auth,
    released args output.1 result⟩

theorem sameRender {u v : List (Input n) × Priced}
    (eq : NativeC10HostReceipt.Related u v) :
    render profile chain fuel t tr plan u = render profile chain fuel t tr plan v := by
  rcases u with ⟨xs,⟨⟨pair,a⟩,b⟩⟩
  rcases v with ⟨ys,⟨⟨other,g⟩,h⟩⟩
  have ids : xs = ys := eq.1
  have related : Equivalent pair other := eq.2.1.1
  subst ys
  rcases pair with ⟨j,out⟩
  rcases other with ⟨k,next⟩
  simp only [render,CodeC10IntervalOutput.isolated related.1 related.2.2]

theorem mirrored (safe : CodeC10ArgumentIsolation.Safe profile chain t.d.users e t.s t.xs mem)
    (parallel : Parallel choices others) :
    Mirrors Eq (publish profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan)
      (publish profile {e with mem := mem} env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel others hints ss rules ms t es tr plan) := by
  intro raw ok
  obtain ⟨xs,a,hit,out⟩ := accepted.mp ok
  obtain ⟨stamps,pass⟩ := NativeC10HostReceipt.rows.mp hit
  obtain ⟨⟨ys,b⟩,done,eq⟩ := NativeC10HostReceipt.mirrored safe parallel _ pass
  rw [sameRender eq] at out
  have ids : xs = ys := eq.1
  subst ys
  exact ⟨raw,accepted.mpr ⟨xs,b,NativeC10HostReceipt.rows.mpr ⟨stamps,done⟩,out⟩,rfl⟩

theorem isolated (safe : CodeC10ArgumentIsolation.Safe profile chain t.d.users e t.s t.xs mem)
    (parallel : Parallel choices others) :
    publish profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan =
    publish profile {e with mem := mem} env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel others hints ss rules ms t es tr plan := by
  simpa using CodeC10GuestPrivacy.project (obs := id) (mirrored safe parallel)
    (mirrored safe.symm parallel.symm) (fun _ _ eq => eq)

end SoraSwap.NativeC10ReceiptOutput
