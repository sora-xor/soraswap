/- SPDX-License-Identifier: Apache-2.0 -/
import C10ScrubReceipts
import SoraSwap.CodeC10ScrubReplayTree

/-! Replay captured heap and stack writes before constructing the signed
response. Each successful publication explains the nonzero stack bytes
of every loaded program by its own final public writes or snapshot. -/
namespace ScrubReplayed
open SoraSwap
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
open CodeC10Exposure (Literals)
open SigningFiles (Bytes)
open NativeC10Package (Record)
open NativeC10JournalReceipt (Settled paths)
open CodeC10ArgumentBrowser (Seed)
open IdSyntax (Profile)

variable {n : Nat}
open NativeC10ChildReceipt (Transcript Source)
open CodeC10DeliveryTree (Hint)
open CodeC10ReturnTree (Trace)

variable {env : Env} {profile : Profile} {fuel : Nat} {hints : List Hint} {ss : List Trace}
open NativeC10PrincipalReceipt (Rules)
open CodeC10PriceDebit (Reading)
open CodeC10PriceSchedule (production)
open NativeC10HostReceipt (fromRows)
open CodeC10ChildJournal (Observation)
open NativeC10ReceiptOutput (Plan recorded Released)
open CodeC10OwnerTree (Policy seed wrap Certified)

open CodeC10ScrubTree (Prepared)
open CodeC10ScrubReplayTree (Batch Captured Explained Aligned capture)

def publish (policy : Policy) (profile : Profile) (launch : Batch) (env : Env) (codes : List Nat)
    (ctx : Context) (hist : History) (states : Capture) (i : Invocation) (enc : Encoding)
    (chain : UInt16) (m : Layout n) (protect : Users) (limit : Limits) (strict : Bool)
    (d : Domains) (w : Store) (query : Option Catalog) (fees : Pricing n) (s : State n)
    (names : CodePublicFrame.Names n) (lit : Literals) (fuel : Nat)
    (hints : List Hint) (ss : List Trace) (rules : Rules) (ms : List Reading)
    (t : Transcript n) (es : List Observation) (tr : View n) (plan : Plan n) : Option Bytes := do
  let p ← capture launch
  ScrubReceipts.publish policy profile p env codes ctx hist states i enc chain m protect limit
    strict d w query fees s names lit fuel hints ss rules ms t es tr plan

variable {policy : Policy}
variable {rules : Rules} {ms : List Reading} {chain : UInt16} {t : Transcript n}
variable {launch other : Batch} {codes : List Nat}
    {ctx : Context} {hist : History} {states : Capture} {i : Invocation} {enc : Encoding}
    {m : Layout n} {protect : Users} {limit : Limits} {strict : Bool}
    {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n} {s : State n}
    {names : CodePublicFrame.Names n} {lit : Literals}
    {tr : View n}
variable {es : List Observation} {plan : Plan n} {raw : Bytes}

theorem accepted :
    publish policy profile launch env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel hints ss rules ms t es tr plan = some raw ↔
    ∃ p, Captured launch p ∧
      ScrubReceipts.publish policy profile p env codes ctx hist states i enc chain m protect limit
        strict d w query fees s names lit fuel hints ss rules ms t es tr plan = some raw := by
  simp only [publish,bind,Option.bind_eq_some_iff,CodeC10ScrubReplayTree.captured]

theorem isolated (eq : Aligned launch other) :
    publish policy profile launch env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel hints ss rules ms t es tr plan =
    publish policy profile other env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel hints ss rules ms t es tr plan := by
  unfold publish
  have paired := CodeC10ScrubReplayTree.aligned eq
  generalize capture launch = x, capture other = y at *
  cases paired with
  | none => rfl
  | some same => exact ScrubReceipts.isolated same

theorem refused (bad : capture launch = none) :
    publish policy profile launch env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel hints ss rules ms t es tr plan = none := by
  simp [publish,bad]

def Presented (policy : Policy) (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (catalog : List CodeC10Selectors.Row) (messages : List Bytes) :=
  ∀ {n : Nat} {ctx : Context} {hist : History} {states : Capture} {i : Invocation}
    {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {limit : Limits}
    {strict : Bool} {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n}
    {s : State n} {names : CodePublicFrame.Names n} {lit : Literals}
    {profile : Profile} {launch : Batch} {resolve : Registry} {fuel : Nat} {hints : List Hint}
    {t : Transcript n} {tr : View n} {ss : List Trace} {rules : Rules} {ms : List Reading}
    {es : List Observation} {plan : Plan n} {raw : Bytes},
    let env : Env := ⟨files,bundle,table,resolve⟩
    i.catalog = catalog → Source bundle names lit (recorded t es) →
    Valid change s.queued → w.consistent →
    Matches m t.s w.numeric.ledger → NativePolicy.Aligned m t.s w →
    publish policy profile launch env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel hints ss rules ms t es tr plan = some raw →
    ∃ p e choices xs a v cs rs log call approval req,
      Captured launch p ∧ Explained launch e choices ∧ Prepared policy p e choices ∧
      fromRows profile (seed policy e) env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel (wrap policy choices) hints ss rules ms t es tr = some (xs,a) ∧
      NativeC10Privacy.observe m d w query (production fees) s xs = some tr ∧
      tr.outcome = some ⟨none,log⟩ ∧
      Record files codes bundle table messages ctx hist states i enc chain
        m protect limit strict d w v (t.record xs) xs tr (paths a.1.1.2.principals)
        names lit cs rs log call approval req ∧
      Settled (t.record xs) xs a.1.1.2.principals s query (production fees) call tr ∧
      NativeC10HostReceipt.Origins files codes ctx hist states i enc w tr xs ∧
      Released profile chain a.1.1 (t.record xs) tr plan approval.ticket raw ∧
      FrameReceipts.verify profile (seed policy e) env codes ctx hist states i enc chain m protect limit strict d w query
        (production fees) s names lit fuel (wrap policy choices) t xs tr = some a.1.1 ∧
      CodeC10FrameTree.Traced a.1.1.1 a.1.1.2 ∧
      Certified policy a.1.1.1 a.1.1.2 ∧ CodeC10OwnerEvidence.Evidence policy a.1.1.1 a.1.1.2 ∧
      CodeC10OwnerCursors.Matched policy fuel a.1.1.1 a.1.1.2 ms ∧
      ∀ bs view part, List.IsInfix bs raw → CurlRelease.Reading bs view → List.IsInfix part view →
        PrivateCoverage.Protected (t.p.secret approval.ticket.key) bs ∧
        ∀ word, SignerSpelling.Spelling (t.p.secret approval.ticket.key) word →
          ¬List.IsInfix word part

theorem presented {files codes bundle table catalog messages}
    (policy : Policy) (cert : ScrubReceipts.Presented policy files codes bundle table catalog messages) :
    Presented policy files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit
    profile launch resolve fuel hints t tr ss rules ms es plan raw env
    exactCatalog src valid initial prior aligned pass
  obtain ⟨p,ok,go⟩ := accepted.mp pass
  obtain ⟨e,choices,xs,a,v,cs,rs,log,call,approval,req,ready,seen⟩ :=
    cert exactCatalog src valid initial prior aligned go
  exact ⟨p,e,choices,xs,a,v,cs,rs,log,call,approval,req,ok,
    CodeC10ScrubReplayTree.explained ok ready,ready,seen⟩

theorem responses (policy : Policy) :
    Presented policy compiled registryCodes bundle targetCalls selectors signingBytes :=
  presented policy (ScrubReceipts.responses policy)

open Lean in
run_elab do
  for name in #[`ScrubReplayed.accepted,
      `ScrubReplayed.isolated,
      `ScrubReplayed.refused,
      `ScrubReplayed.presented,
      `ScrubReplayed.responses] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end ScrubReplayed
