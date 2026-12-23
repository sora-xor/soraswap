/- SPDX-License-Identifier: Apache-2.0 -/
import C10OwnerReceipts
import SoraSwap.CodeC10TagTree

/-! Derive the previous tag history and check cleanup for the root and
each child. Replay the ordinary tag decisions of every guest used in
the signed response, including non-asset services. -/
namespace TagReceipts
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
open NativeC10ReceiptOutput (Plan render recorded Released)
open CodeC10OwnerTree (Policy seed wrap check Certified)

open CodeC10ScrubTree (Prepared)
open CodeC10TagTree (Batch Captured Explained Aligned capture)

def publish (policy : Policy) (profile : Profile) (launch : Batch) (env : Env) (codes : List Nat)
    (ctx : Context) (hist : History) (states : Capture) (i : Invocation) (enc : Encoding)
    (chain : UInt16) (m : Layout n) (protect : Users) (limit : Limits) (strict : Bool)
    (d : Domains) (w : Store) (query : Option Catalog) (fees : Pricing n) (s : State n)
    (names : CodePublicFrame.Names n) (lit : Literals) (fuel : Nat)
    (hints : List Hint) (ss : List Trace) (rules : Rules) (ms : List Reading)
    (t : Transcript n) (es : List Observation) (tr : View n) (plan : Plan n) : Option Bytes := do
  let (e,choices) ← (capture launch).bind (CodeC10ScrubTree.prepare policy)
  let pair ← fromRows profile (seed policy e) env codes ctx hist states i enc chain m protect limit
    strict d w query fees s names lit fuel (wrap policy choices) hints ss rules ms t es tr
  guard (check policy fuel pair.2.1.1.1 pair.2.1.1.2)
  guard (CodeC10OwnerCursors.check policy fuel pair.2.1.1.1 pair.2.1.1.2 ms)
  guard (CodeC10TagOrdinary.check fuel pair.2.1.1.1 pair.2.1.1.2)
  render profile chain fuel t tr plan pair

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
    ∃ p e choices xs a, Captured launch p ∧ Prepared policy p e choices ∧
      fromRows profile (seed policy e) env codes ctx hist states i enc chain m protect limit
        strict d w query fees s names lit fuel (wrap policy choices) hints ss rules ms t es tr = some (xs,a) ∧
      check policy fuel a.1.1.1 a.1.1.2 ∧
      CodeC10OwnerCursors.check policy fuel a.1.1.1 a.1.1.2 ms ∧
      CodeC10TagOrdinary.check fuel a.1.1.1 a.1.1.2 ∧
      render profile chain fuel t tr plan (xs,a) = some raw := by
  simp only [publish,bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨e,cs⟩,⟨p,seen,ready⟩,⟨xs,a⟩,ran,_,gate,_,cur,_,tag,out⟩
    refine ⟨p,e,cs,xs,a,CodeC10TagTree.captured.mp seen,CodeC10ScrubTree.prepared.mp ready,
      ran,?_,?_,?_,out⟩
    · unfold guard at gate
      split at gate <;> first | assumption | contradiction
    · unfold guard at cur
      split at cur <;> first | assumption | contradiction
    · unfold guard at tag
      split at tag <;> first | assumption | contradiction
  · rintro ⟨p,e,cs,xs,a,seen,ready,ran,gate,cur,tag,out⟩
    exact ⟨(e,cs),⟨p,CodeC10TagTree.captured.mpr seen,CodeC10ScrubTree.prepared.mpr ready⟩,
      (xs,a),ran,(),by simp [guard,gate],(),by simp [guard,cur],(),by simp [guard,tag],out⟩

theorem isolated (eq : Aligned launch other) :
    publish policy profile launch env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel hints ss rules ms t es tr plan =
    publish policy profile other env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel hints ss rules ms t es tr plan := by
  rw [publish,publish,CodeC10TagTree.isolated eq policy]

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
      CodeC10TagOrdinary.Traced a.1.1.1 a.1.1.2 ∧ CodeC10TagOrdinary.Sites a.1.1.1 a.1.1.2 ∧
      ∀ bs view part, List.IsInfix bs raw → CurlRelease.Reading bs view → List.IsInfix part view →
        PrivateCoverage.Protected (t.p.secret approval.ticket.key) bs ∧
        ∀ word, SignerSpelling.Spelling (t.p.secret approval.ticket.key) word →
          ¬List.IsInfix word part

theorem presented {files codes bundle table catalog messages}
    (policy : Policy) (cert : OwnerReceipts.Presented policy files codes bundle table catalog messages) :
    Presented policy files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit
    profile launch resolve fuel hints t tr ss rules ms es plan raw env
    exactCatalog src valid initial prior aligned pass
  obtain ⟨p,e,choices,xs,a,ok,ready,ran,gate,cur,tag,out⟩ := accepted.mp pass
  have go := OwnerReceipts.accepted.mpr ⟨xs,a,ran,gate,cur,out⟩
  obtain ⟨ys,b,v,cs,rs,log,call,approval,req,read,obs,last,rec,settled,origins,released,
    pay,traced,owners,evidence,cursors,signer⟩ := cert exactCatalog src valid initial prior aligned go
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (ran.symm.trans read))
  have clean := CodeC10TagOrdinary.traced tag
  exact ⟨p,e,choices,xs,a,v,cs,rs,log,call,approval,req,ok,
    CodeC10TagTree.explained ok ready,ready,ran,obs,last,rec,settled,origins,released,
    pay,traced,owners,evidence,cursors,clean,CodeC10TagOrdinary.sites clean owners evidence,signer⟩

theorem responses (policy : Policy) :
    Presented policy compiled registryCodes bundle targetCalls selectors signingBytes :=
  presented policy (OwnerReceipts.responses policy)

open Lean in
run_elab do
  for name in #[`TagReceipts.accepted,
      `TagReceipts.isolated,
      `TagReceipts.refused,
      `TagReceipts.presented,
      `TagReceipts.responses] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end TagReceipts
