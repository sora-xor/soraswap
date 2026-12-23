/- SPDX-License-Identifier: Apache-2.0 -/
import C10FrameReceipts
import SoraSwap.CodeC10OwnerEvidence
import SoraSwap.CodeC10OwnerCursors

/-! A stricter offline publication gate. Limit host ports and clear OUTPUT
before installing arguments. Independently require owner-checked completion
of the same root and children whose principal ledger and reply are checked. -/
namespace OwnerReceipts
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
open NativeC10ChildReceipt (Transcript Source Equivalent)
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
open CodeC10ChildJournal (Observation)
open NativeC10ReceiptOutput (Plan render recorded Released)
open CodeC10OwnerTree (Policy seed wrap check Certified)

def publish (policy : Policy) (profile : Profile) (e : Seed) (env : Env) (codes : List Nat)
    (ctx : Context) (hist : History) (states : Capture) (i : Invocation) (enc : Encoding)
    (chain : UInt16) (m : Layout n) (protect : Users) (limit : Limits) (strict : Bool)
    (d : Domains) (w : Store) (query : Option Catalog) (fees : Pricing n) (s : State n)
    (names : CodePublicFrame.Names n) (lit : Literals) (fuel : Nat) (choices : List Choice)
    (hints : List Hint) (ss : List Trace) (rules : Rules) (ms : List Reading)
    (t : Transcript n) (es : List Observation) (tr : View n) (plan : Plan n) : Option Bytes :=
 do
  let pair ← fromRows profile (seed policy e) env codes ctx hist states i enc chain m protect limit
    strict d w query fees s names lit fuel (wrap policy choices) hints ss rules ms t es tr
  guard (check policy fuel pair.2.1.1.1 pair.2.1.1.2)
  guard (CodeC10OwnerCursors.check policy fuel pair.2.1.1.1 pair.2.1.1.2 ms)
  render profile chain fuel t tr plan pair

variable {policy : Policy}
variable {rules : Rules} {ms : List Reading} {chain : UInt16} {t : Transcript n} {xs : List (Input n)}
variable {e : Seed} {codes : List Nat}
    {ctx : Context} {hist : History} {states : Capture} {i : Invocation} {enc : Encoding}
    {m : Layout n} {protect : Users} {limit : Limits} {strict : Bool}
    {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n} {s : State n}
    {names : CodePublicFrame.Names n} {lit : Literals} {choices others : List Choice}
    {tr : View n} {mem : CodeC10Region.Memory}
variable {es : List Observation} {a : Priced} {plan : Plan n} {raw : Bytes}

theorem accepted :
    publish policy profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan = some raw ↔
    ∃ xs a, fromRows profile (seed policy e) env codes ctx hist states i enc chain m protect limit
      strict d w query fees s names lit fuel (wrap policy choices) hints ss rules ms t es tr = some (xs,a) ∧
      check policy fuel a.1.1.1 a.1.1.2 ∧
      CodeC10OwnerCursors.check policy fuel a.1.1.1 a.1.1.2 ms ∧
      render profile chain fuel t tr plan (xs,a) = some raw := by
  simp only [publish,bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨xs,a⟩,ran,_,ok,_,cs,out⟩
    refine ⟨xs,a,ran,?_,?_,out⟩
    · unfold guard at ok
      split at ok <;> first | assumption | contradiction
    · unfold guard at cs
      split at cs <;> first | assumption | contradiction
  · rintro ⟨xs,a,ran,ok,cs,out⟩
    exact ⟨(xs,a),ran,(),by simp [guard,ok],(),by simp [guard,cs],out⟩

def Presented (policy : Policy) (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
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
    publish policy profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan = some raw →
    ∃ xs a v cs rs log call approval req,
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
    (policy : Policy) (schemas : CodeC10ChildSchema.Verified files table)
    (chainCheck : CodeC10Chain.Verified files bundle table)
    (cert : FrameReceipts.Presented files codes bundle table catalog messages) :
    Presented policy files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit
    profile e resolve fuel choices hints t tr ss rules ms es plan raw env
    exactCatalog src valid initial prior aligned pass
  obtain ⟨xs,a,ran,gate,cursors,output⟩ := accepted.mp pass
  have forward := NativeC10ReceiptOutput.accepted.mpr ⟨xs,a,ran,output⟩
  obtain ⟨ys,b,v,cs,rs,log,call,approval,req,checked,obs,out,rec,settled,origins,released,
    pay,traced,signer⟩ := cert exactCatalog src valid initial prior aligned forward
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (ran.symm.trans checked))
  have both : Certified policy a.1.1.1 a.1.1.2 ∧
      CodeC10OwnerCursors.Matched policy fuel a.1.1.1 a.1.1.2 ms := by
    simp only [FrameReceipts.verify,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at pay
    obtain ⟨j,start,o,tree,_,_,_,_,eq⟩ := pay
    rw [← eq] at gate cursors ⊢
    rw [CodeC10FrameTree.equal (CodeC10FrameSetup.selected start)] at tree
    have built := CodeC10ChildTree.complete (env := env) schemas chainCheck tree
    exact ⟨CodeC10OwnerTree.certified (CodeC10OwnerTree.selected start) built gate,
      CodeC10OwnerCursors.matched built cursors⟩
  exact ⟨xs,a,v,cs,rs,log,call,approval,req,checked,obs,out,rec,settled,origins,released,
    pay,traced,both.1,CodeC10OwnerEvidence.evidence both.1 traced,both.2,signer⟩

theorem responses (policy : Policy) :
    Presented policy compiled registryCodes bundle targetCalls selectors signingBytes :=
  presented policy childSchemas linkedChain FrameReceipts.responses

theorem mirrored (safe : CodeC10ArgumentIsolation.Safe profile chain t.d.users e t.s t.xs mem)
    (parallel : Parallel choices others) :
    Mirrors Eq (publish policy profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan)
      (publish policy profile {e with mem := mem} env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel others hints ss rules ms t es tr plan) := by
  intro raw ok
  obtain ⟨xs,a,hit,gate,cursors,out⟩ := accepted.mp ok
  obtain ⟨stamps,pass⟩ := NativeC10HostReceipt.rows.mp hit
  have bound : CodeC10ArgumentIsolation.Safe profile chain t.d.users (seed policy e) t.s t.xs
      (CodeC10OwnerReset.reset mem) := CodeC10OwnerReset.root safe
  obtain ⟨⟨ys,b⟩,done,eq⟩ := NativeC10HostReceipt.mirrored bound
    (CodeC10OwnerTree.parallel (policy := policy) parallel) _ pass
  rw [NativeC10ReceiptOutput.sameRender eq] at out
  have related : Equivalent a.1.1 b.1.1 := eq.2.1.1
  rw [CodeC10OwnerTree.isolated (other := b.1.1.2) related.1 related.2.2] at gate
  rw [CodeC10OwnerCursors.isolated (other := b.1.1.2) related.1 related.2.2] at cursors
  have ids : xs = ys := eq.1
  subst ys
  exact ⟨raw,accepted.mpr ⟨xs,b,NativeC10HostReceipt.rows.mpr ⟨stamps,done⟩,gate,cursors,out⟩,rfl⟩

theorem isolated (safe : CodeC10ArgumentIsolation.Safe profile chain t.d.users e t.s t.xs mem)
    (parallel : Parallel choices others) :
    publish policy profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan =
    publish policy profile {e with mem := mem} env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel others hints ss rules ms t es tr plan := by
  simpa using CodeC10GuestPrivacy.project (obs := id) (mirrored safe parallel)
    (mirrored safe.symm parallel.symm) (fun _ _ eq => eq)

open Lean in
run_elab do
  for name in #[`OwnerReceipts.accepted,
      `OwnerReceipts.presented,
      `OwnerReceipts.responses,
      `OwnerReceipts.mirrored,
      `OwnerReceipts.isolated] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end OwnerReceipts
