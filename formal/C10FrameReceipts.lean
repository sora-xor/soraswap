/- SPDX-License-Identifier: Apache-2.0 -/
import C10Publication
import SoraSwap.CodeC10FrameTree

/-! Check native settlement against asset instructions from the log
interpreter. Tree reconstruction changes, while the receipt, journal
comparison, signed argument selection and settlement checks stay fixed. -/
namespace FrameReceipts
open SoraSwap
open NativeC10ChildReceipt (Transcript Source)
open CodeC10ChildTree (Choice Env Output Complete)
open CodeC10ChildLaunch (Registry)
open NativeC10ArgumentReceipt (Issued)
open CodeC10GuestTree (Tree Principal Closed)
open CodeC10GuestJournal (Effects)
open NativeC10GuestReceipt (Live)
open NativeC10Controller (History)
open NativeC10Consent (Users Limits)
open CodeC10Policy (Loaded)
open NativeC10Registry (Context Capture)
open NativeC10Route (Site Reached)
open NativeC10Routing (Domains)
open NativeC10Privacy (View)
open NativeC10Authority (Invocation)
open NativeOwnerRules (Encoding)
open NativeScale (Layout Matches)
open NativeProgram (Store)
open CodeC10HostQueue (Input State Pricing change)
open CodeC10Queue (Valid Catalog)
open CodeC10HostBatch (prepared)
open CodeC10Exposure (Run Checked Literals)
open CodeC10HostFrame (Word)
open SigningFiles (Bytes)
open CodeC10ByteAudit (Evidence)
open NativeC10Package (Record)
open NativeC10JournalReceipt (Settled ProtectedOutput Observed endpoint paths)
open CodeC10ArgumentBrowser (Seed)
open CodeC10ArgumentSelection (start)
open CodeC10ArgumentPayment (Paid reissue)
open MultiSigner (events)
open SignerTimeline (Event)
open IdSyntax (Profile)

variable {n : Nat}

def verify (profile : Profile) (e : Seed) (env : Env) (codes : List Nat)
    (ctx : Context) (hist : History) (states : Capture) (i : Invocation) (enc : Encoding)
    (chain : UInt16) (m : Layout n) (protect : Users) (limit : Limits) (strict : Bool)
    (d : Domains) (w : Store) (query : Option Catalog) (fees : Pricing n) (s : State n)
    (names : CodePublicFrame.Names n) (lit : Literals) (fuel : Nat) (choices : List Choice)
    (t : Transcript n) (xs : List (Input n)) (tr : View n) :
    Option (CodeC10GuestCalls.Invocation × Output) := do
  let r := t.record xs
  let j ← start profile chain r.d.users e r.s r.xs
  let out ← CodeC10FrameTree.run env fuel j choices
  guard (CodeC10ChildJournal.compare out.principals r.calls)
  guard (NativeC10JournalReceipt.check env.files codes env.table ctx hist states i enc chain m
    protect limit strict d w query fees s names lit j out.principals r xs tr)
  return (j,out)

theorem compared (profile : Profile) (e : Seed) (env : Env) (codes : List Nat)
    (ctx : Context) (hist : History) (states : Capture) (i : Invocation) (enc : Encoding)
    (chain : UInt16) (m : Layout n) (protect : Users) (limit : Limits) (strict : Bool)
    (d : Domains) (w : Store) (query : Option Catalog) (fees : Pricing n) (s : State n)
    (names : CodePublicFrame.Names n) (lit : Literals) (fuel : Nat) (choices : List Choice)
    (t : Transcript n) (xs : List (Input n)) (tr : View n) :
    verify profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices t xs tr =
    NativeC10ChildReceipt.verify profile e env codes ctx hist states i enc chain m protect limit
      strict d w query fees s names lit fuel choices t xs tr := by
  simp only [verify,NativeC10ChildReceipt.verify,bind]
  cases go : start profile chain (t.record xs).d.users e (t.record xs).s (t.record xs).xs with
  | none => rfl
  | some j =>
    simp only [Option.bind_some,CodeC10FrameTree.equal (CodeC10FrameSetup.selected go)]

def Sound (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (catalog : List CodeC10Selectors.Row) (messages : List Bytes) :=
  ∀ {n : Nat} {ctx : Context} {hist : History} {states : Capture} {i : Invocation}
    {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {limit : Limits}
    {strict : Bool} {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n}
    {s : State n} {names : CodePublicFrame.Names n} {lit : Literals} {j : CodeC10GuestCalls.Invocation}
    {profile : Profile} {e : Seed} {resolve : Registry} {fuel : Nat} {choices : List Choice}
    {t : Transcript n} {xs : List (Input n)} {tr : View n} {out : Output},
    let env : Env := ⟨files,bundle,table,resolve⟩
    let r := t.record xs
    let ps := out.principals
    i.catalog = catalog → Source bundle names lit r →
    prepared r.d.resolve xs → Valid change s.queued → w.consistent →
    Matches m r.s w.numeric.ledger → NativePolicy.Aligned m r.s w →
    verify profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices t xs tr = some (j,out) →
    CodeC10FrameTree.Traced j out ∧ Complete env j choices out ∧
    Closed files bundle table j out.children ps ∧
    CodeC10GuestQueue.Aligned CodeC10GuestJournal.Corresponds ps r.calls ∧
    endpoint files codes ctx hist states i enc w = some (CodeC10Chain.qualified (j.image,j.root)) ∧
    Effects r xs ps s query fees ∧
    (∀ i ∈ xs, Live files i) ∧ (∀ e ∈ r.calls, Evidence files table e) ∧
    ∃ v cs rs log call a req, Record files codes bundle table messages ctx hist states i enc chain
      m protect limit strict d w v r xs tr (paths ps) names lit cs rs log call a req ∧
      Settled r xs ps s query fees call tr ∧ ProtectedOutput r j a.ticket.key ∧
      CodeC10ArgumentOutput.Guarded profile chain j r a.ticket ∧
      CodeC10ArgumentCatalog.Matches j.image j.root a.ticket.signature ∧
      Issued profile chain e j r tr call a req ∧
      ∃ os, reissue profile chain j r a = some os ∧
        NativeC10Settlement.Settlement m w v (MultiSigner.ledger r.s r.xs) os rs

theorem sound {files codes bundle table catalog messages}
    (cert : NativeC10ChildReceipt.Sound files codes bundle table catalog messages) :
    Sound files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit j
    profile e resolve fuel choices t xs tr out env r ps exactCatalog source ready valid
    initial prior aligned pass
  have orig := pass
  rw [compared] at orig
  have result := cert exactCatalog source ready valid initial prior aligned orig
  refine ⟨?_,result⟩
  obtain ⟨_,_,ran,linked⟩ := result.1
  simp only [verify,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at pass
  obtain ⟨_,go,_,_,_,_,_,_,rfl,rfl⟩ := pass
  exact CodeC10FrameTree.trace linked (CodeC10FrameSetup.selected go) ran (List.Subset.refl _)

theorem published : Sound compiled registryCodes bundle targetCalls selectors signingBytes :=
  sound childReceipts

open NativeC10ChildReceipt (Pair Equivalent observation)
open CodeC10ChildIsolation (Parallel)
open CodeC10GuestIsolation (Same Children)
open CodeC10MemoryPort (Mirrors)

variable {profile : Profile} {e : Seed} {env : Env} {codes : List Nat}
    {ctx : Context} {hist : History} {states : Capture} {i : Invocation} {enc : Encoding}
    {chain : UInt16} {m : Layout n} {protect : Users} {limit : Limits} {strict : Bool}
    {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n} {s : State n}
    {names : CodePublicFrame.Names n} {lit : Literals} {fuel : Nat} {choices others : List Choice}
    {t : Transcript n} {xs : List (Input n)} {tr : View n} {mem : CodeC10Region.Memory}

theorem mirrored (safe : CodeC10ArgumentIsolation.Safe profile chain t.d.users e t.s t.xs mem)
    (parallel : Parallel choices others) :
    Mirrors Equivalent (verify profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices t xs tr)
      (verify profile {e with mem := mem} env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel others t xs tr) := by
  rw [compared,compared]
  exact NativeC10ChildReceipt.mirrored safe parallel

/-- Retain the projected state for internal comparison only. -/
def state (step : Nat) (j : CodeC10GuestCalls.Invocation) :=
  CodeC10FrameMachine.execute j.ctx j.root j.regs j.mem step

def statesAt (step : Nat) : Nat → List Tree → List (Option CodeC10Guest.State)
  | 0,_ => []
  | _+1,[] => []
  | k+1,.node j sub :: tail => state step j :: (statesAt step k sub ++ statesAt step k tail)

def snapshot (step depth : Nat) (a : Pair) :=
  (observation a,state step a.1,statesAt step depth a.2.children)

theorem sameState {j k} (eq : Same j k) (step : Nat) : state step j = state step k := by
  cases eq with
  | @replace m ok =>
    cases init : CodeC10Guest.setup j.ctx j.root j.regs with
    | none => simp only [state,CodeC10FrameMachine.execute,init,bind,Option.bind_none]
    | some d => exact (CodeC10FrameCalls.hidden (j := j) init (ok d init) step).2

theorem sameChildren {as bs} (eq : Children as bs) (step depth : Nat) :
    statesAt step depth as = statesAt step depth bs := by
  induction eq generalizing depth with
  | nil => rfl
  | cons same _ _ inner later =>
    cases depth with
    | zero => rfl
    | succ depth => rw [statesAt,statesAt,sameState same,inner depth,later depth]

theorem isolated (safe : CodeC10ArgumentIsolation.Safe profile chain t.d.users e t.s t.xs mem)
    (parallel : Parallel choices others) (step depth : Nat) :
    (verify profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices t xs tr).map (snapshot step depth) =
    (verify profile {e with mem := mem} env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel others t xs tr).map (snapshot step depth) := by
  refine CodeC10GuestPrivacy.project (mirrored safe parallel) (mirrored safe.symm parallel.symm) ?_
  intro a b equivalent
  obtain ⟨done,calls⟩ := CodeC10GuestIsolation.outputs equivalent.1
  simp only [snapshot,observation,done,calls,equivalent.2.1,sameState equivalent.1,
    sameChildren equivalent.2.2]

open CodeC10DeliveryTree (Hint)
open CodeC10ReturnTree (Trace)
open NativeC10PrincipalReceipt (Rules)
open CodeC10PriceDebit (Reading)
open CodeC10PriceSchedule (production)
open CodeC10ChildJournal (Observation)
open NativeC10HostReceipt (fromRows)
open NativeC10ReceiptOutput (Plan publish recorded Released)

/-- Reconstruct the very same journal for which the signed response
was checked, including every principal caller and the signer's key. -/
def Presented (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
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
      Released profile chain a.1.1 (t.record xs) tr plan approval.ticket raw ∧
      verify profile e env codes ctx hist states i enc chain m protect limit strict d w query
        (production fees) s names lit fuel choices t xs tr = some a.1.1 ∧
      CodeC10FrameTree.Traced a.1.1.1 a.1.1.2 ∧
      ∀ bs view part, List.IsInfix bs raw → CurlRelease.Reading bs view → List.IsInfix part view →
        PrivateCoverage.Protected (t.p.secret approval.ticket.key) bs ∧
        ∀ word, SignerSpelling.Spelling (t.p.secret approval.ticket.key) word →
          ¬List.IsInfix word part

theorem presented {files codes bundle table catalog messages}
    (schemas : CodeC10ChildSchema.Verified files table)
    (chainCheck : CodeC10Chain.Verified files bundle table)
    (cert : NativeC10ReceiptOutput.Sound files codes bundle table catalog messages) :
    Presented files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit
    profile e resolve fuel choices hints t tr ss rules ms es plan raw env
    exactCatalog src valid initial prior aligned pass
  obtain ⟨xs,a,v,cs,rs,log,call,approval,req,checked,obs,out,rec,settled,origins,released⟩ :=
    cert exactCatalog src valid initial prior aligned pass
  have host := (NativeC10HostReceipt.rows.mp checked).2
  have payment := NativeC10HostReceipt.original (NativeC10HostReceipt.accepted.mp host).2
  rw [← compared] at payment
  refine ⟨xs,a,v,cs,rs,log,call,approval,req,checked,obs,out,rec,settled,origins,released,
    payment,?_,fun _ _ _ hit seen cut => NativeC10ReceiptOutput.signer released hit seen cut⟩
  simp only [verify,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at payment
  obtain ⟨j,go,o,ran,_,_,_,_,eq⟩ := payment
  rw [← eq]
  exact (CodeC10FrameTree.checked (env := env) schemas chainCheck
    (CodeC10FrameSetup.selected go) ran).2

theorem responses : Presented compiled registryCodes bundle targetCalls selectors signingBytes :=
  presented childSchemas linkedChain receiptOutputs

open Lean in
run_elab do
  for name in #[`FrameReceipts.compared,
      `FrameReceipts.sound,
      `FrameReceipts.published,
      `FrameReceipts.mirrored,
      `FrameReceipts.sameState,
      `FrameReceipts.sameChildren,
      `FrameReceipts.isolated,
      `FrameReceipts.presented,
      `FrameReceipts.responses] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end FrameReceipts
