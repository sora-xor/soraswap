/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10ArgumentReceipt
import SoraSwap.CodeC10ChildIsolation

/-! Compute the entire guest journal before checking the supplied native
receipt. Event order comes from the host inputs and is compared to the
guest replay. No preconstructed tree or principal list is required. -/
namespace SoraSwap.NativeC10ChildReceipt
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

structure Transcript (n : Nat) where
  p : SignerTimeline.Population
  s : Ledger.State n
  xs : List (MultiSigner.Step p n)
  d : PostedHistory.Policy n
  m : WriterAmounts.Model n
  ticks : AssetIntent.Ticket → Option (SourceBatch.Tick n)

def Transcript.record (t : Transcript n) (xs : List (Input n)) : Run n Word :=
  ⟨t.p,t.s,t.xs,t.d,t.m,t.ticks,xs.map Input.event⟩

structure Source (bundle : List AssetAccess.Entry) (names : CodePublicFrame.Names n)
    (lit : Literals) (r : Run n Word) : Prop where
  entries : r.m.entries = bundle
  functions : r.m.functions = AssetBindings.all
  audit : SourceAudit.Reviewed r.d r.m r.ticks r.s r.xs
  capture : CodeC10Capture.Capture r.d r.m r.ticks r.s r.xs r.calls
  normal : CodePublicLog.Normal names r.d.resolve (CodeC10Exposure.ops r)
    (r.calls.map CodeC10Events.service)
  fixed : ∀ e ∈ r.calls, CodeC10Exposure.Fixed lit e

theorem observed {files bundle names lit} {r : Run n Word} {out : Output}
    (given : Source bundle names lit r)
    (seen : CodeC10ChildJournal.compare out.principals r.calls) :
    Observed files bundle names lit r out.principals :=
  ⟨given.entries,given.functions,given.audit,(CodeC10ChildJournal.exact.mp seen).1,
    given.capture,given.normal,given.fixed⟩

def verify (profile : Profile) (e : Seed) (env : Env) (codes : List Nat)
    (ctx : Context) (hist : History) (states : Capture) (i : Invocation) (enc : Encoding)
    (chain : UInt16) (m : Layout n) (protect : Users) (limit : Limits) (strict : Bool)
    (d : Domains) (w : Store) (query : Option Catalog) (fees : Pricing n) (s : State n)
    (names : CodePublicFrame.Names n) (lit : Literals) (fuel : Nat) (choices : List Choice)
    (t : Transcript n) (xs : List (Input n)) (tr : View n) :
    Option (CodeC10GuestCalls.Invocation × Output) := do
  let r := t.record xs
  let j ← start profile chain r.d.users e r.s r.xs
  let out ← CodeC10ChildTree.run env fuel j choices
  guard (CodeC10ChildJournal.compare out.principals r.calls)
  guard (NativeC10JournalReceipt.check env.files codes env.table ctx hist states i enc chain m
    protect limit strict d w query fees s names lit j out.principals r xs tr)
  return (j,out)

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
    Complete env j choices out ∧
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
    (schemas : CodeC10ChildSchema.Verified files table)
    (targets : CodeC10Chain.Verified files bundle table)
    (cert : NativeC10ArgumentReceipt.Sound files codes bundle table catalog messages) :
    Sound files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit j
    profile e resolve fuel choices t xs tr out env r ps exactCatalog source ready valid
    initial prior aligned pass
  simp only [verify,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at pass
  obtain ⟨root,started,result,ran,_,comp,_,guarded,rfl,rfl⟩ := pass
  simp [guard] at comp
  have tree := CodeC10ChildTree.complete schemas targets ran
  have closed := CodeC10ChildTree.closed tree
  have seen := observed (files := files) (out := result) source comp
  refine ⟨tree,closed,seen.order,cert exactCatalog closed seen rfl ready valid initial prior aligned ?_⟩
  exact Option.bind_eq_some_iff.mpr ⟨root,started,Option.bind_eq_some_iff.mpr ⟨_,guarded,rfl⟩⟩

open CodeC10ChildIsolation (Parallel)
open CodeC10GuestIsolation (Same)
open CodeC10MemoryPort (Mirrors)

abbrev Pair := CodeC10GuestCalls.Invocation × Output

def Equivalent (a b : Pair) :=
  Same a.1 b.1 ∧ CodeC10ChildIsolation.Equivalent a.2 b.2

def observation (pair : Pair) := (pair.1.done,pair.1.calls,pair.2.principals)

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
  intro pair accepted
  simp only [verify,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at accepted ⊢
  obtain ⟨j,startJ,out,ran,u,comp,v,checked,rfl⟩ := accepted
  obtain ⟨k,startK,same⟩ := CodeC10ArgumentIsolation.paired safe j startJ
  obtain ⟨other,done,eq⟩ := CodeC10ChildIsolation.paired same parallel out ran
  refine ⟨(k,other),⟨k,startK,other,done,u,?_,v,?_,rfl⟩,same,eq⟩
  · rw [← eq.1]
    exact comp
  · have name : k.source.name = j.source.name := by cases same; rfl
    rw [NativeC10JournalReceipt.check,← eq.1,name]
    exact checked

theorem isolated (safe : CodeC10ArgumentIsolation.Safe profile chain t.d.users e t.s t.xs mem)
    (parallel : Parallel choices others) :
    (verify profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices t xs tr).map observation =
    (verify profile {e with mem := mem} env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel others t xs tr).map observation := by
  refine CodeC10GuestPrivacy.project (mirrored safe parallel) (mirrored safe.symm parallel.symm) ?_
  intro a b equivalent
  obtain ⟨done,calls⟩ := CodeC10GuestIsolation.outputs equivalent.1
  exact Prod.ext done (Prod.ext calls equivalent.2.1)

end SoraSwap.NativeC10ChildReceipt
