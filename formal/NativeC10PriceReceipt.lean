/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10PrincipalReceipt
import SoraSwap.CodeC10PriceReceipt

/-! Replay the direct price of the same guest windows as the signed receipt.
The host meter is fixed here. The size oracle and queue limits remain inputs. -/
namespace SoraSwap.NativeC10PriceReceipt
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
open NativeC10JournalReceipt (Settled ProtectedOutput endpoint paths)
open CodeC10ArgumentBrowser (Seed)
open CodeC10ArgumentPayment (reissue)
open IdSyntax (Profile)

variable {n : Nat}

open NativeC10ChildReceipt (Pair Transcript Source Equivalent)
open CodeC10DeliveryTree (Hint Delivered)
open CodeC10ChildIsolation (Parallel)
open NativeC10RollbackReceipt (Original Retained observe)
open CodeC10ReturnTree (Trace Bill Passed)
open CodeC10MemoryPort (Mirrors)

variable {env : Env} {profile : Profile} {fuel : Nat} {hints : List Hint} {ss : List Trace}
    {x y : Option Pair}

open CodeC10CallRestrictions (Added)
open CodeC10PrincipalLedger (Certified)
open NativeC10ReturnReceipt (EquivalentBills view)
open NativeC10PrincipalReceipt (Rules)
open CodeC10PriceDebit (Reading Payment)
open CodeC10PriceSchedule (production)
open CodeC10PriceReplay (host)
open CodeC10PriceReceipt (cost)

abbrev Priced := (Pair × List Bill) × List Payment

def verify (p : Profile) (env : Env) (fuel : Nat) (hints : List Hint) (ss : List Trace)
    (rules : Rules) (ms : List Reading) (chain : UInt16) (t : Transcript n)
    (xs : List (Input n)) (receipt : Option Pair) := do
  let paid ← NativeC10PrincipalReceipt.verify p env fuel hints ss rules (ms.map Reading.policy) chain t xs receipt
  let ps ← CodeC10PriceReceipt.verify (CodeC10PrincipalValue.context p chain (t.record xs).d.resolve)
    env fuel paid.1.1 paid.1.2.children hints ss paid.2 ms
  return (paid,ps)

variable {rules : Rules} {ms : List Reading} {chain : UInt16} {t : Transcript n} {xs : List (Input n)}

theorem accepted {pair bills prices}
    (ok : verify profile env fuel hints ss rules ms chain t xs x = some ((pair,bills),prices)) :
    NativeC10PrincipalReceipt.verify profile env fuel hints ss rules (ms.map Reading.policy) chain t xs x =
      some (pair,bills) ∧
    CodeC10PriceReceipt.verify (CodeC10PrincipalValue.context profile chain (t.record xs).d.resolve)
      env fuel pair.1 pair.2.children hints ss bills ms = some prices := by
  simp only [verify,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,pass,_,got,rfl,rfl⟩ := ok
  exact ⟨pass,got⟩

def Sound (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (catalog : List CodeC10Selectors.Row) (messages : List Bytes) :=
  ∀ {n : Nat} {ctx : Context} {hist : History} {states : Capture} {i : Invocation}
    {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {limit : Limits}
    {strict : Bool} {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n}
    {s : State n} {names : CodePublicFrame.Names n} {lit : Literals} {j : CodeC10GuestCalls.Invocation}
    {profile : Profile} {e : Seed} {resolve : Registry} {fuel : Nat} {choices : List Choice} {hints : List Hint}
    {t : Transcript n} {xs : List (Input n)} {tr : View n} {out : Output} {ss : List Trace} {bills : List Bill}
    {rules : Rules} {ms : List Reading} {prices : List Payment},
    let env : Env := ⟨files,bundle,table,resolve⟩
    let r := t.record xs
    let ps := out.principals
    i.catalog = catalog → Source bundle names lit r →
    prepared r.d.resolve xs → Valid change s.queued → w.consistent →
    Matches m r.s w.numeric.ledger → NativePolicy.Aligned m r.s w →
    verify profile env fuel hints ss rules ms chain t xs (NativeC10ChildReceipt.verify profile e env codes ctx hist states i enc chain m protect limit strict d w query (production fees) s
      names lit fuel choices t xs tr) = some (((j,out),bills),prices) →
    CodeC10PriceReceipt.Certified (CodeC10PrincipalValue.context profile chain r.d.resolve)
      fuel j out.children ss bills ms prices (CodeC10GuestJournal.windows ps) ∧
    host prices = tr.host.gas ∧ cost tr.host.gas ss bills ≤ j.ctx.gas ∧
    (∃ ds, Certified (CodeC10PrincipalValue.context profile chain r.d.resolve)
      fuel j out.children (ms.map Reading.policy) xs ps r s query (production fees) ds) ∧
    (∃ marked, Added marked ss rules ∧ Passed profile env j out.children hints marked bills) ∧
    Passed profile env j out.children hints ss bills ∧
    (bills.map CodeC10ReturnTree.returns).sum ≤ CodeC10ReturnTree.total bills ∧
    CodeC10ReturnTree.total bills ≤ j.ctx.gas ∧
    Delivered profile env j out.children hints ∧
    Complete env j choices out ∧
    Closed files bundle table j out.children ps ∧
    CodeC10GuestQueue.Aligned CodeC10GuestJournal.Corresponds ps r.calls ∧
    endpoint files codes ctx hist states i enc w = some (CodeC10Chain.qualified (j.image,j.root)) ∧
    Effects r xs ps s query (production fees) ∧
    (∀ i ∈ xs, Live files i) ∧ (∀ e ∈ r.calls, Evidence files table e) ∧
    ∃ v cs rs log call a req, Record files codes bundle table messages ctx hist states i enc chain
      m protect limit strict d w v r xs tr (paths ps) names lit cs rs log call a req ∧
      Retained fuel j out.children ps r xs s query (production fees) call tr ∧
      Settled r xs ps s query (production fees) call tr ∧ ProtectedOutput r j a.ticket.key ∧
      CodeC10ArgumentOutput.Guarded profile chain j r a.ticket ∧
      CodeC10DeliveryOutput.Guarded profile chain j r a.ticket out.children ∧
      CodeC10ArgumentCatalog.Matches j.image j.root a.ticket.signature ∧
      Original profile chain e j r call a req ∧
      Issued profile chain e j r tr call a req ∧
      ∃ os, reissue profile chain j r a = some os ∧
        NativeC10Settlement.Settlement m w v (MultiSigner.ledger r.s r.xs) os rs

theorem sound {files codes bundle table catalog messages}
    (cert : NativeC10PrincipalReceipt.Sound files codes bundle table catalog messages) :
    Sound files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit j
    profile e resolve fuel choices hints t xs tr out ss bills rules ms prices env r ps exactCatalog source ready valid
    initial prior aligned pass
  obtain ⟨receipt,scan⟩ := accepted pass
  have base := cert exactCatalog source ready valid initial prior aligned receipt
  have closed := base.2.2.2.2.2.2.2.1
  have actual := CodeC10PriceReceipt.certified closed scan
  obtain ⟨_,_,_,_,_,_,_,_,_,settled,_⟩ := base.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨_,_,_,_,_,gas,ledger⟩ := settled
  obtain ⟨charges,bound⟩ := CodeC10PriceReceipt.joined actual ledger
  exact ⟨actual,charges.trans gas,by rw [← gas]; exact bound,base⟩

def EquivalentPrice (x y : Priced) := EquivalentBills x.1 y.1 ∧ x.2 = y.2

theorem mirrored (both : Mirrors Equivalent x y) :
    Mirrors EquivalentPrice (verify profile env fuel hints ss rules ms chain t xs x)
      (verify profile env fuel hints ss rules ms chain t xs y) := by
  rintro ⟨⟨pair,bills⟩,prices⟩ ok
  obtain ⟨pass,scan⟩ := accepted ok
  obtain ⟨⟨other,charges⟩,done,eq,rfl⟩ := NativeC10PrincipalReceipt.mirrored both _ pass
  rw [CodeC10PriceReceipt.isolated eq.1 eq.2.2] at scan
  refine ⟨((other,bills),prices),?_,⟨eq,rfl⟩,rfl⟩
  exact Option.bind_eq_some_iff.mpr ⟨_,done,Option.bind_eq_some_iff.mpr ⟨_,scan,rfl⟩⟩

def showPrice (fuel : Nat) (query : Option Catalog) (fees : Pricing n) (s : State n)
    (xs : List (Input n)) (a : Priced) :=
  (view fuel query (production fees) s xs a.1, a.2)

variable {e : Seed} {codes : List Nat}
    {ctx : Context} {hist : History} {states : Capture} {i : Invocation} {enc : Encoding}
    {m : Layout n} {protect : Users} {limit : Limits} {strict : Bool}
    {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n} {s : State n}
    {names : CodePublicFrame.Names n} {lit : Literals} {choices others : List Choice}
    {tr : View n} {mem : CodeC10Region.Memory}

theorem isolated (safe : CodeC10ArgumentIsolation.Safe profile chain t.d.users e t.s t.xs mem)
    (parallel : Parallel choices others) :
    (verify profile env fuel hints ss rules ms chain t xs (NativeC10ChildReceipt.verify profile e env codes ctx hist states i enc chain m protect limit strict d w query (production fees) s
      names lit fuel choices t xs tr)).map (showPrice fuel query fees s xs) =
    (verify profile env fuel hints ss rules ms chain t xs (NativeC10ChildReceipt.verify profile {e with mem := mem} env codes ctx hist states i enc chain m protect limit strict d w query (production fees) s
      names lit fuel others t xs tr)).map (showPrice fuel query fees s xs) := by
  refine CodeC10GuestPrivacy.project (mirrored (NativeC10ChildReceipt.mirrored safe parallel))
    (mirrored (NativeC10ChildReceipt.mirrored safe.symm parallel.symm)) ?_
  intro a b equivalent
  refine Prod.ext (Prod.ext ?_ equivalent.1.2) equivalent.2
  have equivalent := equivalent.1.1
  obtain ⟨done,calls⟩ := CodeC10GuestIsolation.outputs equivalent.1
  obtain ⟨program,result⟩ := CodeC10RollbackTree.isolated (fuel := fuel) equivalent.1 equivalent.2.2
  exact Prod.ext (Prod.ext done (Prod.ext calls equivalent.2.1))
    (Prod.ext program (result query (production fees) s _))

end SoraSwap.NativeC10PriceReceipt
