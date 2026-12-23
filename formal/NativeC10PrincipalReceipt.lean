/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10ReturnReceipt
import SoraSwap.CodeC10PrincipalLedger

/-! Join the concrete principal decoder to the signed receipt, including
application policy at every dispatch. Use the same profile, dictionaries,
ledger operations and VM invocations throughout. -/
namespace SoraSwap.NativeC10PrincipalReceipt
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
open CodeC10ReturnTree (Trace Bill Passed replay)
open CodeC10MemoryPort (Mirrors)

variable {env : Env} {profile : Profile} {fuel : Nat} {hints : List Hint} {ss : List Trace}
    {x y : Option Pair}

open CodeC10CallRestrictions (Added)
open CodeC10PrincipalLedger (Certified)
open NativeC10ReturnReceipt (restricted EquivalentBills view)
open CodeC10Exposure (ops)

abbrev Rules := List CodeC10CallRestrictions.Policy
abbrev Masks := List CodeC10PrincipalBatch.Policy

def scan (p : Profile) (chain : UInt16) (fuel : Nat) (ms : Masks) (t : Transcript n)
    (xs : List (Input n)) (pair : Pair) :=
  let r := t.record xs
  CodeC10PrincipalLedger.verify (CodeC10PrincipalValue.context p chain r.d.resolve)
    fuel pair.1 pair.2.children ms xs pair.2.principals (ops r)

def verify (p : Profile) (env : Env) (fuel : Nat) (hints : List Hint) (ss : List Trace)
    (rules : Rules) (ms : Masks) (chain : UInt16) (t : Transcript n)
    (xs : List (Input n)) (receipt : Option Pair) := do
  let paid ← restricted p env fuel hints ss rules receipt
  let _ ← scan p chain fuel ms t xs paid.1
  return paid

variable {rules : Rules} {ms : Masks} {chain : UInt16} {t : Transcript n} {xs : List (Input n)}

theorem accepted {pair bills}
    (ok : verify profile env fuel hints ss rules ms chain t xs x = some (pair,bills)) :
    restricted profile env fuel hints ss rules x = some (pair,bills) ∧
    ∃ ds, scan profile chain fuel ms t xs pair = some ds := by
  simp only [verify,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,pass,ds,check,rfl⟩ := ok
  exact ⟨pass,ds,check⟩

def Sound (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (catalog : List CodeC10Selectors.Row) (messages : List Bytes) :=
  ∀ {n : Nat} {ctx : Context} {hist : History} {states : Capture} {i : Invocation}
    {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {limit : Limits}
    {strict : Bool} {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n}
    {s : State n} {names : CodePublicFrame.Names n} {lit : Literals} {j : CodeC10GuestCalls.Invocation}
    {profile : Profile} {e : Seed} {resolve : Registry} {fuel : Nat} {choices : List Choice} {hints : List Hint}
    {t : Transcript n} {xs : List (Input n)} {tr : View n} {out : Output} {ss : List Trace} {bills : List Bill}
    {rules : Rules} {ms : Masks},
    let env : Env := ⟨files,bundle,table,resolve⟩
    let r := t.record xs
    let ps := out.principals
    i.catalog = catalog → Source bundle names lit r →
    prepared r.d.resolve xs → Valid change s.queued → w.consistent →
    Matches m r.s w.numeric.ledger → NativePolicy.Aligned m r.s w →
    verify profile env fuel hints ss rules ms chain t xs (NativeC10ChildReceipt.verify profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices t xs tr) = some ((j,out),bills) →
    (∃ ds, Certified (CodeC10PrincipalValue.context profile chain r.d.resolve)
      fuel j out.children ms xs ps r s query fees ds) ∧
    (∃ marked, Added marked ss rules ∧ Passed profile env j out.children hints marked bills) ∧
    Passed profile env j out.children hints ss bills ∧
    (bills.map CodeC10ReturnTree.returns).sum ≤ CodeC10ReturnTree.total bills ∧
    CodeC10ReturnTree.total bills ≤ j.ctx.gas ∧
    Delivered profile env j out.children hints ∧
    Complete env j choices out ∧
    Closed files bundle table j out.children ps ∧
    CodeC10GuestQueue.Aligned CodeC10GuestJournal.Corresponds ps r.calls ∧
    endpoint files codes ctx hist states i enc w = some (CodeC10Chain.qualified (j.image,j.root)) ∧
    Effects r xs ps s query fees ∧
    (∀ i ∈ xs, Live files i) ∧ (∀ e ∈ r.calls, Evidence files table e) ∧
    ∃ v cs rs log call a req, Record files codes bundle table messages ctx hist states i enc chain
      m protect limit strict d w v r xs tr (paths ps) names lit cs rs log call a req ∧
      Retained fuel j out.children ps r xs s query fees call tr ∧
      Settled r xs ps s query fees call tr ∧ ProtectedOutput r j a.ticket.key ∧
      CodeC10ArgumentOutput.Guarded profile chain j r a.ticket ∧
      CodeC10DeliveryOutput.Guarded profile chain j r a.ticket out.children ∧
      CodeC10ArgumentCatalog.Matches j.image j.root a.ticket.signature ∧
      Original profile chain e j r call a req ∧
      Issued profile chain e j r tr call a req ∧
      ∃ os, reissue profile chain j r a = some os ∧
        NativeC10Settlement.Settlement m w v (MultiSigner.ledger r.s r.xs) os rs

theorem sound {files codes bundle table catalog messages}
    (cert : NativeC10ReturnReceipt.Sound files codes bundle table catalog messages) :
    Sound files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit j
    profile e resolve fuel choices hints t xs tr out ss bills rules ms env r ps exactCatalog source ready valid
    initial prior aligned pass
  obtain ⟨strictPass,ds,scanned⟩ := accepted pass
  obtain ⟨plain,marked,added,posted⟩ := NativeC10ReturnReceipt.baseline strictPass
  have base := cert exactCatalog source ready valid initial prior aligned plain
  have stronger := cert exactCatalog source ready valid initial prior aligned posted
  have closed := base.2.2.2.2.2.1
  have guest := base.2.2.2.2.2.2.2.2.1
  exact ⟨⟨ds,CodeC10PrincipalLedger.certified closed guest scanned⟩,
    ⟨marked,added,stronger.1⟩,base⟩

theorem mirrored (both : Mirrors Equivalent x y) :
    Mirrors EquivalentBills (verify profile env fuel hints ss rules ms chain t xs x)
      (verify profile env fuel hints ss rules ms chain t xs y) := by
  rintro ⟨pair,bills⟩ ok
  obtain ⟨pass,ds,seen⟩ := accepted ok
  obtain ⟨marked,policy,paid⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨other,charges⟩,done,eq,rfl⟩ := NativeC10ReturnReceipt.mirrored both _ paid
  have otherPass : restricted profile env fuel hints ss rules y = some (other,bills) :=
    Option.bind_eq_some_iff.mpr ⟨marked,policy,done⟩
  dsimp only [scan] at seen
  have journal : pair.2.principals = other.2.principals := eq.2.1
  rw [CodeC10PrincipalLedger.isolated eq.1 eq.2.2,journal] at seen
  refine ⟨(other,bills),?_,eq,rfl⟩
  exact Option.bind_eq_some_iff.mpr ⟨_,otherPass,Option.bind_eq_some_iff.mpr ⟨ds,seen,rfl⟩⟩

variable {e : Seed} {codes : List Nat}
    {ctx : Context} {hist : History} {states : Capture} {i : Invocation} {enc : Encoding}
    {m : Layout n} {protect : Users} {limit : Limits} {strict : Bool}
    {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n} {s : State n}
    {names : CodePublicFrame.Names n} {lit : Literals} {choices others : List Choice}
    {tr : View n} {mem : CodeC10Region.Memory}

theorem isolated (safe : CodeC10ArgumentIsolation.Safe profile chain t.d.users e t.s t.xs mem)
    (parallel : Parallel choices others) :
    (verify profile env fuel hints ss rules ms chain t xs (NativeC10ChildReceipt.verify profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices t xs tr)).map (view fuel query fees s xs) =
    (verify profile env fuel hints ss rules ms chain t xs (NativeC10ChildReceipt.verify profile {e with mem := mem} env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel others t xs tr)).map (view fuel query fees s xs) := by
  refine CodeC10GuestPrivacy.project (mirrored (NativeC10ChildReceipt.mirrored safe parallel))
    (mirrored (NativeC10ChildReceipt.mirrored safe.symm parallel.symm)) ?_
  intro a b equivalent
  refine Prod.ext ?_ equivalent.2
  have equivalent := equivalent.1
  obtain ⟨done,calls⟩ := CodeC10GuestIsolation.outputs equivalent.1
  obtain ⟨program,result⟩ := CodeC10RollbackTree.isolated (fuel := fuel) equivalent.1 equivalent.2.2
  exact Prod.ext (Prod.ext done (Prod.ext calls equivalent.2.1))
    (Prod.ext program (result query fees s _))

end SoraSwap.NativeC10PrincipalReceipt
