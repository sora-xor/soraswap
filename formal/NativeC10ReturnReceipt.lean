/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10RollbackReceipt
import SoraSwap.CodeC10CallRestrictions

/-! Require checked return records and charges for every dispatch of
the same tree that supplies the signed and settled asset receipt. -/
namespace SoraSwap.NativeC10ReturnReceipt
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

def verify (p : Profile) (env : Env) (fuel : Nat) (hints : List Hint) (ss : List Trace) (receipt : Option Pair) := do
  let pair ← NativeC10DeliveryReceipt.verify p fuel hints receipt
  let bills ← replay p env fuel pair.1 pair.2.children hints ss
  return (pair,bills)

theorem accepted {pair bills} (ok : verify profile env fuel hints ss x = some (pair,bills)) :
    NativeC10DeliveryReceipt.verify profile fuel hints x = some pair ∧
    replay profile env fuel pair.1 pair.2.children hints ss = some bills := by
  simp only [verify,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,ran,_,charged,rfl,rfl⟩ := ok
  exact ⟨ran,charged⟩

def Sound (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (catalog : List CodeC10Selectors.Row) (messages : List Bytes) :=
  ∀ {n : Nat} {ctx : Context} {hist : History} {states : Capture} {i : Invocation}
    {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {limit : Limits}
    {strict : Bool} {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n}
    {s : State n} {names : CodePublicFrame.Names n} {lit : Literals} {j : CodeC10GuestCalls.Invocation}
    {profile : Profile} {e : Seed} {resolve : Registry} {fuel : Nat} {choices : List Choice} {hints : List Hint}
    {t : Transcript n} {xs : List (Input n)} {tr : View n} {out : Output} {ss : List Trace} {bills : List Bill},
    let env : Env := ⟨files,bundle,table,resolve⟩
    let r := t.record xs
    let ps := out.principals
    i.catalog = catalog → Source bundle names lit r →
    prepared r.d.resolve xs → Valid change s.queued → w.consistent →
    Matches m r.s w.numeric.ledger → NativePolicy.Aligned m r.s w →
    verify profile env fuel hints ss (NativeC10ChildReceipt.verify profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices t xs tr) = some ((j,out),bills) →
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
    (cert : NativeC10RollbackReceipt.Sound files codes bundle table catalog messages) :
    Sound files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit j
    profile e resolve fuel choices hints t xs tr out ss bills env r ps exactCatalog source ready valid
    initial prior aligned pass
  obtain ⟨receipt,billed⟩ := accepted pass
  have base := cert exactCatalog source ready valid initial prior aligned receipt
  have posted := CodeC10ReturnTree.accepted base.1 billed
  obtain ⟨inner,outer⟩ := CodeC10ReturnTree.covered posted
  exact ⟨posted,inner,outer,base⟩

def EquivalentBills (a b : Pair × List Bill) := Equivalent a.1 b.1 ∧ a.2 = b.2

theorem mirrored (both : Mirrors Equivalent x y) :
    Mirrors EquivalentBills (verify profile env fuel hints ss x) (verify profile env fuel hints ss y) := by
  rintro ⟨pair,bills⟩ ok
  obtain ⟨pass,tree⟩ := accepted ok
  obtain ⟨other,done,eq⟩ := NativeC10DeliveryReceipt.mirrored both pair pass
  rw [CodeC10ReturnTree.isolated eq.1 eq.2.2] at tree
  exact ⟨(other,bills),by simp [verify,done,tree],eq,rfl⟩

def view (fuel : Nat) (query : Option Catalog) (fees : Pricing n) (s : State n)
    (xs : List (Input n)) (a : Pair × List Bill) := (observe fuel query fees s xs a.1,a.2)

variable {e : Seed} {codes : List Nat}
    {ctx : Context} {hist : History} {states : Capture} {i : Invocation} {enc : Encoding}
    {chain : UInt16} {m : Layout n} {protect : Users} {limit : Limits} {strict : Bool}
    {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n} {s : State n}
    {names : CodePublicFrame.Names n} {lit : Literals} {choices others : List Choice}
    {t : Transcript n} {xs : List (Input n)} {tr : View n} {mem : CodeC10Region.Memory}

theorem isolated (safe : CodeC10ArgumentIsolation.Safe profile chain t.d.users e t.s t.xs mem)
    (parallel : Parallel choices others) :
    (verify profile env fuel hints ss (NativeC10ChildReceipt.verify profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices t xs tr)).map (view fuel query fees s xs) =
    (verify profile env fuel hints ss (NativeC10ChildReceipt.verify profile {e with mem := mem} env codes ctx hist states i enc chain m protect limit strict d w query fees s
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

open CodeC10CallRestrictions (Policy Added restrict)

def restricted (p : Profile) (env : Env) (fuel : Nat) (hints : List Hint) (ss : List Trace)
    (rules : List Policy) (receipt : Option Pair) := do
  let ms ← restrict fuel rules ss
  verify p env fuel hints ms receipt

/-- Apply the compiled receipt theorem to either trace. Removing extra
restrictions preserves the very same guest, output and nested bill. -/
theorem baseline {rules : List Policy} {pair bills}
    (ok : restricted profile env fuel hints ss rules x = some (pair,bills)) :
    verify profile env fuel hints ss x = some (pair,bills) ∧
    ∃ ms, Added ms ss rules ∧ verify profile env fuel hints ms x = some (pair,bills) := by
  obtain ⟨ms,applied,marked⟩ := Option.bind_eq_some_iff.mp ok
  have added := CodeC10CallRestrictions.complete applied
  obtain ⟨receipt,posted⟩ := accepted marked
  refine ⟨?_,ms,added,marked⟩
  simp [verify,receipt,CodeC10CallRestrictions.ordinary added posted]

theorem restrictedIsolation (rules : List Policy)
    (safe : CodeC10ArgumentIsolation.Safe profile chain t.d.users e t.s t.xs mem)
    (parallel : Parallel choices others) :
    (restricted profile env fuel hints ss rules
      (NativeC10ChildReceipt.verify profile e env codes ctx hist states i enc chain m protect limit
        strict d w query fees s names lit fuel choices t xs tr)).map (view fuel query fees s xs) =
    (restricted profile env fuel hints ss rules
      (NativeC10ChildReceipt.verify profile {e with mem := mem} env codes ctx hist states i enc chain m
        protect limit strict d w query fees s names lit fuel others t xs tr)).map
          (view fuel query fees s xs) := by
  unfold restricted
  cases restrict fuel rules ss with
  | none => rfl
  | some ms => exact isolated (ss := ms) safe parallel

end SoraSwap.NativeC10ReturnReceipt
