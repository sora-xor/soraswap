/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10ChildReceipt
import SoraSwap.CodeC10DeliveryOutput

/-! Check child result delivery on the very same invocation and
reconstructed tree as the payment and the native asset receipt. -/
namespace SoraSwap.NativeC10DeliveryReceipt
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
open CodeC10ArgumentPayment (Paid reissue)
open MultiSigner (events)
open SignerTimeline (Event)
open IdSyntax (Profile)

variable {n : Nat}


open NativeC10ChildReceipt (Pair Transcript Source Equivalent observation)
open CodeC10DeliveryTree (Hint Delivered replay)
open CodeC10ChildIsolation (Parallel)
open CodeC10MemoryPort (Mirrors)

def verify (p : Profile) (fuel : Nat) (hints : List Hint) (receipt : Option Pair) := do
  let out ← receipt
  guard (replay p fuel out.1 out.2.children hints)
  return out

variable {profile : Profile} {fuel : Nat} {hints : List Hint} {x y : Option Pair}

theorem accepted {pair} (ok : verify profile fuel hints x = some pair) :
    x = some pair ∧ replay profile fuel pair.1 pair.2.children hints := by
  simp only [verify,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨v,h,_,g,rfl⟩ := ok
  exact ⟨h,by simpa [guard] using g⟩


def Sound (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (catalog : List CodeC10Selectors.Row) (messages : List Bytes) :=
  ∀ {n : Nat} {ctx : Context} {hist : History} {states : Capture} {i : Invocation}
    {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {limit : Limits}
    {strict : Bool} {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n}
    {s : State n} {names : CodePublicFrame.Names n} {lit : Literals} {j : CodeC10GuestCalls.Invocation}
    {profile : Profile} {e : Seed} {resolve : Registry} {fuel : Nat} {choices : List Choice} {hints : List Hint}
    {t : Transcript n} {xs : List (Input n)} {tr : View n} {out : Output},
    let env : Env := ⟨files,bundle,table,resolve⟩
    let r := t.record xs
    let ps := out.principals
    i.catalog = catalog → Source bundle names lit r →
    prepared r.d.resolve xs → Valid change s.queued → w.consistent →
    Matches m r.s w.numeric.ledger → NativePolicy.Aligned m r.s w →
    verify profile fuel hints (NativeC10ChildReceipt.verify profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices t xs tr) = some (j,out) →
    Delivered profile env j out.children hints ∧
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
      CodeC10DeliveryOutput.Guarded profile chain j r a.ticket out.children ∧
      CodeC10ArgumentCatalog.Matches j.image j.root a.ticket.signature ∧
      Issued profile chain e j r tr call a req ∧
      ∃ os, reissue profile chain j r a = some os ∧
        NativeC10Settlement.Settlement m w v (MultiSigner.ledger r.s r.xs) os rs

theorem sound {files codes bundle table catalog messages}
    (schemas : CodeC10DeliverySchema.Verified files table)
    (targets : CodeC10Chain.Verified files bundle table)
    (cert : NativeC10ChildReceipt.Sound files codes bundle table catalog messages) :
    Sound files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit j
    profile e resolve fuel choices hints t xs tr out env r ps exactCatalog source ready valid
    initial prior aligned pass
  obtain ⟨receipt,ok⟩ := accepted pass
  have base := cert exactCatalog source ready valid initial prior aligned receipt
  obtain ⟨tree,closed,order,root,effects,live,history,v,cs,rs,log,call,a,req,record,settled,
    protectedRoot,fields,rest⟩ := base
  exact ⟨CodeC10DeliveryTree.delivered schemas targets tree ok,tree,closed,order,root,effects,
    live,history,v,cs,rs,log,call,a,req,record,settled,protectedRoot,fields,
    CodeC10DeliveryOutput.guarded fields,rest⟩

theorem mirrored (both : Mirrors Equivalent x y) :
    Mirrors Equivalent (verify profile fuel hints x) (verify profile fuel hints y) := by
  intro pair ok
  obtain ⟨pass,tree⟩ := accepted ok
  obtain ⟨other,done,eq⟩ := both pair pass
  rw [CodeC10DeliveryTree.isolated eq.1 eq.2.2] at tree
  exact ⟨other,by simp [verify,done,guard,tree],eq⟩

variable {e : Seed} {env : Env} {codes : List Nat}
    {ctx : Context} {hist : History} {states : Capture} {i : Invocation} {enc : Encoding}
    {chain : UInt16} {m : Layout n} {protect : Users} {limit : Limits} {strict : Bool}
    {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n} {s : State n}
    {names : CodePublicFrame.Names n} {lit : Literals} {choices others : List Choice}
    {t : Transcript n} {xs : List (Input n)} {tr : View n} {mem : CodeC10Region.Memory}

theorem isolated (safe : CodeC10ArgumentIsolation.Safe profile chain t.d.users e t.s t.xs mem)
    (parallel : Parallel choices others) :
    (verify profile fuel hints (NativeC10ChildReceipt.verify profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices t xs tr)).map observation =
    (verify profile fuel hints (NativeC10ChildReceipt.verify profile {e with mem := mem} env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel others t xs tr)).map observation := by
  refine CodeC10GuestPrivacy.project (mirrored (NativeC10ChildReceipt.mirrored safe parallel))
    (mirrored (NativeC10ChildReceipt.mirrored safe.symm parallel.symm)) ?_
  intro a b equivalent
  obtain ⟨done,calls⟩ := CodeC10GuestIsolation.outputs equivalent.1
  exact Prod.ext done (Prod.ext calls equivalent.2.1)

end SoraSwap.NativeC10DeliveryReceipt
