/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Invocation

/-!
For one approved invocation the signer projection is determined by the
public caller and selected address, method and profile. Recover it without
parsing any payload, signature bytes or private signing material.
-/
namespace SoraSwap.NativeC10Disclosure
open CodeC10Exposure (Run ops)
open CodeC10HostFrame (Word)
open CodeC10HostQueue (Input)
open NativeC10Single (Single)
open NativeC10Authority (Invocation)
open NativeC10Live (Observe)
open NativeC10Gate (Evidence project)
open NativeC10Requests (Target target)
open NativeC10Selection (method)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store)
open NativeC10Routing (Domains)
open MultiSigner (Row Call events journal)
open CanonicalRequest (Accepted)
open AssetPermit (Approval)

def display (i : Invocation) (account root : String) : Target :=
  ⟨i.caller,account,some account,some i.root.address,some i.root.entry,root⟩

def reconstruct (i : Invocation) (account root : String) (writers : List String) : Evidence :=
  ⟨List.replicate writers.length (some (display i account root)),writers⟩

variable {n : Nat} {i : Invocation} {read : Observe} {enc : Encoding} {chain : UInt16}
  {m : Layout n} {d : Domains} {w : Store} {r u : Run n Word}
  {call : Call n} {a : Approval n} {req : Accepted}

theorem recover (one : Single i read enc chain m d w r call a req)
    {before row after} (cut : journal r.s r.xs = before ++ row :: after) :
    target enc chain r.p.verification row =
      some (display i (r.d.users a.ticket.key).account a.ticket.signature.root) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rc,bound,_⟩ := one.each _ _ _ cut
  obtain ⟨_,_,_,_,issued⟩ := rc.approved
  have addr : BodyCodec.decode req.val.body "contract_address" = some i.root.address := by
    rw [← rc.request,bound.address]
    exact issued.valid.address
  have entry : BodyCodec.decode req.val.body "entrypoint" = some i.root.entry := by
    rw [← rc.request,bound.entry]
    exact issued.valid.entry
  simp only [target,display,rc.identified,Option.map_some,bound.caller,bound.profile,
    bound.authority,addr,entry,rc.name]

theorem fields (one : Single i read enc chain m d w r call a req)
    (count : r.calls.length = (journal r.s r.xs).length) :
    project enc chain r = reconstruct i (r.d.users a.ticket.key).account
      a.ticket.signature.root (r.calls.map method) := by
  simp only [project,reconstruct,List.length_map,count]
  congr 1
  apply List.ext_getElem
  · simp
  intro j a b
  rw [List.getElem_map,List.getElem_replicate]
  obtain ⟨pre,row,post,split,len,get⟩ := NativeC10Journal.locate (xs := journal r.s r.xs)
    (j := j) (by simpa using a)
  rw [List.getElem?_eq_getElem (by simpa using a)] at get
  rw [Option.some.inj get]
  exact recover one split

theorem released (one : Single i read enc chain m d w r call a req) :
    (∀ j, SignerTimeline.Event.exposeKey a.ticket.key ∉ (events r.xs).take j) ∧
    ∃ front rest, r.xs = front ++ .invoke call :: rest ∧
      WriterBody.Released r.d.users front a.ticket.key req (WriterBody.input a.ticket) ∧
      WriterBody.decode r.d.users a.ticket.key req.val.body = some (WriterBody.input a.ticket) := by
  refine ⟨fun j leak => one.protectedKey j
    ((SignerTimeline.credentials _ _ _ 0).1.mpr leak),?_⟩
  obtain ⟨head,tail,first⟩ := List.exists_cons_of_ne_nil
    (show journal r.s r.xs ≠ [] by intro empty; exact one.nonempty (by simp [ops,empty]))
  obtain ⟨_,_,_,_,_,_,_,front,rest,_,_,_,rc,_,_⟩ := one.each [] head tail first
  exact ⟨front,rest,rc.history,rc.browser,rc.decoded⟩

open NativeC10Route (Site Reached)
open NativeC10Invocation (verify)
open NativeC10Verification (publicInput)
open NativeC10Single (count)
open CodeC10Queue (Valid Catalog)
open CodeC10HostBatch (prepared)
open CodeC10HostQueue (Pricing State change)
open CodeC10Exposure (Checked Literals)
open NativeScale (Matches)

variable {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {names : CodePublicFrame.Names n} {lit : Literals}
  {xs : List (Input n)} {s : State n} {query : Option Catalog} {fees : Pricing n}
  {captures : List (List Site)} {tr : NativeC10Privacy.View n} {limit : Iroha.AssetKey → Nat}
  {protect : Iroha.AccountId → Bool}

theorem accepted (ok : CodeC10Coverage.Verified files bundle table)
    (selectors : CodeC10Selectors.Verified files bundle i.catalog)
    (h : Checked files bundle names lit r) (events : xs.map Input.event = r.calls)
    (ready : prepared r.d.resolve xs) (valid : Valid change s.queued)
    (start : w.consistent) (prior : Matches m r.s w.numeric.ledger)
    (aligned : NativePolicy.Aligned m r.s w)
    (seen : ∀ hs ∈ captures, ∀ h ∈ hs, Reached files h)
    (pass : verify files table i read m protect limit d w query fees s names lit
      (count r.xs) captures (publicInput r xs) (project enc chain r) tr = true) :
    ∃ call a req front rest,
      Single i read enc chain m d w r call a req ∧
      r.xs = front ++ .invoke call :: rest ∧
      WriterBody.Released r.d.users front a.ticket.key req (WriterBody.input a.ticket) ∧
      (∀ j, SignerTimeline.Event.exposeKey a.ticket.key ∉ (MultiSigner.events r.xs).take j) ∧
      project enc chain r = reconstruct i (r.d.users a.ticket.key).account
        a.ticket.signature.root (r.calls.map method) ∧
      verify files table i read m protect limit d w query fees s names lit 1 captures
        (publicInput r xs) (reconstruct i (r.d.users a.ticket.key).account
          a.ticket.signature.root (r.calls.map method)) tr = true := by
  obtain ⟨_,_,_,_,call,a,req,_,one,_⟩ :=
    NativeC10Invocation.accepted ok selectors h events ready valid start prior aligned seen pass
  obtain ⟨safe,front,rest,cut,sent,_⟩ := released one
  have eq := fields one h.capture.count
  have attempts : count r.xs = 1 := by rw [count,one.one]; rfl
  rw [attempts,eq] at pass
  exact ⟨call,a,req,front,rest,one,cut,sent,safe,eq,pass⟩

end SoraSwap.NativeC10Disclosure
