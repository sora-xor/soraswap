/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Consent

/-!
Use a single receipt's actual browser approval to identify the exact line
for a physical debit. Retain the original binding and amount explanation,
including the distinction between a signed amount and a computed quote.
-/
namespace SoraSwap.NativeC10Approval
open Iroha (AssetKey LedgerEvent replay)
open CodeC10Exposure (Run Checked Literals ops)
open CodeC10HostFrame (Word)
open NativeC10Authority (Invocation)
open NativeC10Live (Observe)
open NativeC10Single (Single)
open NativeOwnerRules (Encoding owner)
open NativeC10Routing (Domains)
open NativeC10Consent (Safe guarded)
open NativeC10DebitPosition (At rank)
open NativeC10Settlement (Settlement tagged)
open NativeScale (Layout)
open NativeProgram (Store)
open NativeDirect (segments)
open NativeEffects (trace)
open Native (debit)
open AssetPermit (Approval)
open MultiSigner (Call Row journal)
open CanonicalRequest (Accepted)

variable {n : Nat}

structure Approved (i : Invocation) (enc : Encoding) (chain : UInt16) (r : Run n Word)
    (call : Call n) (a : Approval n) (req : Accepted) (index : Nat) (row : Row n) : Prop where
  identity : i.caller = owner enc (r.p.verification a.ticket.key)
  tag : row.tag = some (a.ticket.key,req)
  request : a.ticket.request = req.val
  profile : (r.d.users a.ticket.key).account =
    Authority.Projection.authority chain (r.p.verification a.ticket.key)
  body : BodyCodec.decode req.val.body "authority" = some (r.d.users a.ticket.key).account
  operation : call.inv.ops[index]? = some row.op
  source : ∃ vs line site binding,
    ApprovalSites.Checked r.m.table r.m.functions r.m.word r.d.network r.d.users
      AssetSignatures.all r.d.resolve r.d.approvals a.ticket.key req.val a vs call.inv.ops ∧
    ApprovalSites.Line r.m.functions r.m.word r.d.resolve (r.d.users a.ticket.key).account a vs
      index line site binding row.op ∧ binding.root = row.entry.name ∧
    WriterAmounts.Explained r.d r.m a req binding call.inv.ops index row.op

variable {i : Invocation} {read : Observe} {enc : Encoding} {chain : UInt16}
  {m : Layout n} {d : Domains} {w z : Store} {r : Run n Word}
  {call : Call n} {a : Approval n} {req : Accepted}
  {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry}
  {names : CodePublicFrame.Names n} {lit : Literals}
  {before after : List (Row n)} {row : Row n} {rs : List NativeDirect.Row}
  {users : NativeC10Consent.Users} {log pre post : List LedgerEvent}
  {u : Iroha.Ledger} {k : AssetKey} {e : LedgerEvent}

theorem line (h : Checked files bundle names lit r)
    (one : Single i read enc chain m d w r call a req)
    (cut : journal r.s r.xs = before ++ row :: after) :
    Approved i enc chain r call a req before.length row := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,receipt,first,_⟩ := one.each before row after cut
  obtain ⟨k,request,tag,_,issued⟩ := receipt.approved
  simp only [PostedHistory.batch,receipt.tag,Option.map_some,Option.some.injEq,Prod.mk.injEq] at tag
  obtain ⟨rfl,rfl⟩ := tag
  have review := h.audit.source
  obtain ⟨vs,rep⟩ := ApprovalSites.checked review.abi review.bindings review.aligned issued
  obtain ⟨line,site,b,seen⟩ := rep.sites _ row.op _ receipt.inside
  have explanation := WriterAmounts.explain review receipt rep seen
  rw [List.length_map] at seen explanation
  exact ⟨first.caller,receipt.identified,receipt.request,first.profile,
    by rw [first.profile]; exact first.authority,by rw [receipt.inside]; simp,
    vs,line,site,b,rep,seen,seen.root.trans receipt.name,explanation⟩

structure Payment (i : Invocation) (enc : Encoding) (chain : UInt16) (m : Layout n)
    (w : Store) (r : Run n Word) (call : Call n) (a : Approval n) (req : Accepted)
    (rs : List NativeDirect.Row) (k : AssetKey) (pre : List LedgerEvent)
    (u : Iroha.Ledger) (e : LedgerEvent)
    (before : List (Row n)) (row : Row n) (after : List (Row n)) : Prop where
  atEvent : At m w rs (journal r.s r.xs) k pre u e before row after
  approved : Approved i enc chain r call a req (rank (tagged rs) pre.length) row
  payer : k.account = i.caller
  key : k.account = owner enc (r.p.verification a.ticket.key)

theorem payment (h : Checked files bundle names lit r)
    (one : Single i read enc chain m d w r call a req)
    (safe : Safe m users i.caller w z (ops r) rs log)
    (settled : Settlement m w z (MultiSigner.ledger r.s r.xs) (ops r) rs)
    (posted : log = trace (segments rs)) (guard : guarded users i.caller k.account = true)
    (cut : log = pre ++ e :: post) (prior : replay pre w.numeric.ledger = .ok u)
    (charged : 0 < debit u k e) :
    ∃ before row after, Payment i enc chain m w r call a req rs k pre u e before row after := by
  obtain ⟨left,item,right,hit⟩ := NativeC10DebitPosition.position settled posted
    (safe.zero k guard) cut prior charged
  have approved := line h one hit.journal
  have mem : item.op ∈ ops r := List.mem_map_of_mem (by rw [hit.journal]; simp)
  have payer := safe.payer _ mem _ hit.positive guard
  rw [hit.index] at approved
  exact ⟨left,item,right,hit,approved,payer,payer.trans approved.identity⟩

theorem distinct {k' : AssetKey} {later rest : List LedgerEvent} {e' : LedgerEvent}
    {t : Iroha.Ledger}
    (safe : Safe m users i.caller w z (ops r) rs log)
    (settled : Settlement m w z (MultiSigner.ledger r.s r.xs) (ops r) rs)
    (posted : log = trace (segments rs))
    (guard : guarded users i.caller k.account = true)
    (cut : log = pre ++ e :: post) (prior : replay pre w.numeric.ledger = .ok u)
    (charged : 0 < debit u k e) (order : pre.length < later.length)
    (second : log = later ++ e' :: rest) (next : replay later w.numeric.ledger = .ok t)
    (again : 0 < debit t k' e') (covered : guarded users i.caller k'.account = true)
    (h : Checked files bundle names lit r)
    (one : Single i read enc chain m d w r call a req) :
    ∃ j j' row row', j < j' ∧ j = rank (tagged rs) pre.length ∧ j' = rank (tagged rs) later.length ∧
      Approved i enc chain r call a req j row ∧ Approved i enc chain r call a req j' row' ∧
      m.event row.op = e ∧ m.event row'.op = e' := by
  obtain ⟨_,item,_,left⟩ := payment h one safe settled posted guard cut prior charged
  obtain ⟨_,other,_,right⟩ := payment h one safe settled posted covered second next again
  have full : NativePosting.full (tagged rs) = pre ++ e :: post := by
    rw [tagged,NativePosting.full_mark,← posted,cut]
  exact ⟨_,_,item,other,NativeC10DebitPosition.strict settled.ledger (safe.zero k guard)
    full prior charged order,rfl,rfl,left.approved,right.approved,left.atEvent.event,right.atEvent.event⟩

end SoraSwap.NativeC10Approval
