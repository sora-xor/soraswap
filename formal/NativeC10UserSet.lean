/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Payment

/-!
Protect the accounts of a finite list of public verification keys.
`Seed` is the common 32-byte type used by the signing boundary. Only
`Population.verification` enters this projection. Several profiles may
share a verification key. To identify the exact key as well as its
account, compare the listed keys at the ticket's account explicitly.
-/
namespace SoraSwap.NativeC10UserSet

open SigningBoundary (Seed)
open SignerTimeline (Population)
open NativeOwnerRules (Encoding owner)
open Iroha (AccountId AssetKey LedgerEvent replay)
open NativeC10Consent (Users guarded)
open NativeC10Payment (Receipt Accounted)
open NativeC10Settlement (tagged)
open NativeC10Debits (outgoing)
open NativeC10DebitPosition (rank)
open NativePosting (Reconciled Tagged full selected auxiliary)
open NativeWallet (paid volume)
open Native (debit total)

def protect (enc : Encoding) (keys : List Seed) : Users :=
  fun account => keys.any fun pk => decide (owner enc pk = account)

/-- Check only the listed keys at the ticket's account. This works
even if the ticket key itself was not included in the public list. -/
def agrees (enc : Encoding) (keys : List Seed) (ticket : Seed) : Bool :=
  keys.all fun pk => decide (owner enc pk = owner enc ticket → pk = ticket)

def profiles (p : Population) (ids : List Nat) := ids.map p.verification

variable {enc : Encoding} {keys other : List Seed} {pk ticket : Seed} {account : AccountId}

theorem protected_iff : protect enc keys account = true ↔
    ∃ key ∈ keys, owner enc key = account := by
  simp only [protect,List.any_eq_true,decide_eq_true_eq]

theorem agrees_iff : agrees enc keys ticket = true ↔
    ∀ key ∈ keys, owner enc key = owner enc ticket → key = ticket := by
  simp only [agrees,List.all_eq_true,decide_eq_true_eq]

theorem refused : agrees enc keys ticket = false ↔
    ∃ key ∈ keys, owner enc key = owner enc ticket ∧ key ≠ ticket := by
  rw [Bool.eq_false_iff,ne_eq,agrees_iff]
  simp

theorem same (members : ∀ key, key ∈ keys ↔ key ∈ other) :
    protect enc keys = protect enc other ∧ agrees enc keys = agrees enc other := by
  constructor
  · funext id
    apply Bool.eq_iff_iff.mpr
    simp only [protected_iff,members]
  · funext key
    apply Bool.eq_iff_iff.mpr
    simp only [agrees_iff,members]

theorem independent {p q : Population} {ids js : List Nat}
    (members : ∀ id, id ∈ ids ↔ id ∈ js)
    (publicKeys : ∀ id ∈ ids, p.verification id = q.verification id) :
    protect enc (profiles p ids) = protect enc (profiles q js) ∧
    agrees enc (profiles p ids) = agrees enc (profiles q js) := by
  apply same
  intro key
  simp only [profiles,List.mem_map]
  constructor
  · rintro ⟨id,mem,rfl⟩
    exact ⟨id,(members id).mp mem,(publicKeys id mem).symm⟩
  · rintro ⟨id,mem,rfl⟩
    have inside := (members id).mpr mem
    exact ⟨id,inside,publicKeys id inside⟩

/-- The physical prefix can end inside a handler. Its principal events
are exactly the first `count` approved operations, with multiplicity. -/
structure Ordered (k : AssetKey) (opening current : Iroha.Ledger)
    (pre principal : List LedgerEvent) (count : Nat) : Prop where
  replayed : replay pre opening = .ok current
  index : count ≤ principal.length
  events : outgoing k opening pre =
    (principal.take count).filter fun e => decide (0 < paid k e)
  gross : total debit k opening pre = volume (paid k) (principal.take count)
  bound : total debit k opening pre ≤ volume (paid k) principal
  balance : opening.amount k ≤ current.amount k + total debit k opening pre

variable {k : AssetKey} {pre post : List LedgerEvent}

theorem ordered {start finish : Iroha.Ledger} {rows : List Tagged}
    (all : Reconciled start rows finish) (free : auxiliary debit k start rows = 0)
    (cut : full rows = pre ++ post) :
    ∃ mid, Ordered k start mid pre (selected rows) (rank rows pre.length) := by
  obtain ⟨left,right,path,first,_⟩ := List.map_eq_append_iff.mp cut
  have len : pre.length = left.length := by rw [← first,List.length_map]
  change full left = pre at first
  obtain ⟨mid,head,_,costs⟩ := NativePosting.cut all path
  have add := costs debit k
  have zero : auxiliary debit k start left = 0 := by omega
  have count : rank rows pre.length = (selected left).length := by
    rw [rank,len,path,List.take_left]
  have events := NativeC10Debits.ordered head.replayed head.kind zero
  have gross := head.debits k
  have balance := head.balances k
  rw [first] at events
  rw [first,zero,Nat.add_zero] at gross
  rw [count,path,NativePosting.selected_append]
  refine ⟨mid,by rw [← first]; exact head.replayed,by simp,?_,?_,?_,by omega⟩
  · rwa [List.take_left]
  · rwa [List.take_left]
  · rw [gross,volume,volume,List.map_append,List.sum_append]
    exact Nat.le_add_right ..

open NativeC10Registry (Context Capture)
open NativeC10Authority (Invocation)
open NativeC10Routing (Domains)
open NativeC10Controller (History)
open NativeC10Privacy (View)
open NativeC10Route (Site)
open NativeScale (Layout)
open NativeProgram (Store Call)
open NativeDirect (Row)
open CodeC10Exposure (Run Checked Literals ops)
open CodeC10HostQueue (Input)
open CodeC10HostFrame (Word)
open MultiSigner (journal)

variable {n : Nat} {files : List CodeC10Policy.Loaded} {codes : List Nat}
  {bundle : List AssetAccess.Entry} {table : CodeC10Dispatch.Table}
  {ctx : Context} {hist : History} {states : Capture} {i : Invocation} {chain : UInt16}
  {m : Layout n} {limit : AssetKey → Nat} {strict : Bool} {d : Domains} {w v : Store}
  {r : Run n Word} {xs : List (Input n)} {tr : View n} {captures : List (List Site)}
  {cs : List Call} {rs : List Row} {log : List LedgerEvent}
  {call : MultiSigner.Call n} {a : AssetPermit.Approval n} {req : CanonicalRequest.Accepted}

/-- With the other public inputs fixed, order and duplicates do not
affect the receipt verifier or the extra public key comparison. -/
theorem decision {names : CodePublicFrame.Names n} {lit : Literals}
    {network : SigningFiles.Bytes} {query : Option CodeC10Queue.Catalog}
    {fees : CodeC10HostQueue.Pricing n} {s : CodeC10HostQueue.State n}
    {attempts : Nat} {p : NativeC10Verification.Public n} {data : NativeC10Gate.Evidence}
    (members : ∀ key, key ∈ keys ↔ key ∈ other) :
    (agrees enc keys ticket &&
      NativeC10Payment.verify files codes table ctx hist states i enc m (protect enc keys)
        limit strict d w network query fees s names lit attempts captures p data tr) =
    (agrees enc other ticket &&
      NativeC10Payment.verify files codes table ctx hist states i enc m (protect enc other)
        limit strict d w network query fees s names lit attempts captures p data tr) := by
  obtain ⟨users,check⟩ := same (enc := enc) members
  rw [users,check]

theorem caller
    (receipt : Receipt files codes bundle table ctx hist states i enc chain m (protect enc keys)
      limit strict d w v r xs tr captures cs rs log call a req) :
    i.caller = owner enc (r.p.verification a.ticket.key) := by
  obtain ⟨item,rest,first⟩ := List.exists_cons_of_ne_nil
    (show journal r.s r.xs ≠ [] by
      intro empty
      exact receipt.browser.nonempty (by simp [ops,empty]))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,before,_⟩ := receipt.browser.each [] item rest first
  exact before.caller

/-- The prefix accounting and the guarantee for a different account
need no uniqueness assumption on key-derived account names. -/
theorem accountPrefix
    (receipt : Receipt files codes bundle table ctx hist states i enc chain m (protect enc keys)
      limit strict d w v r xs tr captures cs rs log call a req)
    (listed : pk ∈ keys) (owns : k.account = owner enc pk) (cut : log = pre ++ post) :
    ∃ mid, Ordered k w.numeric.ledger mid pre (call.inv.ops.map m.event)
      (rank (tagged rs) pre.length) ∧
      (k.account ≠ i.caller → total debit k w.numeric.ledger pre = 0 ∧
        w.numeric.ledger.amount k ≤ mid.amount k) := by
  have known : protect enc keys k.account = true := protected_iff.mpr ⟨_,listed,owns.symm⟩
  have guard : guarded (protect enc keys) i.caller k.account = true := by simp [guarded,known]
  have events : full (tagged rs) = pre ++ post := by
    rw [tagged,NativePosting.full_mark,← receipt.native.recorded,cut]
  have settled := receipt.native.history.endState
  obtain ⟨mid,atCut⟩ := ordered settled.ledger (receipt.safe.zero k guard) events
  rw [settled.ordered,receipt.browser.operations] at atCut
  refine ⟨mid,atCut,?_⟩
  intro different
  obtain ⟨_,_,_,zero⟩ := receipt.safe.other k known different pre post cut
  exact ⟨zero,by simpa only [zero,Nat.add_zero] using atCut.balance⟩

/-- Compare public key values, not profile indices. The same conclusion
applies to every duplicate occurrence of the ticket verification key. -/
theorem listedPrefix
    (receipt : Receipt files codes bundle table ctx hist states i enc chain m (protect enc keys)
      limit strict d w v r xs tr captures cs rs log call a req)
    (checked : agrees enc keys (r.p.verification a.ticket.key) = true)
    (listed : pk ∈ keys) (owns : k.account = owner enc pk) (cut : log = pre ++ post) :
    ∃ mid, Ordered k w.numeric.ledger mid pre (call.inv.ops.map m.event)
      (rank (tagged rs) pre.length) ∧
      ((pk = r.p.verification a.ticket.key ∧ k.account = i.caller) ∨
       (pk ≠ r.p.verification a.ticket.key ∧ k.account ≠ i.caller ∧
        total debit k w.numeric.ledger pre = 0 ∧ w.numeric.ledger.amount k ≤ mid.amount k)) := by
  obtain ⟨mid,summary,otherAccount⟩ := accountPrefix receipt listed owns cut
  refine ⟨mid,summary,?_⟩
  by_cases sameAccount : k.account = i.caller
  · exact Or.inl ⟨agrees_iff.mp checked _ listed
      (owns.symm.trans (sameAccount.trans (caller receipt))),sameAccount⟩
  · exact Or.inr ⟨fun eq => sameAccount (by rw [owns,eq,caller receipt]),
      sameAccount,otherAccount sameAccount⟩

/-- One replay state at each cut works simultaneously for the entire
public list, including all scopes and definitions and an empty list. -/
theorem everyPrefix
    (receipt : Receipt files codes bundle table ctx hist states i enc chain m (protect enc keys)
      limit strict d w v r xs tr captures cs rs log call a req)
    (checked : agrees enc keys (r.p.verification a.ticket.key) = true) (j : Nat) :
    ∃ mid, replay (log.take j) w.numeric.ledger = .ok mid ∧
      replay (log.drop j) mid = .ok v.numeric.ledger ∧
      ∀ key ∈ keys, ∀ asset : AssetKey, asset.account = owner enc key →
        Ordered asset w.numeric.ledger mid (log.take j) (call.inv.ops.map m.event)
          (rank (tagged rs) (log.take j).length) ∧
        (key ≠ r.p.verification a.ticket.key →
          total debit asset w.numeric.ledger (log.take j) = 0 ∧
          w.numeric.ledger.amount asset ≤ mid.amount asset) := by
  have cut := (List.take_append_drop j log).symm
  have complete := receipt.native.protectedKeys.complete
  rw [cut,Iroha.replay_append] at complete
  cases earlier : replay (log.take j) w.numeric.ledger with
  | error err => rw [earlier] at complete; contradiction
  | ok mid =>
    rw [earlier] at complete
    refine ⟨mid,rfl,complete,?_⟩
    intro key listed asset owns
    obtain ⟨actual,summary,casesKey⟩ := listedPrefix receipt checked listed owns cut
    have eq := Except.ok.inj (summary.replayed.symm.trans earlier)
    subst actual
    refine ⟨summary,?_⟩
    intro different
    exact (casesKey.resolve_left (fun same => different same.1)).2.2

/-- A positive debit at a listed account identifies the exact ticket
key and the approval, handler and publication at that occurrence. -/
theorem atDebit {names : CodePublicFrame.Names n} {lit : Literals}
    {tables : List CodeC10Selectors.Table} {messages : List SigningFiles.Bytes}
    {mid : Iroha.Ledger} {event : LedgerEvent}
    (receipt : Receipt files codes bundle table ctx hist states i enc chain m (protect enc keys)
      limit strict d w v r xs tr captures cs rs log call a req)
    (checked : agrees enc keys (r.p.verification a.ticket.key) = true)
    (ok : CodeC10Coverage.Verified files bundle table)
    (archive : NativeC10Archive.Verified files codes tables messages)
    (h : Checked files bundle names lit r)
    (listed : pk ∈ keys) (owns : k.account = owner enc pk)
    (cut : log = pre ++ event :: post) (prior : replay pre w.numeric.ledger = .ok mid)
    (charged : 0 < debit mid k event) :
    pk = r.p.verification a.ticket.key ∧
    Accounted files codes messages ctx hist states i enc chain m strict d w r tr cs rs call a req
      k pre mid event := by
  have known : protect enc keys k.account = true := protected_iff.mpr ⟨_,listed,owns.symm⟩
  have guard : guarded (protect enc keys) i.caller k.account = true := by simp [guarded,known]
  have record := receipt.atDebit ok archive h guard cut prior charged
  refine ⟨?_,record⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,payment,_⟩ := record
  exact agrees_iff.mp checked _ listed (owns.symm.trans payment.key)

end SoraSwap.NativeC10UserSet
