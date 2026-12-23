/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Payment

/-!
Recover the physical offset of every positive payment from the caller.
The public test for a funded call has both soundness and completeness
against successful traces. Count self-transfers at their gross amount.
-/
namespace SoraSwap.NativeC10Deposit
open NativeC10Controller (History)
open NativeC10EdPublisher (both)
open NativeC10Consent (guarded)
open NativeC10Registry (Context Capture)
open NativeC10Route (Site)
open Iroha (AccountId AssetKey LedgerEvent)
open NativeC10Routing (Domains)
open NativeC10Privacy (View)
open NativeC10Authority (Invocation)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store Call)
open NativeDirect (Row)
open CodeC10HostQueue (Input change)
open CodeC10Exposure (Run Checked Literals ops)
open CodeC10HostFrame (Word)

variable {n : Nat}

open SigningFiles (Bytes)
open CanonicalRequest (Accepted)

variable {i : Invocation} {ctx : Context} {states : Capture} {codes : List Nat} {enc : Encoding}
  {chain : UInt16} {m : Layout n} {d : Domains} {w v : Store} {tr : View n}
  {limit : AssetKey → Nat} {protect : AccountId → Bool} {cs : List Call} {rs : List Row}
  {log : List LedgerEvent} {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {names : CodePublicFrame.Names n} {lit : Literals}
  {r : Run n Word} {xs ys : List (Input n)} {captures : List (List Site)}

variable {hist : History} {strict : Bool} {tables : List CodeC10Selectors.Table}
  {messages : List Bytes} {call : MultiSigner.Call n} {a : AssetPermit.Approval n} {req : Accepted}

open NativeC10Payment (Receipt Accounted)
open NativeC10GrantCheck (needs identifies)
open NativeC10DebitPosition (rank)
open NativeC10Settlement (tagged)
open NativePosting (Tagged selected full)
open NativeWallet (paid)
open Native (debit)
open Iroha (replay)

variable {k : AssetKey} {e : LedgerEvent} {pre post : List LedgerEvent} {u : Iroha.Ledger}

theorem locate {ts : List Tagged} (matchAt : selected ts = pre ++ e :: post) :
    ∃ left right, ts = left ++ (true,e) :: right ∧ selected left = pre ∧ selected right = post := by
  induction ts generalizing pre with
  | nil => simp [selected] at matchAt
  | cons t ts ih =>
    obtain ⟨b,x⟩ := t
    cases b
    · change selected ts = _ at matchAt
      obtain ⟨left,right,cut,first,last⟩ := ih matchAt
      exact ⟨(false,x) :: left,right,by rw [cut]; rfl,first,last⟩
    · change x :: selected ts = _ at matchAt
      cases pre with
      | nil =>
        obtain ⟨rfl,tail⟩ := List.cons.inj matchAt
        exact ⟨[],ts,rfl,rfl,tail⟩
      | cons y ys =>
        obtain ⟨rfl,tail⟩ := List.cons.inj matchAt
        obtain ⟨left,right,cut,first,last⟩ := ih tail
        exact ⟨(true,x) :: left,right,by rw [cut]; rfl,congrArg (List.cons x) first,last⟩

def Occurs (w : Store) (log : List LedgerEvent) (rs : List Row) (j : Nat) (k : AssetKey)
    (e : LedgerEvent) (pre : List LedgerEvent) (u : Iroha.Ledger) :=
  (∃ post, log = pre ++ e :: post) ∧ replay pre w.numeric.ledger = .ok u ∧
    rank (tagged rs) pre.length = j ∧ 0 < debit u k e ∧ debit u k e = paid k e

variable {j : Nat} {op : Ledger.Op n} {before after : List (Ledger.Op n)}

theorem realize (receipt : Receipt files codes bundle table ctx hist states i enc chain m protect
    limit strict d w v r xs tr captures cs rs log call a req)
    (entry : ops r = before ++ op :: after) (positive : 0 < paid k (m.event op)) :
    ∃ pre u, Occurs w log rs before.length k (m.event op) pre u := by
  have fullLog := receipt.native.history.endState
  have matchAt := fullLog.ordered
  rw [entry,List.map_append,List.map_cons] at matchAt
  obtain ⟨left,right,cut,first,_⟩ := locate matchAt
  obtain ⟨mid,_,prefixRun,_,_,_⟩ := NativePosting.position fullLog.ledger cut
  have kind := fullLog.ledger.kind (m.event op) (by rw [matchAt]; simp)
  have cost := NativePosting.charge mid k (m.event op) kind
  refine ⟨full left,mid,⟨full right,?_⟩,prefixRun.replayed,?_,by rwa [cost],cost⟩
  · rw [receipt.native.recorded,← NativePosting.full_mark]
    change full (tagged rs) = _
    rw [cut,NativePosting.full_append]
    rfl
  · simp only [rank,full,List.length_map,cut,List.take_left,first]

theorem unique (receipt : Receipt files codes bundle table ctx hist states i enc chain m protect
    limit strict d w v r xs tr captures cs rs log call a req)
    (guard : guarded protect i.caller k.account = true)
    (a₁ : Occurs w log rs j k e pre u) {other : List LedgerEvent} {b : Iroha.Ledger}
    (a₂ : Occurs w log rs j k e other b) : pre = other ∧ u = b := by
  obtain ⟨⟨tail,cut⟩,prior,rank₁,first,_⟩ := a₁
  obtain ⟨⟨rest,next⟩,before,rank₂,second,_⟩ := a₂
  have all := receipt.native.history.endState.ledger
  have zero := receipt.safe.zero k guard
  have physical : full (tagged rs) = log := by
    rw [tagged,NativePosting.full_mark,← receipt.native.recorded]
  have len : pre.length = other.length := by
    rcases Nat.lt_trichotomy pre.length other.length with lt|eq|gt
    · have less := NativeC10DebitPosition.strict all zero (physical.trans cut) prior first lt
      omega
    · exact eq
    · have less := NativeC10DebitPosition.strict all zero (physical.trans next) before second gt
      omega
  have equal := congrArg (List.take pre.length) (cut.symm.trans next)
  rw [List.take_left,len,List.take_left] at equal
  subst other
  rw [prior] at before
  cases before
  exact ⟨rfl,rfl⟩

def funded (m : Layout n) (id : AccountId) (os : List (Ledger.Op n)) :=
  os.any fun o => needs id (m.event o)

theorem reflects (receipt : Receipt files codes bundle table ctx hist states i enc chain m protect
    limit strict d w v r xs tr captures cs rs log call a req)
    : funded m i.caller (ops r) = true ↔
    ∃ (k : AssetKey) (pre : List LedgerEvent) (u : Iroha.Ledger) (e : LedgerEvent) (post : List LedgerEvent), k.account = i.caller ∧ log = pre ++ e :: post ∧
      replay pre w.numeric.ledger = .ok u ∧ 0 < debit u k e := by
  simp only [funded,List.any_eq_true,needs,Option.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨o,mem,key,_,positive,payer⟩
    obtain ⟨left,right,cut⟩ := List.append_of_mem mem
    obtain ⟨head,b,⟨tail,physical⟩,run,_,charge,_⟩ := realize receipt cut positive
    exact ⟨key,head,b,_,tail,payer,physical,run,charge⟩
  · rintro ⟨key,head,b,ev,tail,payer,cut,run,charge⟩
    have guard := receipt.safe.zero key (payer.symm ▸ NativeC10Consent.self protect i.caller)
    obtain ⟨left,item,right,line⟩ := NativeC10DebitPosition.position receipt.native.history.endState
      receipt.native.recorded guard cut run charge
    have mem : item.op ∈ ops r := List.mem_map_of_mem (by rw [line.journal]; simp)
    exact ⟨item.op,mem,key,identifies line.positive,line.positive,payer⟩

theorem payment (receipt : Receipt files codes bundle table ctx hist states i enc chain m protect
    limit strict d w v r xs tr captures cs rs log call a req)
    (ok : CodeC10Coverage.Verified files bundle table)
    (archive : NativeC10Archive.Verified files codes tables messages)
    (h : Checked files bundle names lit r)
    (entry : ops r = before ++ op :: after) (positive : 0 < paid k (m.event op))
    (payer : k.account = i.caller) :
    ∃ pre u, Occurs w log rs before.length k (m.event op) pre u ∧
      Accounted files codes messages ctx hist states i enc chain m strict d w r tr cs rs call a req
        k pre u (m.event op) ∧
      ∀ head b, Occurs w log rs before.length k (m.event op) head b → pre = head ∧ u = b := by
  obtain ⟨head,b,hit⟩ := realize receipt entry positive
  have guard : guarded protect i.caller k.account = true := by
    rw [payer]; exact NativeC10Consent.self _ _
  obtain ⟨tail,cut⟩ := hit.1
  exact ⟨head,b,hit,receipt.atDebit ok archive h guard cut hit.2.1 hit.2.2.2.1,
    fun _ _ next => unique receipt guard hit next⟩

end SoraSwap.NativeC10Deposit
