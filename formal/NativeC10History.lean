/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Package

/-!
Connect a list of deployed receipts to one freshness check and one
disclosure check. A complete stream includes boundaries between calls.
-/
namespace SoraSwap.NativeC10History
open NativeC10Controller (History)
open NativeC10Consent (Users guarded Safe)
open CodeC10Policy (Loaded)
open NativeC10Registry (Context Capture)
open NativeC10Route (Site)
open Iroha (AccountId AssetKey LedgerEvent)
open NativeC10Routing (Domains)
open NativeC10Privacy (View)
open NativeC10Authority (Invocation)
open NativeC10Verification (publicInput)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store Call)
open NativeDirect (Row)
open CodeC10HostQueue (Input)
open CodeC10Exposure (Run Literals)
open CodeC10HostFrame (Word)

variable {n : Nat}

open SigningFiles (Bytes)
open CanonicalRequest (Accepted)

variable {i : Invocation} {ctx : Context} {states : Capture} {codes : List Nat} {enc : Encoding}
  {chain : UInt16} {m : Layout n} {d : Domains} {w v : Store} {tr : View n}
  {limit : AssetKey → Nat} {protect : AccountId → Bool} {cs : List Call} {rs : List Row}
  {log : List LedgerEvent} {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {names : CodePublicFrame.Names n} {lit : Literals}
  {r : Run n Word} {xs : List (Input n)} {captures : List (List Site)}

variable {hist : History} {strict : Bool} {messages : List Bytes} {call : MultiSigner.Call n}
  {a : AssetPermit.Approval n} {req : Accepted}

open NativeC10Payment (Accounted configured)
open NativeC10Settlement (tagged)
open MultiSigner (events)
open PostedHistory (batch)

open NativeC10Package (Record)
open NativeC10Series (Series entries)
open NativeC10Output (Safe)
open NativePosting (Tagged full)
open NativeWallet (volume paid)
open Native (total debit)
open CodeC10Privacy (Packet stream)
open MultiSigner (Step ledger)
open SignerTimeline (Population)
open PostedHistory (Batch)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)

inductive Span (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (messages : List Bytes) (enc : Encoding) (chain : UInt16)
    (m : Layout n) (protect : Users) (strict : Bool) (network : Bytes) :
    (p : Population) → Ledger.State n → Store → Store → List (Step p n) → List Tagged →
      List (Batch n) → List Packet → Prop
  | nil (p start store) :
      Span files codes bundle table messages enc chain m protect strict network p start store store [] [] [] []
  | cons {ctx hist states i limit d w v z} {r : Run n Word}
      {xs tr captures names lit cs rs log call a req tail rest bs ps} :
      Record files codes bundle table messages ctx hist states i enc chain m protect limit strict
        d w v r xs tr captures names lit cs rs log call a req →
      r.d.network = network →
      Span files codes bundle table messages enc chain m protect strict network r.p
        (ledger r.s r.xs) v z tail rest bs ps →
      Span files codes bundle table messages enc chain m protect strict network r.p r.s w z
        (r.xs ++ tail) (tagged rs ++ rest) (batch call :: bs)
        (NativeC10Output.predict names lit (publicInput r xs) ++ ps)

variable {p : Population} {steps : List (Step p n)} {ts : List Tagged} {bs : List (Batch n)}
  {ps : List Packet} {network : Bytes} {initial : Ledger.State n} {c : Codecs}
  {secrets : Credentials} {idle : List Nat} {texts : List String}

theorem series (runs : Span files codes bundle table messages enc chain m protect strict network p
    initial w v steps ts bs ps) :
    Series chain p enc m protect initial w v steps ts bs := by
  induction runs with
  | nil => exact .nil _ _
  | cons record _ _ ih => exact .cons record.piece ih

def verify (enc : Encoding) (initial : Ledger.State n) (steps : List (Step p n))
    (c : Codecs) (secrets : Credentials) (idle : List Nat) (texts : List String) (ps : List Packet) :=
  NativeC10Fresh.verify enc initial steps &&
  NativeC10Output.check c secrets (events steps) idle texts ps

theorem checked (runs : Span files codes bundle table messages enc chain m protect strict network p
    initial w v steps ts bs ps)
    (pass : verify enc initial steps c secrets idle texts ps = true) :
    NativeC10Series.Replayed chain p enc m protect initial w v steps ts bs ∧
    EdHistory.Report initial steps ∧
    (∀ j item, CredentialGuard.Contains p CredentialGuard.allUsers item →
      ¬ SharedObserver.Before (events steps) j item) ∧
    NativeC10Fresh.fresh (NativeC10Fresh.accounts enc p.verification) p.sha bs = true ∧
    (∀ ch b, List.IsPrefix b (stream ch ps) → Safe c (events steps) idle texts b) ∧
    ∀ (k : AssetKey), protect k.account = true →
      NativeC10Debits.outgoing k w.numeric.ledger (full ts) =
        (entries m bs).filter (fun e => decide (0 < paid k e)) ∧
      total debit k w.numeric.ledger (full ts) = volume (paid k) (entries m bs) := by
  obtain ⟨fresh,clean⟩ := Bool.and_eq_true_iff.mp pass
  have history := series runs
  obtain ⟨signers,safe,once⟩ := NativeC10Fresh.secured history fresh
  refine ⟨NativeC10Series.replayed history,signers,safe,once,NativeC10Output.protectedOutput clean,?_⟩
  intro k guard
  have exactCost := NativeC10Series.gross history k guard
  exact ⟨exactCost.1,exactCost.2.1⟩

variable {k : AssetKey} {pre post : List LedgerEvent} {e : LedgerEvent} {u : Iroha.Ledger}

def Explains (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (messages : List Bytes) (enc : Encoding) (chain : UInt16)
    (m : Layout n) (protect : Users) (strict : Bool) (network : Bytes) (p : Population)
    (w : Store) (bs : List (Batch n)) (pre : List LedgerEvent) (k : AssetKey)
    (e : LedgerEvent) (u : Iroha.Ledger) : Prop :=
  ∃ ctx hist states i limit d start finish r xs tr captures names lit cs rs log call a req earlier front rest,
    Record files codes bundle table messages ctx hist states i enc chain m protect limit strict
      d start finish r xs tr captures names lit cs rs log call a req ∧
    r.p = p ∧ r.d.network = network ∧ batch call ∈ bs ∧
    pre = earlier ++ front ∧ Iroha.replay earlier w.numeric.ledger = .ok start.numeric.ledger ∧
    log = front ++ e :: rest ∧ Iroha.replay front start.numeric.ledger = .ok u ∧
    Accounted files codes messages (configured files codes ctx enc hist) hist states i enc chain
      m strict d start r tr cs rs call a req k front u e

theorem atDebit (runs : Span files codes bundle table messages enc chain m protect strict network p
    initial w v steps ts bs ps) (guard : protect k.account = true)
    (cut : full ts = pre ++ e :: post) (prior : Iroha.replay pre w.numeric.ledger = .ok u)
    (charged : 0 < debit u k e) :
    Explains files codes bundle table messages enc chain m protect strict network p w bs pre k e u := by
  induction runs generalizing pre with
  | nil => simp [full] at cut
  | @cons ctx hist states i limit d start mid last r xs tr captures names lit cs rs log call a req
      tail rows more outputs record net _ ih =>
    rw [NativePosting.full_append] at cut
    have replayed := record.piece.ledger.replayed
    have first (front : List LedgerEvent) (within : pre = full (tagged rs) ++ front)
        (after : full rows = front ++ e :: post) :
        Explains files codes bundle table messages enc chain m protect strict network r.p start
          (batch call :: more) pre k e u := by
      rw [within,Iroha.replay_append,replayed] at prior
      obtain ⟨ctx',hist',states',i',lim',d',b,z,r',xs',tr',caps',ns',lit',cs',rs',log',c',a',q',
        earlier,part,rest,rec',pop,net',inside,whereAt,fromStart,location,before,payment⟩ :=
          ih after prior
      refine ⟨ctx',hist',states',i',lim',d',b,z,r',xs',tr',caps',ns',lit',cs',rs',log',c',a',q',
        full (tagged rs) ++ earlier,part,rest,rec',pop,net',List.mem_cons_of_mem _ inside,
        by rw [within,whereAt,List.append_assoc],?_,location,before,payment⟩
      rw [Iroha.replay_append,replayed]
      exact fromStart
    rcases List.append_eq_append_iff.mp cut with ⟨suffix,boundary,rest⟩|⟨suffix,boundary,rest⟩
    · exact first suffix boundary rest
    · cases suffix with
      | nil =>
        rw [List.append_nil] at boundary
        exact first [] (by rw [List.append_nil,boundary]) rest.symm
      | cons event after =>
        rw [List.cons_append,List.cons.injEq] at rest
        obtain ⟨rfl,_⟩ := rest
        have location : log = pre ++ e :: after := by
          rw [record.receipt.native.recorded,← NativePosting.full_mark]
          exact boundary
        exact ⟨ctx,hist,states,i,limit,d,start,mid,r,xs,tr,captures,names,lit,cs,rs,log,call,a,req,
          [],pre,after,record,rfl,net,List.mem_cons_self,rfl,rfl,location,prior,
          record.debits k (by simp [guarded,guard]) _ _ _ _ location prior charged⟩

end SoraSwap.NativeC10History
