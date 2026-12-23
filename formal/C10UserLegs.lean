/- SPDX-License-Identifier: Apache-2.0 -/
import C10NativeCushion

/-! At every physical prefix of a linked writer history, a protected
asset key receives its exact principal balance plus all auxiliary credits.
Each real charge has the approved writer, request and signer. Its key
is screened on the response and the selected streams and their join. -/
namespace UserLegs
open SoraSwap
open NativeC10WriterHistory (Linked Published)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open NativeScale (Layout Matches)
open NativeProgram (Store)
open NativePosting (Tagged Reconciled full selected extras auxiliary)
open MultiSigner (Step events ledger)
open PostedHistory (Batch)
open CodeC10Privacy (Packet Channel)
open SignerTimeline (Population)
open SigningFiles (Bytes)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open Iroha (LedgerEvent AssetKey burnedBy)
open NativeWallet (paid received volume)
open Native (debit credit)
open NativeC10Conservation (Closing)
set_option Elab.async false

variable {n : Nat} {enc : Encoding} {chain : UInt16} {layout : Layout n} {protect : Users}
  {strict : Bool} {network : Bytes} {p : Population} {w endStore : Store} {steps : List (Step p n)}
  {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet} {rows : List Row}
  {forms : Codecs} {secrets : Credentials} {raw : Bytes} {idle : List Nat}
  {texts : List String} {order : List (Option Channel)}

open NativeScope (Scope Allowed replayLedger)
variable {g : Scope n} {a : Ledger.Asset} {i : Fin n} {s t : Ledger.State n}
  {l u v : Iroha.Ledger} {key : AssetKey} {e : LedgerEvent}
  {left right : List Tagged} {xs ys : List (Ledger.Op n)}
open NativeLegs (Cut localState incoming outgoing)
open NativeC10HistoryApproval (Authorized Signer)
open WriterCredentials (Confidential outputs Protected)
open NativeOwnerRules (owner)

structure Wallet (layout : Layout n) (s : Ledger.State n) (bs : List (Batch n))
    (left : List Tagged) (l u : Iroha.Ledger) (a : Ledger.Asset) (i : Fin n) : Prop where
  free : outgoing (layout.key a i) left = 0
  charges : NativeC10Debits.outgoing (layout.key a i) l (full left) =
    (((bs.flatMap Batch.ops).take (selected left).length).map layout.event).filter
      fun e => decide (0 < paid (layout.key a i) e)
  debitTotal : Native.total debit (layout.key a i) l (full left) =
    volume (paid (layout.key a i)) (((bs.flatMap Batch.ops).take (selected left).length).map layout.event)
  balance : u.amount (layout.key a i) =
    (localState s bs left).balance a i + incoming (layout.key a i) left
  minimum : (localState s bs left).balance a i ≤ u.amount (layout.key a i)

theorem protectedWallet (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
    layout protect strict network p s w endStore steps ts bs ps rows)
    (split : ts = left ++ right)
    (prefixRun : Cut layout s (ledger s steps) w.numeric.ledger endStore.numeric.ledger u left right bs)
    (guard : protect (layout.key a i).account) :
    Wallet layout s bs left w.numeric.ledger u a i := by
  have span := (NativeC10WriterHistory.paired history).1
  have replay := NativeC10Series.replayed (NativeC10History.series span)
  have valid : Allowed left := by
    intro x mem
    apply NativeC10Conservation.extra span
    rw [split,extras,List.filter_append,List.map_append]
    exact List.mem_append_left _ mem
  have whole := replay.zero _ guard
  obtain ⟨_,_,_,costs⟩ := NativePosting.cut replay.accounting split
  have add := costs debit (layout.key a i)
  have zero : auxiliary debit (layout.key a i) w.numeric.ledger left = 0 := by omega
  have free : outgoing (layout.key a i) left = 0 :=
    (NativeScope.measures prefixRun.first.replayed valid _).1.symm.trans zero
  have balance := prefixRun.amounts.balance a i
  rw [free,Nat.add_zero] at balance
  refine ⟨free,?_,?_,balance,by omega⟩
  · exact (NativeC10Debits.ordered prefixRun.first.replayed prefixRun.first.kind zero).trans
      (congrArg (List.filter _) prefixRun.events)
  · rw [prefixRun.first.debits,zero,Nat.add_zero]
    exact congrArg (volume _) prefixRun.events

theorem covered (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
    layout protect strict network p s w endStore steps ts bs ps rows)
    (active : bs ≠ []) (guard : ∀ a i, (a,i) ∈ g.wallets → protect (layout.key a i).account) :
    NativeCushion.check layout g ts := by
  apply (NativeCushion.exact history active).mpr
  intro left right split u run a i hit
  obtain ⟨v,cut⟩ := NativeLegs.atCut history active split
  cases Except.ok.inj (cut.first.replayed.symm.trans run)
  exact (protectedWallet history split cut (guard a i hit)).minimum

def Approved (enc : Encoding) (chain : UInt16) (layout : Layout n) (protect : Users)
    (strict : Bool) (network : Bytes) (p : Population) (s : Ledger.State n) (w : Store)
    (steps : List (Step p n)) (bs : List (Batch n)) (ps : List Packet)
    (forms : Codecs) (secrets : Credentials) (raw : Bytes) (order : List (Option Channel))
    (left : List Tagged) (key : AssetKey) (e : LedgerEvent) (u : Iroha.Ledger) :=
  Authorized compiled registryCodes bundle targetCalls signingBytes enc chain layout
    protect strict network p s w steps bs ps forms secrets (full left) key e u ∧
  (∃ b ∈ bs, ∃ id req, key.account = owner enc (p.verification id) ∧
    Signer chain p s steps ps forms secrets b id req) ∧
  ∀ b id req, Signer chain p s steps ps forms secrets b id req →
    ∀ out ∈ outputs raw ps order, Protected p id out

theorem authorized (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
    layout protect strict network p s w endStore steps ts bs ps rows)
    (ok : WriterCredentials.release enc s steps forms secrets idle texts ps rows order = some raw)
    (guard : protect key.account)
    (cut : full ts = full left ++ e :: full right)
    (before : Iroha.replay (full left) w.numeric.ledger = .ok u) (charge : 0 < debit u key e) :
    Approved enc chain layout protect strict network p s w steps bs ps forms secrets raw order left key e u := by
  have auth := NativeC10HistoryApproval.authorized (NativeC10WriterHistory.paired history).1
    (WriterCredentials.accepted.mp ok).2.1 guard cut before charge
  refine ⟨auth,?_,fun _ id _ signer _ mem =>
    (WriterCredentials.confidential history ok mem).keys id (.inl signer.used)⟩
  obtain ⟨ctx,hist,states,i,limit,d,start,finish,r,xs,tr,captures,names,lit,cs,rs,log,call,a,req,
    earlier,front,rest,lft,item,rgt,event,effect,nativeCall,native,x,y,parents,leaf,
    _,_,_,member,_,_,_,_,_,account,signer,_⟩ := auth
  exact ⟨_,member,_,req,account,signer⟩

theorem secured (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
    layout protect strict network p s w endStore steps ts bs ps rows)
    (ok : WriterCredentials.release enc s steps forms secrets idle texts ps rows order = some raw)
    (active : bs ≠ []) :
    Published chain bs rows raw ∧
    (∀ out ∈ outputs raw ps order, Confidential p (events steps) forms secrets idle texts rows out) ∧
    ∀ left rest, ts = left ++ rest →
      ∃ u, Cut layout s (ledger s steps) w.numeric.ledger endStore.numeric.ledger u left rest bs ∧
        (∀ a i, protect (layout.key a i).account →
          Wallet layout s bs left w.numeric.ledger u a i) ∧
        ∀ flag e right, rest = (flag,e) :: right → ∀ key, protect key.account = true →
          0 < debit u key e → flag = true ∧
            Approved enc chain layout protect strict network p s w steps bs ps forms secrets raw order left key e u := by
  refine ⟨(WriterCredentials.audited history ok).2.1,
    fun _ hit => WriterCredentials.confidential history ok hit,?_⟩
  intro left rest split
  obtain ⟨u,cut⟩ := NativeLegs.atCut history active split
  refine ⟨u,cut,fun _ _ guard => protectedWallet history split cut guard,?_⟩
  intro flag e right first key guard charge
  have eq : full ts = full left ++ e :: full right := by rw [split,NativePosting.full_append,first]; rfl
  refine ⟨?_,authorized history ok guard eq cut.first.replayed charge⟩
  have span := (NativeC10WriterHistory.paired history).1
  have replay := NativeC10Series.replayed (NativeC10History.series span)
  have whole := replay.zero key guard
  obtain ⟨v,prev,_,costs⟩ := NativePosting.cut replay.accounting split
  cases Except.ok.inj (prev.replayed.symm.trans cut.first.replayed)
  have add := costs debit key
  rw [first] at add
  cases flag with
  | true => rfl
  | false =>
    have done := cut.rest.replayed
    rw [first] at done
    change Iroha.replay (e :: full right) u = _ at done
    cases applied : e.apply u with
    | error err => simp [Iroha.replay,applied] at done
    | ok next =>
      simp only [auxiliary,applied,Bool.false_eq_true,↓reduceIte] at add
      omega

open Lean in
run_elab do
  for name in #[`UserLegs.protectedWallet,
      `UserLegs.covered,
      `UserLegs.authorized,
      `UserLegs.secured] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end UserLegs
