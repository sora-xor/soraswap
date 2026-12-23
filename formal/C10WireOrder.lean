/- SPDX-License-Identifier: Apache-2.0 -/
import C10WireHistory

namespace WireOrder
open SoraSwap
open NativeC10WriterHistory (Linked)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store)
open NativePosting (Tagged)
open MultiSigner (Step)
open PostedHistory (Batch)
open CodeC10Privacy (Packet Channel)
open CodeC10Policy (Loaded)
open SignerTimeline (Population)
open SigningFiles (Bytes)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open RequestSigning.Projection (Network)
open WireList (Capture verify project)
open NativeC10Fresh (request accounts fresh)
set_option Elab.async false

variable {n : Nat} {files : List Loaded} {codes : List Nat}
  {entries : List AssetAccess.Entry} {table : CodeC10Dispatch.Table} {messages : List Bytes}
  {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {strict : Bool}
  {p : Population} {s : Ledger.State n} {w v : Store} {steps : List (Step p n)}
  {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet} {rows : List Row} {raw : Bytes}
  {c : Codecs} {secrets : Credentials} {idle : List Nat} {texts : List String} {b : Batch n}
  {j : Nat} {net : Network} {cap : Capture} {vs us : List Capture} {k l : Nat}
  {order : List (Option Channel)} {alt : Capture}

def SameRequest (a b : Capture) :=
  a.body = b.body ∧ a.frame.headers.timestamp = b.frame.headers.timestamp ∧
    a.frame.headers.nonce = b.frame.headers.nonce

theorem uniqueSlot (once : fresh (accounts enc p.verification) p.sha bs = true)
    (first : verify chain net (project p) bs vs = true)
    (second : verify chain net (project p) bs us = true)
    (i : vs[k]? = some cap) (j : us[l]? = some alt) (equal : SameRequest cap alt) : k = l := by
  obtain ⟨a,x,ok⟩ := WireList.slot first i
  obtain ⟨b,y,pass⟩ := WireList.slot second j
  obtain ⟨u,q,t,_⟩ := WireList.item_iff.mp ok
  obtain ⟨z,r,h,_⟩ := WireList.item_iff.mp pass
  obtain ⟨same,key⟩ := WireList.recover ok pass t h equal.1 equal.2.1 equal.2.2
  change p.verification u = p.verification z at key
  have clean := of_decide_eq_true (Bool.and_eq_true_iff.mp once).1
  have size : k < bs.length := (List.getElem?_eq_some_iff.mp x).choose
  apply (List.Nodup.getElem?_inj (by simpa only [List.length_map] using size) clean).mp
  simp only [List.getElem?_map,x,y,Option.map_some,request,accounts,t,h,same,key]

theorem refused (once : fresh (accounts enc p.verification) p.sha bs = true)
    (first : verify chain net (project p) bs vs = true)
    (i : vs[k]? = some cap) (j : us[l]? = some alt) (equal : SameRequest cap alt) (moved : k ≠ l) :
    verify chain net (project p) bs us = false := by
  exact Bool.eq_false_iff.mpr fun second => moved (uniqueSlot once first second i j equal)

theorem count (wrong : bs.length ≠ vs.length) :
    verify chain net (project p) bs vs = false := by
  exact Bool.eq_false_iff.mpr fun pass => wrong (WireList.length pass)

theorem modified (first : verify chain net (project p) bs vs = true)
    (i : vs[k]? = some cap) (j : us[k]? = some alt)
    (change : cap.body ≠ alt.body ∨ ¬WireMatch.Same cap.frame alt.frame) :
    verify chain net (project p) bs us = false := by
  apply Bool.eq_false_iff.mpr
  intro second
  obtain ⟨a,x,ok⟩ := WireList.slot first i
  obtain ⟨b,y,pass⟩ := WireList.slot second j
  cases Option.some.inj (x.symm.trans y)
  obtain ⟨_,_,tag,body,valid⟩ := WireList.item_iff.mp ok
  obtain ⟨raw,checked⟩ := (WireList.tagged tag).mp pass
  exact change.elim (· (body.symm.trans raw)) (· ((WireMatch.exact valid).mp checked).1)

theorem foreign {other : UInt16} {next : Network} (first : verify chain net (project p) bs vs = true)
    (hit : b ∈ bs) (wrong : chain ≠ other ∨ net ≠ next) :
    verify other next (project p) bs us = false := by
  apply Bool.eq_false_iff.mpr
  intro second
  obtain ⟨_,_,_,_,ok⟩ := WireList.member first hit
  obtain ⟨_,_,_,_,pass⟩ := WireList.member second hit
  obtain ⟨_,_,tag,_,valid⟩ := WireList.item_iff.mp ok
  obtain ⟨a,b,_⟩ := WireCheck.unique valid ((WireList.tagged tag).mp pass).2
  exact wrong.elim (· a) (· b)

variable (history : Linked files codes entries table messages enc chain m protect strict net.bytes p
    s w v steps ts bs ps rows)

include history in
theorem checked (ok : WalletScreen.release enc protect s steps c secrets idle texts ps rows order = some raw) :
    fresh (accounts enc p.verification) p.sha bs = true := by
  have span := (NativeC10WriterHistory.paired history).1
  have old := (WalletScreen.accepted.mp ok).1
  exact (NativeC10History.checked span (WriterCredentials.accepted.mp old).2.1).2.2.2.1

include history in
theorem noReplay (ok : WalletScreen.release enc protect s steps c secrets idle texts ps rows order = some raw)
    (first : verify chain net (project p) bs vs = true)
    (i : vs[k]? = some cap) (j : vs[l]? = some alt) (equal : SameRequest cap alt) : k = l := by
  exact uniqueSlot (checked history ok) first first i j equal

open Lean in
run_elab do
  for name in #[`WireOrder.uniqueSlot,
      `WireOrder.refused,
      `WireOrder.count,
      `WireOrder.modified,
      `WireOrder.foreign,
      `WireOrder.checked,
      `WireOrder.noReplay] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WireOrder
