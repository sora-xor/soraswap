/- SPDX-License-Identifier: Apache-2.0 -/
import C10WalletDisclosure
import SoraSwap.WireList

/-! Screen the complete sequence of captured fields followed by the
requested output order. Fragments may cross field, request and output
boundaries. The order is explicit and need not include every channel. -/
namespace WirePrivacy
open SoraSwap
open NativeC10WriterHistory (Linked)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store)
open NativePosting (Tagged)
open MultiSigner (Step events)
open PostedHistory (Batch)
open CodeC10Privacy (Packet Channel)
open CodeC10Policy (Loaded)
open SignerTimeline (Population Event)
open SigningFiles (Bytes)
open ClientEcho (Credentials utf8)
open ResponseTokens (Codecs)
open WireList (Capture)
open WriterCredentials (permitted output)
open WalletRegistry (InScope)
open WalletScreen (Safe test)
set_option Elab.async false

variable {n : Nat} {files : List Loaded} {codes : List Nat} {entries : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {messages : List Bytes} {enc : Encoding} {chain : UInt16}
  {m : Layout n} {protect : Users} {strict : Bool} {network : Bytes} {p : Population}
  {s : Ledger.State n} {w v : Store} {steps : List (Step p n)} {ts : List Tagged}
  {bs : List (Batch n)} {ps : List Packet} {rows : List Row} {raw : Bytes}
  {c : Codecs} {secrets : Credentials} {idle : List Nat} {texts : List String}
  {order : List (Option Channel)} {vs : List Capture} {x : Capture} {b part : Bytes}
  {es : List (Event p)} {i : Nat}

def fields (x : Capture) : List Bytes :=
  let f := x.frame
  let h := f.headers
  [x.body,utf8 f.network,utf8 f.account,utf8 f.address,utf8 f.entry,f.payload,
    utf8 h.account,utf8 h.publicKey,utf8 h.signature,h.timestamp,h.nonce]

def joined (vs : List Capture) (raw : Bytes) (ps : List Packet) (order : List (Option Channel)) :=
  (vs.flatMap fields).flatten ++ order.flatMap (output raw ps)

def audit (es : List (Event p)) (c : Codecs) (secrets : Credentials) (idle : List Nat)
    (texts : List String) (rows : List Row) (vs : List Capture) (raw : Bytes)
    (ps : List Packet) (order : List (Option Channel)) :=
  let b := joined vs raw ps order
  permitted es c secrets idle texts rows b && test c secrets rows b

theorem inside (mem : x ∈ vs) (field : b ∈ fields x) :
    List.IsInfix b (joined vs raw ps order) := by
  have hit := List.mem_flatMap.mpr ⟨x,mem,field⟩
  obtain ⟨front,rest,split⟩ := List.append_of_mem hit
  refine ⟨front.flatten,rest.flatten ++ order.flatMap (output raw ps),?_⟩
  simp only [joined,split,List.flatten_append,List.flatten_cons,List.append_assoc]

theorem body (mem : x ∈ vs) : List.IsInfix x.body (joined vs raw ps order) := by
  exact inside mem List.mem_cons_self

theorem narrow (safe : Safe p es c secrets idle texts rows b) (hit : List.IsInfix part b) :
    Safe p es c secrets idle texts rows part := by
  have keys : ∀ i, InScope es idle rows i → WriterCredentials.Protected p i part :=
    fun j use _ cut => safe.privacy.keys j use _ (cut.trans hit)
  refine ⟨⟨safe.privacy.closed,?_,safe.privacy.complete,keys,
    fun _ cut => safe.privacy.intervals _ (cut.trans hit),
    fun _ cut => safe.privacy.forms _ (cut.trans hit)⟩,?_⟩
  · exact fun a mem _ cut => safe.privacy.rowTexts a mem _ (cut.trans hit)
  · exact fun j use => ⟨keys j use,
      fun _ _ _ cut => (safe.profiles j use).2 _ _ _ (cut.trans hit)⟩

variable (history : Linked files codes entries table messages enc chain m protect strict network p
      s w v steps ts bs ps rows)
    (ok : WalletScreen.release enc protect s steps c secrets idle texts ps rows order = some raw)

include history ok in
theorem guarded (pass : audit (events steps) c secrets idle texts rows vs raw ps order = true) :
    Safe p (events steps) c secrets idle texts rows (joined vs raw ps order) := by
  have prior := (WalletScreen.guarded history ok (b := raw) List.mem_cons_self).privacy
  simp only [audit,permitted,test,Bool.and_eq_true,List.all_eq_true] at pass
  obtain ⟨⟨main,localPass⟩,base,rowPass⟩ := pass
  have localKeys := (WriterCredentials.keys history localPass).2
  have keys : ∀ j, InScope (events steps) idle rows j →
      WriterCredentials.Protected p j (joined vs raw ps order) := by
    intro j hit
    rcases hit with active|extra|row
    · exact localKeys j (.inl active)
    · exact fun _ cut => (CodeC10Intervals.safe main cut).1 j (.inr extra)
    · exact localKeys j (.inr row)
  refine ⟨⟨prior.closed,WriterCredentials.text localPass,prior.complete,keys,
    fun _ cut => CodeC10Intervals.safe main cut,
    fun _ cut _ _ seen frag _ form => CodeC10Intervals.covered main cut seen frag form⟩,?_⟩
  intro j hit
  refine ⟨keys j hit,?_⟩
  rcases hit with active|extra|row
  · exact SeedIntervals.safe prior.complete base (.inl active)
  · exact SeedIntervals.safe prior.complete base (.inr extra)
  · exact WalletScreen.rowProtection history localPass rowPass row

include history ok in
theorem fieldSafe (pass : audit (events steps) c secrets idle texts rows vs raw ps order = true)
    (mem : x ∈ vs) (field : b ∈ fields x) :
    Safe p (events steps) c secrets idle texts rows b := by
  exact narrow (guarded history ok pass) (inside mem field)

include history ok in
theorem withheld {view wire msg : Bytes} (hit : InScope (events steps) idle rows i)
    (pos : List.IsInfix part (joined vs raw ps order)) (seen : CurlRelease.Reading part view)
    (cut : List.IsInfix wire view) (encoded : SeedCompact.Spells wire msg)
    (leak : List.IsInfix (p.secret i).val msg) :
    audit (events steps) c secrets idle texts rows vs raw ps order = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  have safe := ((guarded history ok pass).profiles i hit).2
  exact safe _ _ _ pos seen cut ⟨[],[],by simp⟩ encoded leak

open Lean in
run_elab do
  for name in #[`WirePrivacy.inside,
      `WirePrivacy.body,
      `WirePrivacy.narrow,
      `WirePrivacy.guarded,
      `WirePrivacy.fieldSafe,
      `WirePrivacy.withheld] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WirePrivacy
