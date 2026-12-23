/- SPDX-License-Identifier: Apache-2.0 -/
import C10WriterCredentials
import NativeC10DlmmReceipt

/-! A position can be named in one invocation and appear on another
channel, even across packet boundaries. Match signed ABI fields against
each complete output and the requested combined reading. -/
namespace DlmmCredentials
open SoraSwap
open NativeC10WriterHistory (Linked Published)
open NativeC10WriterStream (Secured)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store)
open NativePosting (Tagged)
open MultiSigner (Step events ledger)
open PostedHistory (Batch)
open CodeC10Privacy (Packet Channel)
open CodeC10ReturnAccess (Source)
open SignerTimeline (Population)
open SigningFiles (Bytes)
open ClientEcho (Credentials utf8)
open ResponseTokens (Codecs)
open AssetIntent (Ticket)
open CodeC10ArgumentOutput (patterns representations clear)
open CodeC10IntervalOutput (Hidden hidden signed restored subset)
open CodeC10Intervals (starts)
open WriterCredentials (outputs Confidential)
open NativeC10DlmmRead (replay)
open NativeC10DlmmReceipt (Settlement)
open LiquidityPosted (Manager State Ready)
set_option Elab.async false

def mask (a : Row) (extra : List String) (out : Bytes) :=
  (signed a.run).any fun (t,vs) =>
    (patterns a.codec.profile a.codec.network a.policy.forms vs
      (t.signature.keys.filter fun k => ("position_id" :: extra).contains k)).any fun ns =>
        starts (clear ns) out

variable {a : Row} {t : Ticket} {key value : String} {extra : List String} {raw out : Bytes}

def Covered (a : Row) (t : Ticket) (raw out : Bytes) (key value : String) :=
  Hidden [utf8 value] out ∧
  ∃ i v wire, CodeC10WriterFields.Installed a.codec.profile a.codec.network a.policy.forms
      a.call.1 t raw i key v wire ∧ v.text = value ∧
    Hidden (representations a.policy.forms v wire) out

theorem field (ticket : Secured a t raw) (ok : mask a extra out = true)
    (protect : key ∈ "position_id" :: extra) (entry : (key,value) ∈ t.args) :
    Covered a t raw out key value := by
  obtain ⟨i,v,packet,installed,txt⟩ := ticket.full.arguments.argument entry
  obtain ⟨vs,typed,_,f⟩ := installed.typed
  obtain ⟨_,loaded,typed',_⟩ := ticket.original.arguments
  cases Option.some.inj (typed.symm.trans typed')
  simp only [mask,restored loaded typed,Option.any_some,Option.any_eq_true] at ok
  obtain ⟨ns,found,pass⟩ := ok
  have member := (ticket.full.arguments.names key).mp ⟨value,entry⟩
  obtain ⟨_,_,atKey,ne,encoded,includeAll⟩ := CodeC10ArgumentOutput.selected found
    (List.mem_filter.mpr ⟨member,by simpa using protect⟩)
  cases Option.some.inj (atKey.symm.trans f.1)
  cases Option.some.inj (encoded.symm.trans f.2.2.2.2.1.stored)
  have safe : Hidden (representations a.policy.forms v packet) out :=
    subset (hidden.mp pass) includeAll
  refine ⟨?_,i,v,packet,installed,txt,safe⟩
  apply subset safe
  intro b mem
  rw [← txt] at mem
  cases List.mem_singleton.mp mem
  exact CodeC10ArgumentOutput.covers ne (.inl rfl)

variable {n : Nat} {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users}
  {strict : Bool} {network : Bytes} {p : Population} {w v : Store} {steps : List (Step p n)}
  {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet} {rows : List Row}
  {sources : List Source} {c : Manager n} {s : State n} {forms : Codecs} {secrets : Credentials}
  {idle : List Nat} {texts : List String} {order : List (Option Channel)}

def release (enc : Encoding) (steps : List (Step p n)) (forms : Codecs)
    (secrets : Credentials) (idle : List Nat) (texts : List String) (ps : List Packet)
    (c : Manager n) (s : State n) (bs : List (Batch n)) (rows : List Row) (sources : List Source)
    (order : List (Option Channel)) (extra : List String) :=
  (WriterCredentials.release enc s.ledger steps forms secrets idle texts ps rows order).filter
    fun bytes => (replay c s bs rows sources).isSome &&
      (outputs bytes ps order).all fun b => rows.all fun row => mask row extra b

theorem accepted :
    release enc steps forms secrets idle texts ps c s bs rows sources order extra = some raw ↔
    WriterCredentials.release enc s.ledger steps forms secrets idle texts ps rows order = some raw ∧
    (∃ z rs, replay c s bs rows sources = some (z,rs)) ∧
    ∀ b ∈ outputs raw ps order, ∀ row ∈ rows, mask row extra b = true := by
  simp only [release,Option.filter_eq_some_iff,Bool.and_eq_true,Option.isSome_iff_exists,
    Prod.exists,List.all_eq_true]

def Private (rows : List Row) (rs : List (DlmmReturn.Notice n)) (raw out : Bytes)
    (extra : List String) :=
  ∀ (i : Nat) (r : DlmmReturn.Notice n), rs[i]? = some r → ∃ a, rows[i]? = some a ∧ Secured a r.ticket raw ∧
    ∀ key ∈ "position_id" :: extra, ∀ value, (key,value) ∈ r.ticket.args →
      Covered a r.ticket raw out key value

theorem secured
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain m protect
      strict network p s.ledger w v steps ts bs ps rows)
    (ready : Ready c s)
    (ok : release enc steps forms secrets idle texts ps c s bs rows sources order extra = some raw) :
    NativeC10Funding.Audited compiled registryCodes bundle targetCalls signingBytes enc chain m
      protect strict network p s.ledger w v steps ts bs ps forms secrets ∧
    Published chain bs rows raw ∧
    ∃ z rs, replay c s bs rows sources = some (z,rs) ∧ z.ledger = ledger s.ledger steps ∧
      Settlement c s z bs rows sources rs raw ∧
      ∀ b ∈ outputs raw ps order,
        Confidential p (events steps) forms secrets idle texts rows b ∧ Private rows rs raw b extra := by
  obtain ⟨creds,run,screen⟩ := accepted.mp ok
  obtain ⟨published,pass,_⟩ := WriterCredentials.accepted.mp creds
  obtain ⟨funded,records,z,rs,replayed,closing,paid⟩ :=
    dlmmPayments history ready (NativeC10DlmmReceipt.accepted.mpr ⟨published,pass,run⟩)
  refine ⟨funded,records,z,rs,replayed,closing,paid,?_⟩
  intro b hit
  refine ⟨WriterCredentials.confidential history creds hit,?_⟩
  intro i r mem
  obtain ⟨_,_,_,row,_,_,pos,_,_,safe,_⟩ := paid.each i r mem
  exact ⟨row,pos,safe,fun _ keep _ entry =>
    field safe (screen b hit row (List.mem_of_getElem? pos)) keep entry⟩

theorem withheld (proposed : NativeC10WriterStream.publish rows = some raw)
    (member : out ∈ outputs raw ps order) (hit : a ∈ rows) (bad : mask a extra out = false) :
    release enc steps forms secrets idle texts ps c s bs rows sources order extra = none := by
  cases eq : release enc steps forms secrets idle texts ps c s bs rows sources order extra with
  | none => rfl
  | some bytes =>
    obtain ⟨creds,_,screen⟩ := accepted.mp eq
    cases Option.some.inj (proposed.symm.trans (WriterCredentials.accepted.mp creds).1)
    exact (Bool.false_ne_true (bad.symm.trans (screen out member a hit))).elim

/-- The selected name can cross a packet boundary, including in a decoded reading. -/
def sample (prefixBytes : Bytes) (suffix : String) (order : List (Option Channel)) :=
  (patterns IdentifierSamples.profile 369 CodeC10IntervalChecks.codecs
    [("position_id",.name "AB")] ["position_id"]).any fun ns =>
      (outputs prefixBytes [(.transfer,some ([suffix],[]))] order).all
        (starts (clear ns))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem boundaries :
    sample (utf8 "A") "B" [] = true ∧
    sample (utf8 "A") "B" [some .publication,none] = true ∧
    sample (utf8 "A") "B" [none,some .publication] = false ∧
    sample (utf8 "A\\u00") "42" [none,some .combined] = false := by
  decide +kernel

open Lean in
run_elab do
  for name in #[`DlmmCredentials.field, `DlmmCredentials.accepted, `DlmmCredentials.secured,
      `DlmmCredentials.withheld, `DlmmCredentials.boundaries] do
    unless (← getConstInfo name).isTheorem do throwError "expected a theorem for {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end DlmmCredentials
