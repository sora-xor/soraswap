/- SPDX-License-Identifier: Apache-2.0 -/
import C10WireOrder
import C10WirePrivacy

namespace WireTrace
open SoraSwap
open NativeC10WriterHistory (Linked)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store)
open NativePosting (Tagged)
open MultiSigner (Step events)
open PostedHistory (Batch batch)
open CodeC10Privacy (Packet Channel)
open CodeC10Policy (Loaded)
open SignerTimeline (Population Event)
open SigningFiles (Bytes)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open CanonicalRequest (Accepted)
open RequestSigning.Projection (Network)
open WireList (Capture capture verify project)
open BrowserSubmission (Delivery)
open WirePrivacy (audit)
set_option Elab.async false

variable {n : Nat} {files : List Loaded} {codes : List Nat}
  {entries : List AssetAccess.Entry} {table : CodeC10Dispatch.Table} {messages : List Bytes}
  {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {strict : Bool}
  {p : Population} {s : Ledger.State n} {w v : Store} {steps : List (Step p n)}
  {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet} {rows : List Row} {raw : Bytes}
  {c : Codecs} {secrets : Credentials} {idle : List Nat} {texts : List String} {b : Batch n}
  {j : Nat} {req : Accepted} {net : Network} {cap : Capture} {vs : List Capture} {k : Nat}
  {order : List (Option Channel)} {alt : Capture} {es : List (Event p)}

def extract : Event p → Option (Nat × Capture)
  | .send i (.browser d) => some (i,capture d)
  | _ => none

def browser (es : List (Event p)) := (es.filterMap extract).map Prod.snd

theorem recorded :
    (j,cap) ∈ es.filterMap extract ↔
      ∃ d, Event.send j (.browser d) ∈ es ∧ capture d = cap := by
  constructor
  · intro mem
    obtain ⟨e,hit,eq⟩ := List.mem_filterMap.mp mem
    cases e with
    | send i ev =>
      cases ev with
      | browser d =>
        obtain ⟨rfl,same⟩ := Prod.mk.inj (Option.some.inj eq)
        exact ⟨d,hit,same⟩
      | other => contradiction
    | _ => contradiction
  · rintro ⟨d,hit,rfl⟩
    exact List.mem_filterMap.mpr ⟨_,hit,rfl⟩

def equal (a b : Capture) :=
  decide (a.body = b.body ∧ a.frame.network = b.frame.network ∧ a.frame.account = b.frame.account ∧
    a.frame.address = b.frame.address ∧ a.frame.entry = b.frame.entry ∧ a.frame.payload = b.frame.payload ∧
    a.frame.headers.account = b.frame.headers.account ∧ a.frame.headers.publicKey = b.frame.headers.publicKey ∧
    a.frame.headers.signature = b.frame.headers.signature ∧
    a.frame.headers.timestamp = b.frame.headers.timestamp ∧ a.frame.headers.nonce = b.frame.headers.nonce)

theorem equal_iff : equal cap alt = true ↔ cap = alt := by
  rcases cap with ⟨_,⟨_,_,_,_,_,⟨_,_,_,_,_⟩⟩⟩
  rcases alt with ⟨_,⟨_,_,_,_,_,⟨_,_,_,_,_⟩⟩⟩
  simp [equal]

def logged (es : List (Event p)) (b : Batch n) (cap : Capture) :=
  b.tag.any fun tag => (es.filterMap extract).any fun x => tag.1 == x.1 && equal x.2 cap

theorem logged_iff (tag : b.tag = some (j,req.val)) :
    logged es b cap = true ↔ ∃ d, Event.send j (.browser d) ∈ es ∧ capture d = cap := by
  rw [← recorded]
  simp only [logged,tag,Option.any_some,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,equal_iff]
  constructor
  · rintro ⟨⟨i,x⟩,mem,rfl,rfl⟩
    exact mem
  · exact fun mem => ⟨_,mem,rfl,rfl⟩

/-- Require the recorded signature bytes as well as a valid public
signature. The event log may also include sends without a posted batch. -/
def trace (es : List (Event p)) (bs : List (Batch n)) (vs : List Capture) :=
  decide (bs.length = vs.length) && (bs.zip vs).all fun x => logged es x.1 x.2

theorem checked (ok : trace es bs vs = true) (i : bs[k]? = some b) (j : vs[k]? = some cap) :
    logged es b cap = true := by
  apply List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (b,cap)
  apply List.mem_of_getElem? (i := k)
  exact List.getElem?_zip_eq_some.mpr ⟨i,j⟩

variable (history : Linked files codes entries table messages enc chain m protect strict net.bytes p
    s w v steps ts bs ps rows)

include history in
theorem complete :
    ∃ vs, verify chain net (project p) bs vs = true ∧ trace (events steps) bs vs = true := by
  obtain ⟨vs,valid,all⟩ := WireHistory.complete history
  refine ⟨vs,valid,Bool.and_eq_true_iff.mpr ⟨decide_eq_true (WireList.length valid),List.all_eq_true.mpr ?_⟩⟩
  rintro ⟨b,cap⟩ mem
  obtain ⟨k,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨a,atSlot⟩ := List.getElem?_zip_eq_some.mp hit
  obtain ⟨x,idx,j,r,d,sig,entry,send,_,eq⟩ := all k b a
  cases Option.some.inj (show some cap = some x from atSlot.symm.trans idx)
  exact (logged_iff entry.tag).mpr ⟨d,send,eq.symm⟩

include history in
theorem actual (ok : WalletScreen.release enc protect s steps c secrets idle texts ps rows order = some raw)
    (pass : audit (events steps) c secrets idle texts rows (browser (events steps)) raw ps order = true)
    {d : Delivery (p.context j)} (sent : Event.send j (.browser d) ∈ events steps) :
    ∀ bytes ∈ WirePrivacy.fields (capture d),
      WalletScreen.Safe p (events steps) c secrets idle texts rows bytes := by
  have mem : capture d ∈ browser (events steps) :=
    List.mem_map.mpr ⟨(j,capture d),recorded.mpr ⟨d,sent,rfl⟩,rfl⟩
  exact fun _ h => WirePrivacy.fieldSafe history ok pass mem h

open Lean in
run_elab do
  for name in #[`WireTrace.recorded,
      `WireTrace.equal_iff,
      `WireTrace.logged_iff,
      `WireTrace.checked,
      `WireTrace.complete,
      `WireTrace.actual] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WireTrace
