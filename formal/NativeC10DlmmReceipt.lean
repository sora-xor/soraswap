/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10DlmmHistory
import SoraSwap.DlmmExposure

/-! Only the already screened bytes leave the verifier. The keys, signed
notices and detailed pool states are local to the audit. -/
namespace SoraSwap.NativeC10DlmmReceipt
open NativeC10WriterHistory (Linked)
open NativeC10DlmmRead (readOne replay observed)
open NativeC10Stream (Row Receipt)
open NativeC10ReceiptOutput (Released Plan)
open CodeC10ReturnAccess (Source)
open CodeC10HubReturn (Returned)
open CodeC10Exposure (Run ops)
open CodeC10HostFrame (Word)
open CodeC10Policy (Loaded)
open CodeC10Privacy (Packet)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store)
open NativePosting (Tagged)
open PostedHistory (Batch batch lookup)
open MultiSigner (Call Step ledger)
open SignerTimeline (Population)
open SigningFiles (Bytes)
open LiquidityPosted (Manager State Ready)
open DlmmPayment (Paid)
open DlmmReturn (Notice)
open DlmmSeries (Chain)
open DlmmRules (Trade)

variable {n : Nat} {files : List Loaded} {codes : List Nat} {entries : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {messages : List Bytes} {enc : Encoding} {chain : UInt16}
  {m : Layout n} {protect : Users} {strict : Bool} {network : Bytes} {p : Population}
  {w v : Store} {steps : List (Step p n)} {ts : List Tagged}
  {bs : List (Batch n)} {ps : List Packet} {rows : List Row} {sources : List Source}
  {c : Manager n} {s u z : State n} {rs : List (Notice n)} {a : Row} {b : Batch n}
  {src : Source} {r : Notice n}

open NativeC10DlmmHistory (Audit Entry)
open NativeC10WriterStream (publish Secured)
open NativeC10History (verify)
open ResponseTokens (Codecs)
open ClientEcho (Credentials)
open DlmmExposure (Certified)

variable {raw : Bytes} {forms : Codecs} {secrets : Credentials}
  {idle : List Nat} {texts : List String}

def release (enc : Encoding) (steps : List (Step p n)) (forms : Codecs) (secrets : Credentials)
    (idle : List Nat) (texts : List String) (ps : List Packet) (c : Manager n)
    (s : State n) (bs : List (Batch n)) (rows : List Row) (sources : List Source) :=
  (publish rows).filter fun _ =>
    verify enc s.ledger steps forms secrets idle texts ps && (replay c s bs rows sources).isSome

theorem accepted :
    release enc steps forms secrets idle texts ps c s bs rows sources = some raw ↔
    publish rows = some raw ∧ verify enc s.ledger steps forms secrets idle texts ps = true ∧
    ∃ z rs, replay c s bs rows sources = some (z,rs) := by
  simp [release,Option.filter_eq_some_iff,Option.isSome_iff_exists,Prod.exists]

theorem denied (failed : replay c s bs rows sources = none) :
    release enc steps forms secrets idle texts ps c s bs rows sources = none := by
  simp [release,failed]

structure Settlement (c : Manager n) (s z : State n) (bs : List (Batch n)) (rows : List Row)
    (sources : List Source) (rs : List (Notice n)) (raw : Bytes) : Prop where
  paid : Audit c s bs rows sources rs z
  amounts : Certified c s z bs rs
  shape : bs.length = rs.length ∧ rows.length = rs.length ∧ sources.length = rs.length
  each : ∀ (i : Nat) r, rs[i]? = some r → ∃ t u b a src,
    bs[i]? = some b ∧ rows[i]? = some a ∧ sources[i]? = some src ∧ Entry c t u b a src r ∧
    Secured a r.ticket raw ∧
    Certified c s t (bs.take i) (rs.take i) ∧ Certified c u z (bs.drop (i+1)) (rs.drop (i+1))
  segments : ∀ i k, ∃ t u, Certified c s t (bs.take i) (rs.take i) ∧
    Certified c t u ((bs.drop i).take k) ((rs.drop i).take k) ∧
    Certified c u z (bs.drop (i+k)) (rs.drop (i+k))
  collection : ∀ (i : Nat) a b name, rs[i]? = some a → rs[i+1]? = some b →
    DlmmRules.claim a.ticket = some name → DlmmRules.claim b.ticket ≠ some name

theorem settlement (streams : NativeC10WriterStream.Sound)
    (ok : Audit c s bs rows sources rs z) (out : publish rows = some raw) :
    Settlement c s z bs rows sources rs raw := by
  obtain ⟨history,shape⟩ := NativeC10DlmmHistory.series ok
  refine ⟨ok,DlmmExposure.certified history,⟨(DlmmSeries.endpoints history).2.2.1,shape⟩,
    ?_,DlmmExposure.range history,fun _ _ _ _ => DlmmSeries.noRepeat history⟩
  intro i r hit
  obtain ⟨t,u,b,a,src,atBatch,atRow,atSource,left,paid,right⟩ := NativeC10DlmmHistory.indexed ok hit
  obtain ⟨tr,receipt⟩ := paid.witness
  exact ⟨t,u,b,a,src,atBatch,atRow,atSource,paid,
    (streams out).2.2 a (List.mem_of_getElem? atRow) tr _ receipt,
    DlmmExposure.certified (NativeC10DlmmHistory.series left).1,
    DlmmExposure.certified (NativeC10DlmmHistory.series right).1⟩

def Sound (files : List Loaded) (codes : List Nat) (entries : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (messages : List Bytes) :=
  ∀ {n : Nat} {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {strict : Bool}
    {network : Bytes} {p : Population} {w v : Store} {steps : List (Step p n)} {ts : List Tagged}
    {bs : List (Batch n)} {ps : List Packet} {rows : List Row} {sources : List Source}
    {c : Manager n} {s : State n} {raw : Bytes} {forms : Codecs} {secrets : Credentials}
    {idle : List Nat} {texts : List String},
    Linked files codes entries table messages enc chain m protect strict network p
      s.ledger w v steps ts bs ps rows →
    Ready c s → release enc steps forms secrets idle texts ps c s bs rows sources = some raw →
    NativeC10Funding.Audited files codes entries table messages enc chain m protect strict network p
      s.ledger w v steps ts bs ps forms secrets ∧
    NativeC10WriterHistory.Published chain bs rows raw ∧
    ∃ z rs, replay c s bs rows sources = some (z,rs) ∧ z.ledger = ledger s.ledger steps ∧
      Settlement c s z bs rows sources rs raw

theorem sound (records : NativeC10WriterHistory.Sound files codes entries table messages)
    (streams : NativeC10WriterStream.Sound) : Sound files codes entries table messages := by
  intro n enc chain m protect strict network p w v steps ts bs ps rows sources c s raw
    forms secrets idle texts linked ready ok
  obtain ⟨out,pass,z,rs,run⟩ := accepted.mp ok
  obtain ⟨audit,closing⟩ := NativeC10DlmmHistory.audited linked ready rfl run
  obtain ⟨funded,ordered⟩ := records linked pass out
  exact ⟨funded,ordered,z,rs,run,closing,settlement streams audit out⟩

end SoraSwap.NativeC10DlmmReceipt
