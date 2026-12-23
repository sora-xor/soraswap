/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Funding
import NativeC10WriterStream

/-! Pair native records and response receipts by construction. A row can
only be prepended at the matching ledger and store, with the same run,
view and approval. Preserve an authenticated hub opening when supplied. -/
namespace SoraSwap.NativeC10WriterHistory
open NativeC10Consent (Users)
open NativeC10Verification (publicInput)
open NativeC10Package (Record)
open NativeC10Settlement (tagged)
open NativeC10History (Span verify)
open NativeC10ReceiptOutput (Released Plan)
open NativeC10Stream (Row Receipt)
open NativeC10WriterStream (Secured publish)
open NativeC10ChildReceipt (Pair)
open NativeC10Privacy (View)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store)
open NativePosting (Tagged)
open MultiSigner (Step ledger)
open PostedHistory (Batch batch)
open CodeC10Exposure (Run ops)
open CodeC10HostFrame (Word)
open CodeC10Privacy (Packet)
open CodeC10HubTransition (Evidence)
open CodeC10Policy (Loaded)
open SignerTimeline (Population)
open SigningFiles (Bytes)
open IdSyntax (Profile)
open AssetIntent (Ticket)
open ResponseTokens (Codecs)
open ClientEcho (Credentials)

variable {n : Nat}

def state (p : Profile) (chain : UInt16) (pair : Pair) (r : Run n Word) (plan : Plan n)
    (hub : Option Evidence) (t : Ticket) (auth : Ledger.Admit n) (raw : Bytes) :=
  ∀ ps, hub = some ps → ∃ source b e a q x,
    CodeC10HubReceipt.Attached ⟨p,chain⟩ source pair.1 r b e ps a plan.forms t auth raw q x

inductive Linked (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (messages : List Bytes) (enc : Encoding) (chain : UInt16)
    (m : Layout n) (protect : Users) (strict : Bool) (network : Bytes) :
    (p : Population) → Ledger.State n → Store → Store → List (Step p n) → List Tagged →
      List (Batch n) → List Packet → List Row → Prop
  | nil (p start store) :
      Linked files codes bundle table messages enc chain m protect strict network p start store store [] [] [] [] []
  | cons {ctx hist states i limit d w v z} {r : Run n Word}
      {xs tr captures names lit cs rs log call a req tail rest bs ps rows}
      {profile pair plan hub raw fuel} :
      Record files codes bundle table messages ctx hist states i enc chain m protect limit strict
        d w v r xs tr captures names lit cs rs log call a req →
      r.d.network = network →
      Released profile chain pair r tr plan a.ticket raw →
      state profile chain pair r plan hub a.ticket call.inv.auth raw →
      Linked files codes bundle table messages enc chain m protect strict network r.p
        (ledger r.s r.xs) v z tail rest bs ps rows →
      Linked files codes bundle table messages enc chain m protect strict network r.p r.s w z
        (r.xs ++ tail) (tagged rs ++ rest) (batch call :: bs)
        (NativeC10Output.predict names lit (publicInput r xs) ++ ps)
        (⟨n,⟨profile,chain⟩,pair,r,plan,fuel,hub,raw⟩ :: rows)

variable {files : List Loaded} {codes : List Nat} {bundle : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {messages : List Bytes} {enc : Encoding} {chain : UInt16}
  {m : Layout n} {protect : Users} {strict : Bool} {network : Bytes} {p : Population}
  {s : Ledger.State n} {w v : Store} {steps : List (Step p n)} {ts : List Tagged}
  {bs : List (Batch n)} {ps : List Packet} {rows : List Row} {raw : Bytes}
  {c : Codecs} {secrets : Credentials}

def Bound (chain : UInt16) (b : Batch n) (a : Row) (t : Ticket) :=
  ∃ (r : Run n Word) (pair : Pair) (plan : Plan n), ∃ profile fuel hub call approval,
    a = ⟨n,⟨profile,chain⟩,pair,r,plan,fuel,hub,a.bytes⟩ ∧ b = batch call ∧
    PostedHistory.lookup r.d b = some approval ∧ approval.ticket = t ∧ ops r = b.ops ∧
    FundingAdmission.permits call.inv.auth r.s b.ops = true ∧
    FundingReport.Report r.s (ledger r.s r.xs) b.ops ∧
    state profile chain pair r plan hub t call.inv.auth a.bytes

theorem paired (runs : Linked files codes bundle table messages enc chain m protect strict network p
    s w v steps ts bs ps rows) :
    Span files codes bundle table messages enc chain m protect strict network p s w v steps ts bs ps ∧
    rows.length = bs.length ∧
    ∀ (i : Nat) a, rows[i]? = some a → ∃ b tr t, bs[i]? = some b ∧ Receipt a tr t ∧ Bound chain b a t := by
  induction runs with
  | nil => exact ⟨.nil _ _ _,rfl,by simp⟩
  | cons recd net release hub _ ih =>
    refine ⟨.cons recd net ih.1,congrArg Nat.succ ih.2.1,?_⟩
    intro i a hit
    cases i with
    | succ i => exact ih.2.2 i a hit
    | zero =>
      cases Option.some.inj hit
      have one := recd.receipt.browser
      exact ⟨_,_,_,rfl,release,_,_,_,_,_,_,_,_,rfl,rfl,one.approved,rfl,one.operations,
        (FundingJournal.admission.mp one.executed).2.1,
        FundingReport.report (FundingJournal.executed one.executed),hub⟩

structure Published (chain : UInt16) (bs : List (Batch n)) (rows : List Row) (raw : Bytes) : Prop where
  length : rows.length = bs.length
  read : ∀ a ∈ rows, ∀ f ∈ a.policy.reads, f.1 = true
  captured : CodeC10Slices.captured (rows.flatMap fun a => a.policy.reads) = raw
  each : ∀ (i : Nat) a, rows[i]? = some a →
    ∃ b tr t, bs[i]? = some b ∧ Receipt a tr t ∧ Bound chain b a t ∧ Secured a t raw

def Sound (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (messages : List Bytes) :=
  ∀ {n : Nat} {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {strict : Bool}
    {network : Bytes} {p : Population} {s : Ledger.State n} {w v : Store}
    {steps : List (Step p n)} {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet}
    {rows : List Row} {raw : Bytes} {c : Codecs} {secrets : Credentials} {idle : List Nat} {texts : List String},
    Linked files codes bundle table messages enc chain m protect strict network p s w v steps ts bs ps rows →
    verify enc s steps c secrets idle texts ps = true → publish rows = some raw →
    NativeC10Funding.Audited files codes bundle table messages enc chain m protect strict network p
      s w v steps ts bs ps c secrets ∧ Published chain bs rows raw

theorem sound (funds : NativeC10Funding.Sound files codes bundle table messages)
    (streams : NativeC10WriterStream.Sound) : Sound files codes bundle table messages := by
  intro n enc chain m protect strict network p s w v steps ts bs ps rows raw c secrets idle texts runs pass ok
  obtain ⟨series,eq,witness⟩ := paired runs
  obtain ⟨read,captured,allRows⟩ := streams ok
  refine ⟨funds series pass,eq,read,captured,?_⟩
  intro i a hit
  obtain ⟨b,tr,t,atIndex,receipt,link⟩ := witness i a hit
  exact ⟨b,tr,t,atIndex,receipt,link,allRows a (List.mem_of_getElem? hit) tr t receipt⟩

end SoraSwap.NativeC10WriterHistory
