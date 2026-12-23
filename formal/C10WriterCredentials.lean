/- SPDX-License-Identifier: Apache-2.0 -/
import C10WriterChecks
import NativeC10WriterHistory

/-! Across a linked history use the original population for every signer.
A signer can be used in a different batch from the one that produced a
particular output fragment. Every screen sees the full concatenation. -/
namespace WriterCredentials
open SoraSwap
open NativeC10WriterHistory (Linked Published)
open NativeC10WriterStream (publish)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store)
open NativePosting (Tagged)
open MultiSigner (Step events)
open PostedHistory (Batch)
open CodeC10Privacy (Packet)
open CodeC10Policy (Loaded)
open SignerTimeline (Population Event)
open CredentialBinding (Uses)
open SigningFiles (Bytes)
open ClientEcho (Credentials utf8)
open ResponseTokens (Codecs)
open CurlRelease (Reading)
set_option Elab.async false

def Screened (rows : List Row) (raw : Bytes) :=
  ∀ a ∈ rows, CodeC10Intervals.check a.policy.forms a.policy.credentials
    (events a.run.xs) a.policy.idle a.policy.texts raw = true

def Protected (p : Population) (i : Nat) (raw : Bytes) :=
  ∀ bs, List.IsInfix bs raw →
    PrivateCoverage.Protected (p.secret i) bs ∧
    ∀ view part, Reading bs view → List.IsInfix part view →
      ∀ word, SignerSpelling.Spelling (p.secret i) word → ¬List.IsInfix word part

def Closed {p : Population} (es : List (Event p)) :=
  ∀ i, Event.exposeKey i ∉ es ∧ Event.exposePassword i ∉ es

def Texts (rows : List Row) (raw : Bytes) :=
  ∀ a ∈ rows, ∀ bs, List.IsInfix bs raw → ∀ view part, Reading bs view → List.IsInfix part view →
    (∀ user pwd, a.policy.credentials.login = some (user,pwd) → pwd ≠ "" →
      ¬List.IsInfix (utf8 pwd) part) ∧
    ∀ t ∈ a.policy.texts, ∀ u ∈ ResponseTokens.forms a.policy.forms t,
      u ≠ "" → ¬List.IsInfix (utf8 u) part

variable {n : Nat} {files : List Loaded} {codes : List Nat} {entries : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {messages : List Bytes} {enc : Encoding} {chain : UInt16}
  {m : Layout n} {protect : Users} {strict : Bool} {network : Bytes} {p : Population}
  {s : Ledger.State n} {w v : Store} {steps : List (Step p n)} {ts : List Tagged}
  {bs : List (Batch n)} {ps : List Packet} {rows : List Row} {raw : Bytes}
  {c : Codecs} {secrets : Credentials} {idle : List Nat} {texts : List String}

theorem screened (ok : publish rows = some raw) : Screened rows raw := by
  intro a hit
  have test := (NativeC10Stream.approved.mp (NativeC10WriterStream.accepted.mp ok).1).2 a hit
  simp only [NativeC10Stream.inspect,Bool.and_eq_true] at test
  exact test.1.2

theorem text (ok : Screened rows raw) : Texts rows raw := by
  intro a hit b cut view part read piece
  refine ⟨fun _ _ login nonempty => CodeC10Intervals.password (ok a hit) cut read piece login nonempty,?_⟩
  intro t declared u form nonempty
  have spelling := form
  simp only [ResponseTokens.forms,List.mem_cons,List.not_mem_nil,or_false] at spelling
  exact (CodeC10Intervals.safe (ok a hit) cut).2 t declared u nonempty spelling view part read piece

theorem split {xs ys : List (Event p)} {i : Nat} :
    Uses (xs ++ ys) i ↔ Uses xs i ∨ Uses ys i := by
  simp only [Uses,List.mem_append,exists_or]
  simp only [or_assoc,or_left_comm,or_comm]

theorem concat (xs ys : List (Step p n)) : events (xs ++ ys) = events xs ++ events ys := by
  simp only [events,List.filterMap_append]

theorem keys (history : Linked files codes entries table messages enc chain m protect strict network p
    s w v steps ts bs ps rows) (ok : Screened rows raw) :
    Closed (events steps) ∧ ∀ i, Uses (events steps) i ∨ (∃ a ∈ rows, i ∈ a.policy.idle) →
      Protected p i raw := by
  induction history with
  | nil => simp [Closed,events,Uses]
  | cons recd net released hub rest ih =>
    have head := ok _ List.mem_cons_self
    have next := ih fun a h => ok a (List.mem_cons_of_mem _ h)
    have clear := PrivateCoverage.ready_iff.mp (Bool.and_eq_true_iff.mp head).1
    rw [concat]
    constructor
    · intro i
      have a := clear.1 i
      have b := next.1 i
      simp only [List.mem_append]
      exact ⟨not_or.mpr ⟨a.1,b.1⟩,not_or.mpr ⟨a.2,b.2⟩⟩
    · intro i active
      rcases active with used|⟨a,hit,selected⟩
      · rcases split.mp used with here|later
        · exact fun _ cut => (CodeC10Intervals.safe head cut).1 i (.inl here)
        · exact next.2 i (.inl later)
      · rcases List.mem_cons.mp hit with same|later
        · subst a
          exact fun _ cut => (CodeC10Intervals.safe head cut).1 i (.inr selected)
        · exact next.2 i (.inr ⟨_,later,selected⟩)

theorem secured
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain m protect
      strict network p s w v steps ts bs ps rows)
    (pass : NativeC10History.verify enc s steps c secrets idle texts ps = true)
    (out : publish rows = some raw) :
    NativeC10Funding.Audited compiled registryCodes bundle targetCalls signingBytes enc chain m
      protect strict network p s w v steps ts bs ps c secrets ∧ Published chain bs rows raw ∧
    Closed (events steps) ∧ Texts rows raw ∧
    ∀ i, Uses (events steps) i ∨ (∃ a ∈ rows, i ∈ a.policy.idle) → Protected p i raw := by
  have receipts := writerHistories history pass out
  have allRows := screened out
  have privateKeys := keys history allRows
  exact ⟨receipts.1,receipts.2,privateKeys.1,text allRows,privateKeys.2⟩

theorem exampleSecrets : Protected CoverPayment.users 0 CoverPayment.shown ∧
    Texts [WriterChecks.row] CoverPayment.shown := by
  have allRows := screened WriterChecks.accepted
  refine ⟨?_,text allRows⟩
  intro b hit
  have active : Uses (events WriterChecks.row.run.xs) 0 :=
    .inl ⟨.browser CoverPayment.delivery,List.mem_cons_self⟩
  exact (CodeC10Intervals.safe (allRows _ List.mem_cons_self) hit).1 0 (.inl active)


open CodeC10Privacy (Channel stream)

/-- None selects the joined response. Every native channel and the
response are always included, even if no extra layout is supplied. -/
def output (raw : Bytes) (ps : List Packet) : Option Channel → Bytes
  | none => raw
  | some ch => stream ch ps

def outputs (raw : Bytes) (ps : List Packet) (order : List (Option Channel)) :=
  [raw,stream .publication ps,stream .frame ps,stream .combined ps,order.flatMap (output raw ps)]

def permitted {p : Population} (es : List (Event p)) (c : Codecs) (secrets : Credentials)
    (idle : List Nat) (texts : List String) (rows : List Row) (raw : Bytes) :=
  CodeC10Intervals.check c secrets es idle texts raw &&
    rows.all fun a => CodeC10Intervals.check a.policy.forms a.policy.credentials
      (events a.run.xs) a.policy.idle a.policy.texts raw

def release (enc : Encoding) (s : Ledger.State n) (steps : List (Step p n))
    (c : Codecs) (secrets : Credentials) (idle : List Nat) (texts : List String)
    (ps : List Packet) (rows : List Row) (order : List (Option Channel)) :=
  (publish rows).filter fun bytes =>
    NativeC10History.verify enc s steps c secrets idle texts ps &&
    (outputs bytes ps order).all (permitted (events steps) c secrets idle texts rows)

variable {order : List (Option Channel)} {b : Bytes}

theorem accepted :
    release enc s steps c secrets idle texts ps rows order = some raw ↔
    publish rows = some raw ∧ NativeC10History.verify enc s steps c secrets idle texts ps = true ∧
    ∀ out ∈ outputs raw ps order, CodeC10Intervals.check c secrets (events steps) idle texts out = true ∧
      Screened rows out := by
  simp only [release,Option.filter_eq_some_iff,Bool.and_eq_true,List.all_eq_true,permitted,Screened]

theorem included (ch : Option Channel) : output raw ps ch ∈ outputs raw ps order := by
  cases ch with
  | none => simp [output,outputs]
  | some ch => cases ch <;> simp [output,outputs]

structure Confidential (p : Population) (es : List (Event p)) (c : Codecs) (secrets : Credentials)
    (idle : List Nat) (texts : List String) (rows : List Row) (out : Bytes) : Prop where
  closed : Closed es
  rowTexts : Texts rows out
  complete : PrivateCoverage.Complete c secrets es idle texts
  keys : ∀ i, Uses es i ∨ i ∈ idle ∨ (∃ a ∈ rows, i ∈ a.policy.idle) → Protected p i out
  intervals : ∀ part, List.IsInfix part out → CodeC10Slices.Safe c es idle texts part
  forms : ∀ part, List.IsInfix part out → ∀ view piece, Reading part view → List.IsInfix piece view →
    ∀ word, ClientEcho.Covered c secrets word → ¬ List.IsInfix (utf8 word) piece

theorem confidential
    (history : Linked files codes entries table messages enc chain m protect strict network p
      s w v steps ts bs ps rows)
    (pass : release enc s steps c secrets idle texts ps rows order = some raw)
    (member : b ∈ outputs raw ps order) :
    Confidential p (events steps) c secrets idle texts rows b := by
  obtain ⟨main,localPass⟩ := (accepted.mp pass).2.2 b member
  obtain ⟨closed,localKeys⟩ := keys history localPass
  refine ⟨closed,text localPass,PrivateCoverage.ready_iff.mp (Bool.and_eq_true_iff.mp main).1,?_,
    fun _ hit => CodeC10Intervals.safe main hit,
    fun _ hit _ _ seen frag _ form => CodeC10Intervals.covered main hit seen frag form⟩
  intro i use
  rcases use with active|idleKey|rowKey
  · exact localKeys i (.inl active)
  · exact fun _ cut => (CodeC10Intervals.safe main cut).1 i (.inr idleKey)
  · exact localKeys i (.inr rowKey)

theorem audited
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain m protect
      strict network p s w v steps ts bs ps rows)
    (pass : release enc s steps c secrets idle texts ps rows order = some raw) :
    NativeC10Funding.Audited compiled registryCodes bundle targetCalls signingBytes enc chain m
      protect strict network p s w v steps ts bs ps c secrets ∧ Published chain bs rows raw ∧
    (∀ ch, Confidential p (events steps) c secrets idle texts rows (output raw ps ch)) ∧
    Confidential p (events steps) c secrets idle texts rows (order.flatMap (output raw ps)) := by
  obtain ⟨ok,valid,_⟩ := accepted.mp pass
  obtain ⟨funded,receipts⟩ := writerHistories history valid ok
  exact ⟨funded,receipts,fun ch => confidential history pass (included ch),
    confidential history pass (by simp [outputs])⟩

theorem rejected {piece : Bytes} (bad : b ∈ outputs raw ps order)
    (cut : List.IsInfix piece b)
    (denied : PrivateCoverage.scan c secrets (events steps) idle texts [(true,piece)] = false) :
    release enc s steps c secrets idle texts ps rows order ≠ some raw := by
  intro pass
  exact Bool.false_ne_true ((CodeC10Intervals.denied cut denied).symm.trans
    ((accepted.mp pass).2.2 b bad).1)

theorem withheld {piece : Bytes} (proposed : publish rows = some raw)
    (bad : b ∈ outputs raw ps order) (cut : List.IsInfix piece b)
    (denied : PrivateCoverage.scan c secrets (events steps) idle texts [(true,piece)] = false) :
    release enc s steps c secrets idle texts ps rows order = none := by
  cases eq : release enc s steps c secrets idle texts ps rows order with
  | none => rfl
  | some bytes =>
    cases Option.some.inj (proposed.symm.trans (accepted.mp eq).1)
    exact (rejected bad cut denied eq).elim

open CodeC10IntervalChecks (people codecs token)

def sample (order : List (Option Channel)) :=
  (outputs (utf8 "\\u00") [(.transfer,some (["41"],[]))] order).all
    (permitted (p := people) [] codecs (token "A") [] ["A"] [])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem boundaries :
    sample [] = true ∧ sample [some .publication,none] = true ∧
    sample [none,some .publication] = false ∧ sample [none,some .combined] = false := by
  decide +kernel

open Lean in
run_elab do
  for name in #[`WriterCredentials.boundaries, `WriterCredentials.withheld, `WriterCredentials.audited, `WriterCredentials.rejected, `WriterCredentials.secured, `WriterCredentials.exampleSecrets] do
    unless (← getConstInfo name).isTheorem do throwError "expected a theorem for {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WriterCredentials
