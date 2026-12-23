/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xCaller
import SoraSwap.CodeC10Prefixes

/-!
Compute an offline disclosure check from the ordered hub plans. If the
check passes, every prefix of each corresponding C10 channel is protected,
including a partial visit log and a byte cut inside a field or escape.
-/
namespace SoraSwap.CodeC10N3xDisclosure
open CodeC10N3xTrace (Choices Writes Run entry)
open CodeC10N3xExecution (Verified readback Normal Observed)
open CodeC10N3xGuards (Decision)
open CodeC10N3xBatch (Site Visit expectedPair extra)
open CodeC10Policy (Loaded)
open CodeC10Image (text)
open CodePublicFrame (Names render)
open CodeC10Privacy (Channel Packet chunks stream)
open N3xExecution.Projection
open SigningFiles (Bytes)
open SignerTimeline (Population Event)
open ClientEcho (Credentials utf8)
open ResponseTokens (Codecs)

variable {n : Nat} {x : Loaded} {c : Config n} {book : Book} {ctx : Context n}
  {input : Input n} {choose : Choices} {log : Writes} {plan : Plan n} {s : CodeFlow.State}
  {α : Type} {values : Site → Visit α} {names : Names n} {scope : String}

abbrev Pair := CodePublicFrame.Packet × CodePublicFrame.Packet

/-- A missing packet, opcode disagreement or absent observation rejects
the whole conversion. -/
def combine : Option Pair → Option Packet
  | some ((a,some pubs),(b,some args)) => if a = b then some (a,some (pubs,args)) else none
  | _ => none

def capture (x : Loaded) (values : Site → Visit α) (log : Writes) :=
  (log.map (readback x values)).mapM combine

def packet (names : Names n) (scope : String) (op : Ledger.Op n) : Packet :=
  let r := render names op (extra scope op)
  (r.1,r.2.map fun args => (args,args))

theorem pack (ops : List (Ledger.Op n)) :
    (ops.map (expectedPair names scope)).mapM combine = some (ops.map (packet names scope)) := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    rw [List.map_cons,List.mapM_cons,ih]
    simp [combine,expectedPair,render,packet]

theorem whole (ok : Verified x) (d : Decision x c book input choose)
    (prep : prepare c ctx book input = some plan)
    (path : Normal x input choose log)
    (hit : Observed x names c ctx book input scope log values) :
    capture x values log = some (plan.ops.map (packet names scope)) := by
  rw [capture,(CodeC10N3xExecution.delivered ok d prep path hit).2,pack]

theorem partialCapture (ok : Verified x) (d : Decision x c book input choose)
    (prep : prepare c ctx book input = some plan)
    (path : Run (text x.file) choose (entry input) s log)
    (hit : Observed x names c ctx book input scope log values) :
    ∃ ps, capture x values log = some ps ∧ List.IsPrefix ps (plan.ops.map (packet names scope)) := by
  rw [capture,(CodeC10N3xExecution.prefixPackets ok d prep path hit).2,pack]
  exact ⟨_,rfl,(List.take_prefix _ _).map _⟩

theorem append (ch : Channel) (ps qs : List Packet) :
    stream ch (ps ++ qs) = stream ch ps ++ stream ch qs := by
  simp [stream,chunks]

theorem earlier {ps qs : List Packet} (h : List.IsPrefix ps qs) (ch : Channel) :
    List.IsPrefix (stream ch ps) (stream ch qs) := by
  obtain ⟨more,rfl⟩ := h
  exact ⟨stream ch more,(append _ _ _).symm⟩

/-- Ordered disclosure history. Each completed invocation emits its
entire log. A final partial invocation can end at any stack depth.
The unused suffix permits approval ahead of an interrupted run. -/
inductive History (x : Loaded) : List Packet → List (Option Pair) → Prop where
  | done (ps : List Packet) : History x ps []
  | stop {n : Nat} {α : Type} {c : Config n} {book ctx input plan names scope choose s log}
      {values : Site → Visit α} (later : List Packet) :
      Decision x c book input choose → prepare c ctx book input = some plan →
      Run (text x.file) choose (entry input) s log →
      Observed x names c ctx book input scope log values →
      History x (plan.ops.map (packet names scope) ++ later) (log.map (readback x values))
  | more {n : Nat} {α : Type} {c : Config n} {book ctx input plan names scope choose log}
      {values : Site → Visit α} {later rest} :
      Decision x c book input choose → prepare c ctx book input = some plan →
      Normal x input choose log → Observed x names c ctx book input scope log values →
      History x later rest →
      History x (plan.ops.map (packet names scope) ++ later) (log.map (readback x values) ++ rest)

variable {ps : List Packet} {records : List (Option Pair)}

theorem collected (ok : Verified x) (runs : History x ps records) :
    ∃ qs, records.mapM combine = some qs ∧ List.IsPrefix qs ps := by
  induction runs with
  | done => exact ⟨[],rfl,List.nil_prefix⟩
  | stop later d prep path hit =>
    obtain ⟨qs,eq,h⟩ := partialCapture ok d prep path hit
    exact ⟨qs,eq,h.trans (List.prefix_append _ _)⟩
  | more d prep path hit _ ih =>
    have eq := whole ok d prep path hit
    unfold capture at eq
    obtain ⟨qs,got,tail,h⟩ := ih
    rw [List.mapM_append,eq,got]
    exact ⟨_,rfl,tail,by rw [List.append_assoc,h]⟩

def approve (codec : Codecs) (keys : Credentials) {p : Population} (es : List (Event p))
    (idle : List Nat) (texts : List String) (ps : List Packet) :=
  CodeC10Prefixes.approve codec keys es idle texts (fun ch => chunks ch ps)

variable {codec : Codecs} {keys : Credentials} {p : Population} {es : List (Event p)}
  {idle : List Nat} {texts : List String} {raw : Bytes}

def Safe (codec : Codecs) {p : Population} (es : List (Event p))
    (idle : List Nat) (texts : List String) (raw : Bytes) : Prop :=
  (∀ i, CredentialBinding.Uses es i ∨ i ∈ idle →
    PrivateCoverage.Protected (p.secret i) raw ∧
    ∀ view part, CurlRelease.Reading raw view → List.IsInfix part view →
      ∀ word, SignerSpelling.Spelling (p.secret i) word → ¬ List.IsInfix word part) ∧
  ∀ t ∈ texts, ∀ u, u ≠ "" →
    (u = t ∨ u = codec.jsonEscape t ∨ u = codec.urlQuote t ∨ u = codec.base64 t) →
    ¬ List.IsInfix (utf8 u) raw ∧ ¬ List.IsInfix (utf8 u) (OutputEscapes.decode raw)

theorem protectedPrefix (approval : approve codec keys es idle texts ps = true)
    (ch : Channel) (cut : List.IsPrefix raw (stream ch ps)) : Safe codec es idle texts raw := by
  obtain ⟨base,prefixes⟩ := CodeC10Prefixes.approval.mp approval
  obtain ⟨_,complete,_⟩ := (CodeC10Readback.approval _).mp base
  have scan : PrivateCoverage.scan codec keys es idle texts [(true,raw)] = true :=
    PrivateCoverage.scan_iff.mpr ⟨complete,prefixes ch raw cut⟩
  constructor
  · intro i use
    have text : PrivateRecordPrivacy.TextSafe (p.secret i) raw := by
      simpa using PrivateCoverage.signer_text scan use
    exact ⟨by simpa using PrivateCoverage.signer scan use,fun _ _ reading fragment =>
      SignerSpelling.excludes_iff.mp
        (SignerSpelling.substream (SignerSpelling.reading text reading) fragment)⟩
  · intro t mem u nonempty form
    simpa using PrivateCoverage.sensitive scan mem nonempty form

theorem disclosure (ok : Verified x) (runs : History x ps records)
    (approval : approve codec keys es idle texts ps = true) :
    ∃ qs, records.mapM combine = some qs ∧
      ∀ ch b, List.IsPrefix b (stream ch qs) → Safe codec es idle texts b := by
  obtain ⟨qs,eq,pref⟩ := collected ok runs
  exact ⟨qs,eq,fun ch _ cut => protectedPrefix approval ch (cut.trans (earlier pref ch))⟩

variable {l m : Ledger.State n} {sc : Nat → Option Nat} {scratch : CodeQuoteEval.Table} {depth : Nat}

open CodeC10N3xCaller (Certified select choice writes Compared Shared)

/-- From a successful modeled settlement and an approved plan, obtain
the ledger commit, a single symbolic caller history, the resulting
packets and protection for all three channels. -/
theorem settlement (ok : Certified x) (live : CodeC10N3xGuards.trading input)
    (precision : CodeQuoteEval.Scales c sc)
    (ran : CodeC10N3xBatch.settle x.file c ctx book l sc scratch depth input = some (plan,m))
    (approval : approve codec keys es idle texts (plan.ops.map (packet names scope)) = true) :
    let r := select c book input
    let out := writes x.file r
    Ledger.run ctx.auth l plan.ops = some m ∧ Compared x c book input r ∧
      Normal x input (choice r) out ∧ out.Nodup ∧
      ∃ v : Site → Visit CodeSelection.Expr, ∃ qs,
        Shared x r v ∧ Observed x names c ctx book input scope out v ∧
        capture x v out = some qs ∧ qs = plan.ops.map (packet names scope) ∧
        ∀ ch b, List.IsPrefix b (stream ch qs) → Safe codec es idle texts b := by
  intro r out
  rw [CodeC10N3xBatch.agrees ok.ready precision] at ran
  obtain ⟨prep,posted⟩ := N3xExecution.executed.mp ran
  obtain ⟨cmp,path,_,once,v,shared,hit,_⟩ := CodeC10N3xCaller.together ok live prep names scope
  exact ⟨posted,cmp,path,once,v,_,shared,hit,whole ok.toVerified cmp.decision prep path hit,
    rfl,fun ch _ cut => protectedPrefix approval ch cut⟩

end SoraSwap.CodeC10N3xDisclosure
