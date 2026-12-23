/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Exposure
import SoraSwap.CodeC10Prefixes

/-!
An observer may concatenate byte ranges from different asset channels.
Bind a successful read to those exact ranges, including their order.
The scanner keeps a single cursor across all boundaries. Out-of-range
selections, short reads and failed reads cannot authorize a release.
-/
namespace SoraSwap.CodeC10Slices
open CodeC10Privacy (Packet Channel stream)
open CodeC10Exposure (Run Checked Literals domains ops rebuild)
open CodeC10Events (observed)
open CodePublicFrame (Names)
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open CodeC10Prefixes (read accepted all_iff)
open CodeC10Scan (start)
open ClientEcho (Credentials Covered utf8)
open ResponseTokens (Codecs)
open SigningFiles (Bytes)
open SignerTimeline (Population Event)
open PrivateCoverage (Complete scan scan_iff)
open CurlRelease (Reading)

structure Slice where
  channel : Channel
  offset : Nat
  count : Nat

def take (packets : List Packet) (part : Slice) : Option Bytes := do
  let bs := stream part.channel packets
  guard (part.offset + part.count ≤ bs.length)
  return (bs.drop part.offset).take part.count

def select (packets : List Packet) (order : List Slice) : Option Bytes :=
  (order.mapM (take packets)).map List.flatten

def captured (reads : List (Bool × Bytes)) := (reads.map Prod.snd).flatten

def approve (c : Codecs) (k : Credentials) {p : Population} (es : List (Event p))
    (idle : List Nat) (texts : List String) (packets : List Packet)
    (order : List Slice) (reads : List (Bool × Bytes)) :=
  PrivateCoverage.ready c k es idle texts &&
    read c k start reads && decide (select packets order = some (captured reads))

variable {p : Population} {c : Codecs} {k : Credentials} {es : List (Event p)}
  {idle : List Nat} {texts : List String} {packets : List Packet} {order : List Slice}
  {reads more : List (Bool × Bytes)} {raw : Bytes}

theorem append (packets : List Packet) (xs ys : List Slice) :
    select packets (xs ++ ys) = (do
      let l ← select packets xs
      let r ← select packets ys
      return l ++ r) := by
  simp only [select,List.mapM_append]
  cases xs.mapM (take packets) <;> cases ys.mapM (take packets) <;> simp [List.flatten_append]

theorem lengths (hit : select packets order = some raw) :
    raw.length = (order.map Slice.count).sum ∧
      ∀ a ∈ order, a.offset + a.count ≤ (stream a.channel packets).length := by
  induction order generalizing raw with
  | nil => simp [select] at hit; simp [← hit]
  | cons a rest ih =>
    rw [← List.singleton_append,append] at hit
    obtain ⟨x,one,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨y,tail,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    obtain ⟨size,valid⟩ := ih tail
    simp [select,List.mapM_cons,take,guard] at one
    split at one
    case isFalse => contradiction
    simp at one
    rename_i bound
    subst x
    simp [size,List.length_take,List.length_drop,bound,Nat.min_eq_left (by omega :
      a.count ≤ (stream a.channel packets).length - a.offset)]
    exact valid

theorem approval :
    approve c k es idle texts packets order reads = true ↔
      select packets order = some (captured reads) ∧
      (∀ r ∈ reads, r.1 = true) ∧
      ∀ prefixBytes, List.IsPrefix prefixBytes (captured reads) →
        scan c k es idle texts [(true,prefixBytes)] = true := by
  simp only [approve,Bool.and_eq_true,PrivateCoverage.ready_iff,accepted,all_iff,
    scan_iff,captured]
  constructor
  · rintro ⟨⟨complete,ok,safe⟩,hit⟩
    exact ⟨of_decide_eq_true hit,ok,fun bs cut => ⟨complete,safe bs cut⟩⟩
  · rintro ⟨hit,ok,safe⟩
    exact ⟨⟨(safe [] ⟨_,rfl⟩).1,ok,fun bs cut => (safe bs cut).2⟩,decide_eq_true hit⟩

theorem partition (same : captured reads = captured more)
    (left : ∀ f ∈ reads, f.1 = true) (right : ∀ f ∈ more, f.1 = true) :
    approve c k es idle texts packets order reads = true ↔
      approve c k es idle texts packets order more = true := by
  rw [approval,approval,same]
  exact ⟨fun h => ⟨h.1,right,h.2.2⟩,fun h => ⟨h.1,left,h.2.2⟩⟩

def Safe (c : Codecs) {p : Population} (es : List (Event p)) (idle : List Nat)
    (texts : List String) (raw : Bytes) : Prop :=
  (∀ i, CredentialBinding.Uses es i ∨ i ∈ idle →
    PrivateCoverage.Protected (p.secret i) raw ∧
    ∀ view part, Reading raw view → List.IsInfix part view →
      ∀ word, SignerSpelling.Spelling (p.secret i) word → ¬ List.IsInfix word part) ∧
  ∀ t ∈ texts, ∀ u, u ≠ "" →
    (u = t ∨ u = c.jsonEscape t ∨ u = c.urlQuote t ∨ u = c.base64 t) →
    ∀ view part, Reading raw view → List.IsInfix part view → ¬ List.IsInfix (utf8 u) part

theorem safeOfScan (scanned : scan c k es idle texts [(true,raw)] = true) :
    Safe c es idle texts raw := by
  constructor
  · intro i use
    have text : PrivateRecordPrivacy.TextSafe (p.secret i) raw := by
      simpa using PrivateCoverage.signer_text scanned use
    exact ⟨by simpa using PrivateCoverage.signer scanned use,fun _ _ reading fragment =>
      SignerSpelling.excludes_iff.mp
        (SignerSpelling.substream (SignerSpelling.reading text reading) fragment)⟩
  · intro t mem u nonempty form view part reading frag found
    have forbid : ¬ List.IsInfix (utf8 u) raw ∧
        ¬ List.IsInfix (utf8 u) (OutputEscapes.decode raw) := by
      simpa using PrivateCoverage.sensitive scanned mem nonempty form
    have leak := found.trans frag
    cases reading with
    | literal => exact forbid.1 leak
    | decoded => exact forbid.2 leak
    | quoted wire enc => exact forbid.2 (leak.trans (OutputEscapes.quoted enc _ wire))

theorem protectedPrefix (approvalOK : approve c k es idle texts packets order reads = true)
    (cut : List.IsPrefix raw (captured reads)) : Safe c es idle texts raw := by
  exact safeOfScan ((approval.mp approvalOK).2.2 _ cut)

theorem earlier (ok : approve c k es idle texts packets order reads = true)
    {early : List Slice} (before : List.IsPrefix early order) :
    ∃ bs, select packets early = some bs ∧ List.IsPrefix bs (captured reads) ∧
      approve c k es idle texts packets early [(true,bs)] = true := by
  obtain ⟨rest,rfl⟩ := before
  obtain ⟨joined,_,allCuts⟩ := approval.mp ok
  rw [append] at joined
  obtain ⟨bs,first,tail⟩ := Option.bind_eq_some_iff.mp joined
  obtain ⟨more,_,eq⟩ := Option.bind_eq_some_iff.mp tail
  have cut : List.IsPrefix bs (captured reads) := ⟨more,Option.some.inj eq⟩
  exact ⟨bs,first,cut,approval.mpr ⟨by simpa [captured] using first,by simp,
    fun raw h => allCuts raw ((show List.IsPrefix raw bs by simpa [captured] using h).trans cut)⟩⟩

variable {n : Nat} {α β : Type} {files : List Loaded} {bundle : List AssetAccess.Entry}
  {table : Table} {names : Names n} {lit : Literals} {r : Run n α} {s : Run n β}

def predicted (names : Names n) (lit : Literals) (r : Run n α) :=
  CodeC10Privacy.projected names (ops r)
    (rebuild lit ((ops r).map fun o => AssetTrace.kind o.action) (domains r.calls))

theorem disclosure (ok : CodeC10Coverage.Verified files bundle table)
    (run : Checked files bundle names lit r)
    (checked : approve c k (MultiSigner.events r.xs) idle texts (predicted names lit r)
      order reads = true) :
    select (r.calls.map observed) order = some (captured reads) ∧
    (captured reads).length = (order.map Slice.count).sum ∧
    (∀ a ∈ order, a.offset + a.count ≤ (stream a.channel (r.calls.map observed)).length) ∧
    ∀ raw, List.IsPrefix raw (captured reads) →
      Safe c (MultiSigner.events r.xs) idle texts raw := by
  rw [predicted,CodeC10Exposure.predict ok run] at checked
  have eq := (approval.mp checked).1
  exact ⟨eq,(lengths eq).1,(lengths eq).2,fun _ cut => protectedPrefix checked cut⟩

/-- Public data determine which byte ranges exist and what they contain.
Two independent credential policies can authorize different releases. -/
theorem independent (ok : CodeC10Coverage.Verified files bundle table)
    (left : Checked files bundle names lit r) (right : Checked files bundle names lit s)
    (same : ops r = ops s) (registration : domains r.calls = domains s.calls) (order : List Slice) :
    select (r.calls.map observed) order = select (s.calls.map observed) order := by
  rw [← CodeC10Exposure.predict ok left,← CodeC10Exposure.predict ok right,same,registration]

end SoraSwap.CodeC10Slices
