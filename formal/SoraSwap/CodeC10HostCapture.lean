/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10HostPrivacy
import SoraSwap.CodeC10Slices

/-!
Combine ordered register or publication slices with slices of retained
effect and quote encodings. Each encoder must describe the observer's
actual representation. The scan covers the concatenation in observation
order, including matches that cross channels or stop inside escapes.
-/
namespace SoraSwap.CodeC10HostCapture
open CodeC10HostQueue
open CodeC10HostBatch
open CodeC10HostLimits (suffix)
open CodeC10HostPrivacy (SamePublic)
open CodeC10Exposure (Run Checked Literals ops)
open CodeC10HostFrame (Word)
open CodeC10Events (observed)
open CodeC10Privacy (Channel Packet stream)
open CodeC10Slices (captured Safe safeOfScan predicted)
open CodeC10Queue (Catalog Valid)
open CodePublicFrame (Names)
open SigningFiles (Bytes)
open SignerTimeline (Population Event)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open PrivateCoverage (scan)

structure Codec (n : Nat) where
  row : Effect n → Option Bytes
  quote : Nat → Option Bytes

inductive ChannelAt where
  | calls (ch : Channel)
  | queued (index : Nat)
  | price (index : Nat)

structure Slice where
  channel : ChannelAt
  offset : Nat
  count : Nat

variable {n : Nat}

structure Trace (n : Nat) where
  packets : List Packet
  rows : List (Effect n)
  gas : List Nat

def source (enc : Codec n) (tr : Trace n) : ChannelAt → Option Bytes
  | .calls ch => some (stream ch tr.packets)
  | .queued i => tr.rows[i]?.bind enc.row
  | .price i => tr.gas[i]?.bind enc.quote

def take (enc : Codec n) (tr : Trace n) (part : Slice) : Option Bytes := do
  let bytes ← source enc tr part.channel
  guard (part.offset + part.count ≤ bytes.length)
  return (bytes.drop part.offset).take part.count

def select (enc : Codec n) (tr : Trace n) (order : List Slice) :=
  (order.mapM (take enc tr)).map List.flatten

def approve (c : Codecs) (k : Credentials) {p : Population} (es : List (Event p))
    (idle : List Nat) (texts : List String) (enc : Codec n) (tr : Trace n)
    (order : List Slice) (reads : List (Bool × Bytes)) :=
  PrivateCoverage.ready c k es idle texts &&
    CodeC10Prefixes.read c k CodeC10Scan.start reads &&
    decide (select enc tr order = some (captured reads))

variable {enc : Codec n} {tr : Trace n} {order : List Slice} {raw : Bytes} {p : Population}
  {c : Codecs} {k : Credentials} {es : List (Event p)} {idle : List Nat} {texts : List String}
  {reads : List (Bool × Bytes)}

theorem approval :
    approve c k es idle texts enc tr order reads = true ↔
      select enc tr order = some (captured reads) ∧ (∀ r ∈ reads, r.1 = true) ∧
      ∀ bs, List.IsPrefix bs (captured reads) → scan c k es idle texts [(true,bs)] = true := by
  simp only [approve,Bool.and_eq_true,PrivateCoverage.ready_iff,CodeC10Prefixes.accepted,
    CodeC10Prefixes.all_iff,PrivateCoverage.scan_iff,captured]
  constructor
  · rintro ⟨⟨complete,ok,safe⟩,hit⟩
    exact ⟨of_decide_eq_true hit,ok,fun bs cut => ⟨complete,safe bs cut⟩⟩
  · rintro ⟨hit,ok,safe⟩
    exact ⟨⟨(safe [] ⟨_,rfl⟩).1,ok,fun bs cut => (safe bs cut).2⟩,decide_eq_true hit⟩

theorem append (enc : Codec n) (tr : Trace n) (xs ys : List Slice) :
    select enc tr (xs ++ ys) = (do
      let l ← select enc tr xs
      let r ← select enc tr ys
      return l ++ r) := by
  simp only [select,List.mapM_append]
  cases xs.mapM (take enc tr) <;> cases ys.mapM (take enc tr) <;> simp [List.flatten_append]

theorem lengths (hit : select enc tr order = some raw) :
    raw.length = (order.map Slice.count).sum ∧
      ∀ a ∈ order, ∃ bytes, source enc tr a.channel = some bytes ∧
        a.offset + a.count ≤ bytes.length := by
  induction order generalizing raw with
  | nil => simp [select] at hit; simp [← hit]
  | cons a rest ih =>
    rw [← List.singleton_append,append] at hit
    obtain ⟨x,one,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨y,tail,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    obtain ⟨size,valid⟩ := ih tail
    cases h : source enc tr a.channel with
    | none => simp [select,List.mapM_cons,take,h] at one
    | some bytes =>
      simp [select,List.mapM_cons,take,h,guard] at one
      split at one
      case isFalse => contradiction
      simp at one
      rename_i bound
      subst x
      constructor
      · simp [size,List.length_take,List.length_drop,Nat.min_eq_left (by omega :
          a.count ≤ bytes.length - a.offset)]
      · intro b mem
        rcases List.mem_cons.mp mem with rfl | old
        · exact ⟨bytes,h,bound⟩
        · exact valid b old

variable {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {r u : Run n Word} {names : Names n} {lit : Literals}
  {s : State n} {xs ys : List (Input n)} {fees : Pricing n} {query : Option Catalog}

def actual (query : Option Catalog) (fees : Pricing n) (s : State n) (xs : List (Input n)) :=
  (run query fees s xs).map fun (t,gs) =>
    Trace.mk ((xs.map Input.event).map observed) (suffix s t) gs

def preview (query : Option Catalog) (fees : Pricing n) (s : State n)
    (names : Names n) (lit : Literals) (r : Run n Word) (tags : List Stamp) :=
  let rows := CodeC10HostPrivacy.describe tags (ops r) (CodeC10Exposure.domains r.calls)
  (stage query fees s rows).map fun (_,gs) => Trace.mk (predicted names lit r) rows gs

theorem predict (ok : CodeC10Coverage.Verified files bundle table)
    (h : Checked files bundle names lit r) (events : xs.map Input.event = r.calls)
    (ready : prepared r.d.resolve xs) (valid : Valid change s.queued) :
    actual query fees s xs = preview query fees s names lit r (CodeC10HostPrivacy.stamps xs) := by
  obtain ⟨eq,_,post⟩ := CodeC10HostAudit.refinement ok query fees h events ready valid
  have rows := (CodeC10HostPrivacy.representation (CodeC10HostAudit.recording ok h events)).2.2
  rw [events] at rows
  simp only [actual,preview,predicted,CodeC10Exposure.predict ok h,events,rows,← eq]
  cases sent : run query fees s xs with
  | none => rfl
  | some result =>
    obtain ⟨t,gs⟩ := result
    simp only [Option.map_some,suffix,(post t gs sent).2.1,List.drop_left]

theorem independent (ok : CodeC10Coverage.Verified files bundle table)
    (a : Checked files bundle names lit r) (b : Checked files bundle names lit u)
    (left : xs.map Input.event = r.calls) (right : ys.map Input.event = u.calls)
    (l : prepared r.d.resolve xs) (h : prepared u.d.resolve ys)
    (sv : Valid change s.queued) (fixed : SamePublic r u xs ys) :
    actual query fees s xs = actual query fees s ys := by
  rw [predict ok a left l sv,predict ok b right h sv]
  simp only [preview,predicted,fixed.1,fixed.2.1,fixed.2.2]

theorem protectedReads (ok : CodeC10Coverage.Verified files bundle table)
    (h : Checked files bundle names lit r) (events : xs.map Input.event = r.calls)
    (ready : prepared r.d.resolve xs) (valid : Valid change s.queued)
    (plan : preview query fees s names lit r (CodeC10HostPrivacy.stamps xs) = some tr)
    (approved : approve c k (MultiSigner.events r.xs) idle texts enc tr order reads = true) :
    actual query fees s xs = some tr ∧ select enc tr order = some (captured reads) ∧
      (∀ piece ∈ reads, piece.1 = true) ∧
      (captured reads).length = (order.map Slice.count).sum ∧
      (∀ a ∈ order, ∃ bytes, source enc tr a.channel = some bytes ∧
        a.offset + a.count ≤ bytes.length) ∧
      ∀ bs, List.IsPrefix bs (captured reads) →
        Safe c (MultiSigner.events r.xs) idle texts bs := by
  obtain ⟨hit,complete,all⟩ := approval.mp approved
  exact ⟨(predict ok h events ready valid).trans plan,hit,complete,
    (lengths hit).1,(lengths hit).2,fun bs cut => safeOfScan (all bs cut)⟩

end SoraSwap.CodeC10HostCapture
