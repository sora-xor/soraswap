/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Release
import SoraSwap.CodeC10HostCuts

/-!
Extend the observer with the native transaction result. A missing result
means translation failed. An error is visible but has no committed events.
The observer may interleave slices from all channels in any order.
-/
namespace SoraSwap.NativeC10Privacy
open NativeC10Routing (Domains)
open NativeC10Transaction (settle Record)
open NativeScale (Layout)
open NativeProgram (Store)
open CodeC10HostQueue (Input State Pricing change Stamp)
open CodeC10HostBatch (run prepared)
open CodeC10HostLimits (suffix)
open CodeC10HostPrivacy (SamePublic stamps)
open CodeC10HostCapture (Trace)
open CodeC10Exposure (Run Checked Literals)
open CodeC10HostFrame (Word)
open CodeC10Events (observed)
open CodeC10Queue (Catalog Valid)
open CodePublicFrame (Names)
open CodeC10Slices (captured Safe safeOfScan)
open SigningFiles (Bytes)
open SignerTimeline (Population Event)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open PrivateCoverage (scan)

structure View (n : Nat) where
  host : Trace n
  outcome : Option Record

structure Codec (n : Nat) where
  host : CodeC10HostCapture.Codec n
  event : Iroha.LedgerEvent → Option Bytes
  status : Option Iroha.Err → Option Bytes

inductive ChannelAt where
  | host (ch : CodeC10HostCapture.ChannelAt)
  | event (index : Nat)
  | status

structure Slice where
  channel : ChannelAt
  offset : Nat
  count : Nat

variable {n : Nat}

def attach (m : Layout n) (d : Domains) (w : Store) (host : Trace n) : View n :=
  ⟨host,(settle m d w host.rows).map Prod.snd⟩

def source (enc : Codec n) (tr : View n) : ChannelAt → Option Bytes
  | .host ch => CodeC10HostCapture.source enc.host tr.host ch
  | .event i => tr.outcome.bind fun o => o.events[i]?.bind enc.event
  | .status => tr.outcome.bind fun o => enc.status o.error

def take (enc : Codec n) (tr : View n) (part : Slice) : Option Bytes := do
  let bytes ← source enc tr part.channel
  guard (part.offset + part.count ≤ bytes.length)
  return (bytes.drop part.offset).take part.count

def select (enc : Codec n) (tr : View n) (order : List Slice) :=
  (order.mapM (take enc tr)).map List.flatten

def approve (c : Codecs) (k : Credentials) {p : Population} (es : List (Event p))
    (idle : List Nat) (texts : List String) (enc : Codec n) (tr : View n)
    (order : List Slice) (reads : List (Bool × Bytes)) :=
  PrivateCoverage.ready c k es idle texts &&
    CodeC10Prefixes.read c k CodeC10Scan.start reads &&
    decide (select enc tr order = some (captured reads))

variable {enc : Codec n} {tr : View n} {order : List Slice} {raw : Bytes} {p : Population}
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

theorem append (enc : Codec n) (tr : View n) (xs ys : List Slice) :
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

def observe (m : Layout n) (d : Domains) (w : Store) (query : Option Catalog)
    (fees : Pricing n) (s : State n) (xs : List (Input n)) :=
  (CodeC10HostCapture.actual query fees s xs).map (attach m d w)

def preview (m : Layout n) (d : Domains) (w : Store) (query : Option Catalog)
    (fees : Pricing n) (s : State n) (names : Names n) (lit : Literals)
    (r : Run n Word) (tags : List Stamp) :=
  (CodeC10HostCapture.preview query fees s names lit r tags).map (attach m d w)

variable {m : Layout n} {d : Domains} {w v : Store} {files : List CodeC10Policy.Loaded}
  {bundle : List AssetAccess.Entry} {table : CodeC10Dispatch.Table} {r u : Run n Word}
  {names : Names n} {lit : Literals} {s t : State n} {xs ys : List (Input n)}
  {fees : Pricing n} {query : Option Catalog} {gs : List Nat}

theorem predict (ok : CodeC10Coverage.Verified files bundle table)
    (h : Checked files bundle names lit r) (events : xs.map Input.event = r.calls)
    (ready : prepared r.d.resolve xs) (valid : Valid change s.queued) :
    observe m d w query fees s xs = preview m d w query fees s names lit r (stamps xs) := by
  rw [observe,preview,CodeC10HostCapture.predict ok h events ready valid]

theorem independent (ok : CodeC10Coverage.Verified files bundle table)
    (a : Checked files bundle names lit r) (b : Checked files bundle names lit u)
    (left : xs.map Input.event = r.calls) (right : ys.map Input.event = u.calls)
    (l : prepared r.d.resolve xs) (h : prepared u.d.resolve ys)
    (sv : Valid change s.queued) (fixed : SamePublic r u xs ys) (i : Nat) :
    observe m d w query fees s (xs.take i) = observe m d w query fees s (ys.take i) := by
  rw [observe,observe,(CodeC10HostCuts.independent ok a b left right l h sv fixed i).2.1]

theorem rejected {cs : List NativeProgram.Call} {err : Iroha.Err}
    (sent : run query fees s xs = some (t,gs))
    (input : NativeC10Handlers.calls m d (suffix s t) = some cs)
    (fail : NativeProgram.run w cs = .error err) :
    observe m d w query fees s xs =
      some ⟨⟨(xs.map Input.event).map observed,suffix s t,gs⟩,some ⟨some err,[]⟩⟩ := by
  simp [observe,CodeC10HostCapture.actual,sent,attach,(NativeC10Transaction.rejected input fail).1]

theorem accepted {cs : List NativeProgram.Call} {rs : List NativeDirect.Row}
    (sent : run query fees s xs = some (t,gs))
    (h : NativeC10Handlers.Handled m d w (suffix s t) cs rs v) :
    observe m d w query fees s xs =
      some ⟨⟨(xs.map Input.event).map observed,suffix s t,gs⟩,
        some ⟨none,NativeEffects.trace (NativeDirect.segments rs)⟩⟩ := by
  simp [observe,CodeC10HostCapture.actual,sent,attach,NativeC10Transaction.settled h]

theorem protectedReads (ok : CodeC10Coverage.Verified files bundle table)
    (h : Checked files bundle names lit r) (events : xs.map Input.event = r.calls)
    (ready : prepared r.d.resolve xs) (valid : Valid change s.queued)
    (plan : preview m d w query fees s names lit r (CodeC10HostPrivacy.stamps xs) = some tr)
    (approved : approve c k (MultiSigner.events r.xs) idle texts enc tr order reads = true) :
    observe m d w query fees s xs = some tr ∧ select enc tr order = some (captured reads) ∧
      (∀ piece ∈ reads, piece.1 = true) ∧
      (captured reads).length = (order.map Slice.count).sum ∧
      (∀ a ∈ order, ∃ bytes, source enc tr a.channel = some bytes ∧
        a.offset + a.count ≤ bytes.length) ∧
      ∀ bs, List.IsPrefix bs (captured reads) →
        Safe c (MultiSigner.events r.xs) idle texts bs := by
  obtain ⟨hit,complete,all⟩ := approval.mp approved
  exact ⟨(predict ok h events ready valid).trans plan,hit,complete,
    (lengths hit).1,(lengths hit).2,fun bs cut => safeOfScan (all bs cut)⟩

end SoraSwap.NativeC10Privacy
