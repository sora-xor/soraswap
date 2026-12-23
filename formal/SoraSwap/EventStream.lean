/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ResponseTokens
import SoraSwap.FieldNames
import SoraSwap.LineDecoding

/-!
Trader event stream proxy. The observer sees the bytes written for one
event stream. URL parsing, UTF-8, the JSON/URL/Base64 codecs, line reads,
ordered writes and upstream selection are trusted. Each actual read is
bounded. The raw check permits arbitrary splits. The relay treats a read
without a final physical LF as terminal, even on malformed input.
A read error ends the stream. A failed write may expose a prefix.
-/
namespace SoraSwap.EventStream

open ResponseTokens

namespace Projection

abbrev Bytes := List UInt8

def utf8 (s : String) : Bytes := s.toUTF8.data.toList

def secrets (c : Codecs) (auth : Auth) :=
  (tokens c auth [] .empty).map utf8

def width (ts : List Bytes) := (ts.map List.length).max?.getD 0

def suffix (n : Nat) (seen : Bytes) := seen.drop (seen.length - n)

def checked (ts : List Bytes) (tail line : Bytes) : Option Bytes :=
  let window := tail ++ line
  if ts.any (fun t => decide (List.IsInfix t window)) then none
  else some (suffix (width ts) window)

def lineLimit : Nat := 1048576

def emit (ts : List Bytes) (tail : Bytes) : List Bytes → Bytes
  | [] => []
  | line :: more =>
    if line.length > lineLimit || line.isEmpty then []
    else match checked ts tail line with
      | none => []
      | some next => line ++ emit ts next more

def relay (ts : List Bytes) (tail plain : Bytes) : List Bytes → Bytes
  | [] => []
  | line :: more =>
    if line.length > lineLimit || line.isEmpty then []
    else match checked ts tail line, checked ts plain (OutputEscapes.decode line) with
      | some next, some decoded =>
        line ++ if line.getLast? = some 10 then relay ts next decoded more else []
      | _, _ => []

open Privacy.Source

def paths := ["/v1/events/sse", "/v1/contracts/events/sse"]

structure Endpoint where
  valid : Bool
  scheme : String
  origin : String

structure Route where
  path : String
  deployment : Endpoint
  target : Endpoint
  signer : Option Endpoint

def authorized (r : Route) (auth : Auth) :=
  paths.contains r.path && r.deployment.valid && r.target.valid &&
  !denyScheme auth.isSome r.deployment.scheme && !denyScheme auth.isSome r.target.scheme &&
  !denyOrigin r.target.origin r.deployment.origin &&
  match auth with
  | none => true
  | some _ => match r.signer with
    | none => false
    | some s => s.valid && !denyScheme true s.scheme && !denyOrigin s.origin r.deployment.origin

def outgoing (c : Codecs) (r : Route) (auth : Auth) :=
  if authorized r auth then
    let header := auth.map (fun p => "Basic " ++ c.base64 (p.1 ++ ":" ++ p.2))
    [(r.target.origin, r.path, header)]
  else []

abbrev Params := String → Option (List String)

def textKeys := ["authority", "contract_address", "cursor", "module"]
def queryKeys := textKeys ++ ["limit", "from", "offset"]

def field (parse : String → Option Int) (key raw : String) : Option String :=
  if key ∈ textKeys then
    if raw = "" then none else some (String.ofList (raw.toList.take 256))
  else
    let (lo, hi, fallback) := if key = "limit" then ((1 : Int), 500, 500) else (0, 10000, 0)
    let parsed := if raw = "" then fallback else (parse raw).getD fallback
    some (toString (max lo (min hi parsed)))

def query (parse : String → Option Int) (params : Params) :=
  (queryKeys.map fun k =>
    ((params k).map List.head?).bind (fun first =>
      (field parse k (first.getD "")).map (fun value => (k, value)))).filterMap id

def requests (c : Codecs) (r : Route) (auth : Auth)
    (parse : String → Option Int) (params : Params) :=
  (outgoing c r auth).map fun req => (req, query parse params)

inductive OpenResult where
  | error (detail : String)
  | stream (chunks : List Bytes)

inductive Reply where
  | badGateway (message : String)
  | stream (body : Bytes)

def failure := Reply.badGateway "SSE upstream unavailable"

def expose (c : Codecs) (r : Route) (auth : Auth) (result : OpenResult) : Reply :=
  if authorized r auth then
    match result with
    | .error _ => failure
    | .stream chunks => .stream (relay (secrets c auth) [] [] chunks)
  else failure

end Projection
open Projection

variable {ts : List Bytes} {n : Nat} {t seen line next : Bytes} {chunks : List Bytes}

def Clean (ts : List Bytes) (body : Bytes) := ∀ t ∈ ts, ¬ List.IsInfix t body

theorem width_ge (h : t ∈ ts) : t.length ≤ width ts := by
  have mem : t.length ∈ ts.map List.length := List.mem_map.mpr ⟨t, h, rfl⟩
  unfold width
  cases eq : (ts.map List.length).max? with
  | none => rw [List.max?_eq_none_iff.mp eq] at mem; simp at mem
  | some k => exact (List.max?_eq_some_iff.mp eq).2 _ mem

theorem suffix_length (n : Nat) (seen : Bytes) :
    (suffix n seen).length = min n seen.length := by
  simp only [suffix, List.length_drop]
  omega

theorem suffix_append (n : Nat) (seen line : Bytes) :
    suffix n (suffix n seen ++ line) = suffix n (seen ++ line) := by
  unfold suffix
  rw [← List.drop_append_of_le_length (Nat.sub_le seen.length n), List.drop_drop]
  simp only [List.length_drop, List.length_append]
  congr 1
  omega

/-- Any old part of a token crossing the read boundary is still in the tail. -/
theorem retained (old : List.IsSuffix t seen) (small : t.length ≤ n) :
    List.IsSuffix t (suffix n seen) := by
  obtain ⟨before, rfl⟩ := old
  unfold suffix
  have h : (before ++ t).length - n ≤ before.length := by simp only [List.length_append]; omega
  rw [List.drop_append_of_le_length h]
  exact List.suffix_append ..

theorem Clean.prefix (safe : Clean ts seen) (pre : List.IsPrefix t seen) : Clean ts t :=
  fun tok h hit => safe tok h (hit.trans pre.isInfix)

/-- Checking a bounded window is as strong as rescanning every byte sent so far. -/
theorem window_iff (earlier : Clean ts seen) :
    Clean ts (suffix (width ts) seen ++ line) ↔ Clean ts (seen ++ line) := by
  constructor
  · intro fresh token member hit
    rcases List.infix_append_iff.mp hit with h | h | ⟨l, r, rfl, old, new⟩
    · exact earlier token member h
    · exact fresh _ member (List.infix_append_iff.mpr (.inr (.inl h)))
    · have bound := width_ge member
      have left : l.length ≤ width ts := by rw [List.length_append] at bound; omega
      exact fresh _ member (List.infix_append_iff.mpr
        (.inr (.inr ⟨l, r, rfl, retained old left, new⟩)))
  · intro safe token member hit
    have whole : List.IsSuffix (suffix (width ts) seen ++ line) (seen ++ line) := by
      obtain ⟨before, eq⟩ : List.IsSuffix (suffix (width ts) seen) seen := List.drop_suffix ..
      exact ⟨before, by rw [← List.append_assoc, eq]⟩
    exact safe _ member (hit.trans whole.isInfix)

theorem checked_iff (earlier : Clean ts seen) :
    checked ts (suffix (width ts) seen) line = some next ↔
      Clean ts (seen ++ line) ∧ next = suffix (width ts) (seen ++ line) := by
  rw [← window_iff earlier]
  simp only [checked, suffix_append]
  have hb : ts.any (fun t => decide (List.IsInfix t (suffix (width ts) seen ++ line))) = false ↔
      Clean ts (suffix (width ts) seen ++ line) := by
    simp only [Clean, List.any_eq_false, decide_eq_true_eq]
  rw [← hb]
  split
  · rename_i hit
    simp [hit]
  · rename_i pass
    simp [Bool.eq_false_iff.mpr pass, eq_comm (a := next)]

theorem tail_bound (ok : checked ts seen line = some next) : next.length ≤ width ts := by
  simp only [checked] at ok
  split at ok
  · cases ok
  · cases ok
    rw [suffix_length]
    exact Nat.min_le_left ..

/-- This covers an arbitrary finite run, including a run interrupted at
    any read. A matching line and all later bytes are withheld. -/
theorem emit_clean (earlier : Clean ts seen) (chunks : List Bytes) :
    Clean ts (seen ++ emit ts (suffix (width ts) seen) chunks) := by
  induction chunks generalizing seen with
  | nil => simpa [emit] using earlier
  | cons line more ih =>
    rw [emit]
    split
    · simpa using earlier
    · cases step : checked ts (suffix (width ts) seen) line with
      | none => simpa using earlier
      | some next =>
        obtain ⟨safe, eq⟩ := (checked_iff earlier).mp step
        simpa only [eq, List.append_assoc] using ih safe

def Bounded (chunks : List Bytes) :=
  ∀ line ∈ chunks, line.length ≤ lineLimit ∧ line ≠ []

/-- Processing a clean batch advances by its exact bytes and remembers
    precisely the suffix needed by the next read. -/
theorem emit_append (chunks rest : List Bytes) (bounded : Bounded chunks)
    (safe : Clean ts (seen ++ chunks.flatten)) :
    emit ts (suffix (width ts) seen) (chunks ++ rest) = chunks.flatten ++
      emit ts (suffix (width ts) (seen ++ chunks.flatten)) rest := by
  induction chunks generalizing seen with
  | nil => simp
  | cons line more ih =>
    obtain ⟨small, nonempty⟩ := bounded line List.mem_cons_self
    rw [List.flatten_cons, ← List.append_assoc] at safe
    have together := safe.prefix (List.prefix_append ..)
    have old := together.prefix (List.prefix_append ..)
    have step := (checked_iff (line := line) old).mpr ⟨together, rfl⟩
    have valid := ih (fun l h => bounded l (List.mem_cons_of_mem _ h)) safe
    simp only [List.cons_append, List.flatten_cons, ← List.append_assoc]
    simp [emit, Nat.not_lt_of_le small, nonempty, List.isEmpty_iff, step, valid]

/-- An offending line stops delivery at the previous complete line,
    including when the token started in an earlier line. -/
theorem first_block (chunks rest : List Bytes) (bounded : Bounded chunks)
    (safe : Clean ts (seen ++ chunks.flatten))
    (hit : ¬Clean ts ((seen ++ chunks.flatten) ++ line)) :
    emit ts (suffix (width ts) seen) (chunks ++ line :: rest) = chunks.flatten := by
  rw [emit_append chunks _ bounded safe, emit]
  split
  · simp
  · cases step : checked ts (suffix (width ts) (seen ++ chunks.flatten)) line with
    | none => simp
    | some next => exact (hit ((checked_iff safe).mp step).1).elim

theorem no_empty (c : Codecs) (auth : Auth) : Clean (secrets c auth) [] := by
  intro t member hit
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp member
  have nonempty := (tokens_iff c auth [] .empty s).mp hs
  have zero := hit.length_le
  simp only [utf8, Array.length_toList, List.length_nil, Nat.le_zero] at zero
  exact nonempty.1 (String.utf8ByteSize_eq_zero_iff.mp zero)

/-- Even a write delivering only part of its checked line cannot complete
    a selected credential string. A fresh stream has a fresh tail. -/
theorem prefix_clean (c : Codecs) (auth : Auth) (chunks : List Bytes)
    (partialWrite : List.IsPrefix seen (emit (secrets c auth) [] chunks)) :
    Clean (secrets c auth) seen := by
  have all := emit_clean (no_empty c auth) chunks
  simp [suffix] at all
  exact all.prefix partialWrite

private theorem selected (c : Codecs) (login password : String) (s encoded : String)
    (seed : s ∈ basicSeeds c (some (login, password))) (variant : encoded ∈ forms c s)
    (ne : encoded ≠ "") : utf8 encoded ∈ secrets c (some (login,password)) := by
  apply List.mem_map.mpr
  refine ⟨encoded, (tokens_iff _ _ _ _ _).mpr ⟨ne, s, ?_, variant⟩, rfl⟩
  exact (seeds_iff ..).mp (List.mem_append_left _ (List.mem_append_left _ seed))

theorem no_echo (c : Codecs) (login password : String) (chunks : List Bytes)
    (prefixSent : List.IsPrefix seen (emit (secrets c (some (login, password))) [] chunks))
    (s : String) (seed : s ∈ basicSeeds c (some (login, password)))
    (encoded : String) (variant : encoded ∈ forms c s) (ne : encoded ≠ "") :
    ¬ List.IsInfix (utf8 encoded) seen :=
  prefix_clean c _ chunks prefixSent _ (selected c login password s encoded seed variant ne)

/-- Characterization of the raw check alone on bounded reads. -/
theorem complete_iff (c : Codecs) (auth : Auth) (bounded : Bounded chunks) :
    emit (secrets c auth) [] chunks = chunks.flatten ↔
      Clean (secrets c auth) chunks.flatten := by
  constructor
  · intro eq
    exact prefix_clean c auth chunks (by rw [eq]; exact ⟨[], by simp⟩)
  · intro safe
    simpa [emit, suffix] using emit_append (ts := secrets c auth) (seen := []) chunks [] bounded (by simpa using safe)

private theorem width_le {us : List Bytes} (sub : ∀ t ∈ ts, t ∈ us) : width ts ≤ width us := by
  unfold width
  cases h : (ts.map List.length).max? with
  | none => exact Nat.zero_le _
  | some k =>
    obtain ⟨t,member,rfl⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp h).1
    exact width_ge (sub t member)

private theorem check_set {us : List Bytes} (same : ∀ t, t ∈ ts ↔ t ∈ us)
    (tail line : Bytes) : checked ts tail line = checked us tail line := by
  have size : width ts = width us :=
    Nat.le_antisymm (width_le fun t => (same t).mp) (width_le fun t => (same t).mpr)
  simp only [checked, size, List.any_eq_true, same]

/-- Python's set iteration order and duplicate elimination do not matter. -/
theorem extensional {us : List Bytes} (same : ∀ t, t ∈ ts ↔ t ∈ us)
    (tail : Bytes) (chunks : List Bytes) : emit ts tail chunks = emit us tail chunks := by
  induction chunks generalizing tail with
  | nil => rfl
  | cons line more ih => simp only [emit, check_set same, ih]

theorem relay_extensional {us : List Bytes} (same : ∀ t, t ∈ ts ↔ t ∈ us)
    (tail plain : Bytes) (chunks : List Bytes) :
    relay ts tail plain chunks = relay us tail plain chunks := by
  induction chunks generalizing tail plain with
  | nil => rfl
  | cons line more ih => simp only [relay, check_set same, ih]

/-- All other checks of each parsed URL (including required roots) are
    represented by its validity flag. The target origin is before the
    addition of URL-encoded query fields. The opener refuses redirects. -/
def Bound (r : Route) : Prop :=
  r.path ∈ paths ∧ r.deployment.valid ∧ r.target.valid ∧
  r.deployment.scheme = "https" ∧ r.target.scheme = "https" ∧
  r.target.origin = r.deployment.origin ∧
    ∃ s, r.signer = some s ∧ s.valid ∧ s.scheme = "https" ∧ s.origin = r.deployment.origin

theorem authorized_iff (r : Route) (login password : String) :
    authorized r (some (login, password)) = true ↔ Bound r := by
  cases hs : r.signer <;>
    simp [authorized, Bound, hs, Privacy.Source.denyScheme, Privacy.Source.denyOrigin, and_assoc]

theorem single_destination (c : Codecs) (r : Route) (auth : Auth)
    (origin path header : String) :
    (origin, path, some header) ∈ outgoing c r auth ↔
      Bound r ∧ origin = r.deployment.origin ∧ path = r.path ∧
      ∃ u p, auth = some (u,p) ∧ header = "Basic " ++ c.base64 (u ++ ":" ++ p) := by
  cases auth with
  | none =>
    unfold outgoing
    split <;> simp
  | some pair =>
    obtain ⟨u,p⟩ := pair
    unfold outgoing
    split
    · rename_i allowed
      have bound := (authorized_iff r u p).mp allowed
      have target := bound.2.2.2.2.2.1
      simp [bound, target, and_assoc]
    · rename_i denied
      simp [mt (authorized_iff r u p).mpr denied]

theorem failure_constant (c : Codecs) (r : Route) (auth : Auth) (detail : String) :
    expose c r auth (.error detail) = .badGateway "SSE upstream unavailable" := by
  unfold expose
  split <;> rfl

/-- On anonymous streams the second check can be skipped. -/
theorem skip_empty (tail line : Bytes) : checked [] tail line = some [] := by
  simp [checked, suffix, width]

/-- The two suffixes advance separately. The second protects the result of
    decoding the entire emitted wire stream, even for arbitrary reads.
    A non-terminated read can only be the last write. -/
theorem relay_clean {plain : Bytes} (first : Clean ts seen) (second : Clean ts plain)
    (chunks : List Bytes) :
    let out := relay ts (suffix (width ts) seen) (suffix (width ts) plain) chunks
    Clean ts (seen ++ out) ∧ Clean ts (plain ++ OutputEscapes.decode out) := by
  induction chunks generalizing seen plain with
  | nil => simpa [relay, OutputEscapes.decode, OutputEscapes.run] using And.intro first second
  | cons line more ih =>
    dsimp only
    rw [relay]
    split
    · simpa [OutputEscapes.decode,OutputEscapes.run] using And.intro first second
    · cases raw : checked ts (suffix (width ts) seen) line with
      | none => simpa [OutputEscapes.decode,OutputEscapes.run] using And.intro first second
      | some next =>
        cases unescaped : checked ts (suffix (width ts) plain) (OutputEscapes.decode line) with
        | none => simpa [OutputEscapes.decode,OutputEscapes.run] using And.intro first second
        | some decoded =>
          obtain ⟨rawOK,rfl⟩ := (checked_iff first).mp raw
          obtain ⟨viewOK,rfl⟩ := (checked_iff second).mp unescaped
          dsimp only
          split
          · rename_i lf
            rw [LineDecoding.append lf]
            simpa only [List.append_assoc] using ih rawOK viewOK
          · simpa using And.intro rawOK viewOK

def Framed : List Bytes → Prop
  | [] => True
  | line :: more => (line.getLast? = some 10 ∨ more = []) ∧ Framed more

private theorem relay_all {plain : Bytes} (lines : Framed chunks) (size : Bounded chunks)
    (raw : Clean ts (seen ++ chunks.flatten))
    (decoded : Clean ts (plain ++ OutputEscapes.decode chunks.flatten)) :
    relay ts (suffix (width ts) seen) (suffix (width ts) plain) chunks = chunks.flatten := by
  induction chunks generalizing seen plain with
  | nil => rfl
  | cons line more ih =>
    obtain ⟨small,nonempty⟩ := size line List.mem_cons_self
    have valid : (decide (line.length > lineLimit) || line.isEmpty) = false := by
      simp [Nat.not_lt_of_le small, nonempty]
    obtain ⟨ends,rest⟩ := lines
    have boundary : OutputEscapes.decode (line ++ more.flatten) =
        OutputEscapes.decode line ++ OutputEscapes.decode more.flatten := by
      rcases ends with lf | rfl
      · exact LineDecoding.append lf _
      · simp [OutputEscapes.decode, OutputEscapes.run]
    rw [List.flatten_cons, ← List.append_assoc] at raw
    rw [List.flatten_cons, boundary, ← List.append_assoc] at decoded
    have clean := raw.prefix (List.prefix_append ..)
    have cleanView := decoded.prefix (List.prefix_append ..)
    have checkRaw := (checked_iff (line := line) (clean.prefix (List.prefix_append ..))).mpr
      ⟨clean, rfl⟩
    have checkView := (checked_iff (line := OutputEscapes.decode line)
      (cleanView.prefix (List.prefix_append ..))).mpr ⟨cleanView, rfl⟩
    rw [relay,valid,checkRaw,checkView,List.flatten_cons]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rw [ih rest (fun l h => size l (.tail _ h)) raw decoded]
    · rename_i bad
      rw [ends.resolve_left bad]
      rfl

theorem relay_iff (c : Codecs) (auth : Auth) (lines : Framed chunks) (size : Bounded chunks) :
    relay (secrets c auth) [] [] chunks = chunks.flatten ↔
      Clean (secrets c auth) chunks.flatten ∧
      Clean (secrets c auth) (OutputEscapes.decode chunks.flatten) := by
  constructor
  · intro delivered
    have ok := relay_clean (no_empty c auth) (no_empty c auth) chunks
    simpa [suffix,delivered] using ok
  · rintro ⟨raw,decoded⟩
    simpa [suffix] using relay_all (ts := secrets c auth) (seen := []) (plain := [])
      lines size (by simpa using raw) (by simpa using decoded)

/-- At fixed public input, replacing the credential pair cannot alter
    the browser-visible response if neither credential has a match in
    either view. The upstream may itself react to the chosen credential. -/
theorem unchanged (c : Codecs) (r : Route) (a b : String × String)
    (lines : Framed chunks) (size : Bounded chunks)
    (absent : ∀ k ∈ [a,b], Clean (secrets c (some k)) chunks.flatten ∧
        Clean (secrets c (some k)) (OutputEscapes.decode chunks.flatten)) :
    expose c r (some a) (.stream chunks) = expose c r (some b) (.stream chunks) := by
  have clear := fun k (h : k ∈ [a,b]) => (relay_iff c (some k) lines size).mpr (absent k h)
  simp only [expose, authorized, Option.isSome_some, clear a (by simp), clear b (by simp)]

/-- The full decoded stream is clean. For interrupted writes we reason
    about complete quoted strings in the visible prefix, without assuming
    that decoding preserves arbitrary prefixes. -/
theorem release_both (c : Codecs) (r : Route) (login password : String) (result : OpenResult)
    (body : Bytes) (ok : expose c r (some (login, password)) result = .stream body) :
    Bound r ∧ Clean (secrets c (some (login,password))) body ∧
      Clean (secrets c (some (login,password))) (OutputEscapes.decode body) := by
  unfold expose at ok
  split at ok
  · rename_i allowed
    cases result with
    | error => cases ok
    | stream lines =>
      cases ok
      refine ⟨(authorized_iff ..).mp allowed, ?_⟩
      have empty := no_empty c (some (login,password))
      simpa [suffix] using relay_clean empty empty lines
  · cases ok

theorem release (c : Codecs) (r : Route) (login password : String) (result : OpenResult)
    (body : Bytes) (ok : expose c r (some (login, password)) result = .stream body)
    (prefixSent : List.IsPrefix seen body) :
    Bound r ∧ ∀ s ∈ basicSeeds c (some (login,password)), ∀ y ∈ forms c s,
      y ≠ "" → ¬ List.IsInfix (utf8 y) seen := by
  obtain ⟨bound,clean,_⟩ := release_both c r login password result body ok
  exact ⟨bound,fun s seed y form ne =>
    clean.prefix prefixSent _ (selected _ _ _ _ _ seed form ne)⟩

theorem quoted_release {wire plain : Bytes}
    (c : Codecs) (r : Route) (login password : String) (result : OpenResult)
    (body : Bytes) (ok : expose c r (some (login, password)) result = .stream body)
    (prefixSent : List.IsPrefix seen body)
    (appears : List.IsInfix (34 :: wire) seen) (encodes : OutputEscapes.Encoded wire plain) :
    ∀ s ∈ basicSeeds c (some (login,password)), ∀ y ∈ forms c s,
      y ≠ "" → ¬ List.IsInfix (utf8 y) plain := by
  obtain ⟨_,_,clean⟩ := release_both c r login password result body ok
  intro s seed y form ne leaked
  exact clean _ (selected _ _ _ _ _ seed form ne)
    (leaked.trans (OutputEscapes.quoted encodes _ (appears.trans prefixSent.isInfix)))

/-- Only the seven public names can be forwarded. These keys are lowercase
    ASCII with at most one underscore, so the ASCII projection applies. -/
theorem public_query (parse : String → Option Int) (params : Params) {key value : String}
    (sent : (key, value) ∈ query parse params) :
    key ∈ queryKeys ∧ FieldNames.project key ∉ Privacy.Source.requestKeys ∧
    FieldNames.project key ∉ Privacy.Source.largeKeys := by
  have allowed : ∀ k ∈ queryKeys, FieldNames.project k ∉ Privacy.Source.requestKeys ∧
      FieldNames.project k ∉ Privacy.Source.largeKeys := by decide
  obtain ⟨v, hv, eq⟩ := List.mem_filterMap.mp sent
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
  simp [id, Option.bind_eq_some_iff] at eq
  obtain ⟨first, _, _, rfl, _⟩ := eq
  exact ⟨hk, allowed _ hk⟩

/-- With the selected route and signer fixed, all unselected keys and
    all but the first value at each selected key may vary arbitrarily. -/
theorem query_independent (c : Codecs) (r : Route) (auth : Auth)
    (parse : String → Option Int) (a b : Params)
    (same : ∀ k ∈ queryKeys, (a k).map List.head? = (b k).map List.head?) :
    requests c r auth parse a = requests c r auth parse b := by
  have eq : query parse a = query parse b := by
    unfold query
    congr 1
    apply List.map_congr_left
    exact fun k h => by rw [same k h]
  simp [requests, eq]

end SoraSwap.EventStream
