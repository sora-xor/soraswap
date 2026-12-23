/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BrowserSubmission
import SoraSwap.FieldNames

/-!
The compact, sorted UTF-8 outer object of detached contract calls.
Structured fields are already compact JSON in Submission.Fields. Check
their framing independently of their contents. String fields are arbitrary
Unicode and are escaped here. Recovery is defined on the encoder's image,
with no claim to validate JSON received from elsewhere.
-/
namespace SoraSwap.BodyCodec

open Submission (Fields)
open SigningFiles (Bytes)

abbrev Text := List Char

/-- State while scanning a field. Delimiters inside nested objects,
    arrays or quoted strings cannot end the outer field. -/
inductive Mode where
  | outside (depth : Nat)
  | quoted (depth : Nat)
  | escaped (depth : Nat)
  deriving DecidableEq, Repr

open Mode

def step (c : Char) : Mode → Option Mode
  | .escaped d => some (.quoted d)
  | .quoted d =>
    if c = '\\' then some (.escaped d)
    else if c = '"' then some (.outside d)
    else some (.quoted d)
  | .outside d =>
    if c = '"' then some (.quoted d)
    else if c = '{' ∨ c = '[' then some (.outside (d+1))
    else if c = '}' ∨ c = ']' then (if d = 0 then none else some (.outside (d-1)))
    else if c = ',' ∧ d = 0 then none
    else some (.outside d)

def scan (m : Mode) : Text → Option Mode
  | [] => some m
  | c :: xs => (step c m).bind fun n => scan n xs

/-- Framing only. For example, a misspelled literal may also pass. -/
def framed (s : String) : Bool :=
  !s.isEmpty && scan (.outside 0) s.toList == some (.outside 0)

theorem scan_append (m : Mode) (xs ys : Text) :
    scan m (xs ++ ys) = (scan m xs).bind (fun n => scan n ys) := by
  induction xs generalizing m with
  | nil => rfl
  | cons c xs ih =>
    simp only [List.cons_append, scan]
    cases step c m <;> simp [ih]

/-- The five named control escapes used by json.dumps, followed by
    lowercase four-digit escapes for the other ASCII controls. -/
def control : Nat → Text
  | 8 => ['b']
  | 9 => ['t']
  | 10 => ['n']
  | 12 => ['f']
  | 13 => ['r']
  | n => ['u', '0', '0', (n / 16).digitChar, (n % 16).digitChar]

def escape (c : Char) : Text :=
  if c = '"' ∨ c = '\\' then ['\\', c]
  else if c.toNat < 32 then '\\' :: control c.toNat
  else [c]

def hexValue (c : Char) : Nat :=
  if c ≤ '9' then c.toNat - 48 else c.toNat - 87

def unescape : Text → Text
  | [] => []
  | c :: xs =>
    if c = '\\' then
      match xs with
      | 'u' :: '0' :: '0' :: a :: b :: rest =>
        Char.ofNat (hexValue a * 16 + hexValue b) :: unescape rest
      | a :: rest =>
        let n := match a with
          | 'b' => 8 | 't' => 9 | 'n' => 10 | 'f' => 12 | 'r' => 13 | _ => a.toNat
        Char.ofNat n :: unescape rest
      | [] => []
    else c :: unescape xs

def quote (s : String) : Text := '"' :: (s.toList.flatMap escape ++ ['"'])

def unquote (s : Text) : String := String.ofList (unescape s.tail.dropLast)

private theorem controls (n : Nat) (small : n < 32) (d : Nat) (xs : Text) :
    scan (.escaped d) (control n) = some (.quoted d) ∧
    unescape ('\\' :: (control n ++ xs)) = Char.ofNat n :: unescape xs := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29
  | 30 | 31 => exact ⟨rfl, rfl⟩
  | _+32 => omega

private theorem escape_ok (c : Char) (d : Nat) (xs : Text) :
    scan (.quoted d) (escape c) = some (.quoted d) ∧
    unescape (escape c ++ xs) = c :: unescape xs := by
  unfold escape
  split
  · rename_i h
    rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · rename_i h
    split
    · rename_i small
      have ok := controls c.toNat small d xs
      rw [Char.ofNat_toNat] at ok
      exact ok
    · constructor
      · simp [scan, step, (not_or.mp h).1, (not_or.mp h).2]
      · change unescape (c :: xs) = _
        conv => lhs; unfold unescape
        simp [(not_or.mp h).2]

private theorem string_ok (cs : Text) (d : Nat) :
    scan (.quoted d) (cs.flatMap escape) = some (.quoted d) ∧
    unescape (cs.flatMap escape) = cs := by
  induction cs with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    obtain ⟨a, b⟩ := escape_ok c d (cs.flatMap escape)
    simp [scan_append, a, b, ih]

theorem unquote_quote (s : String) : unquote (quote s) = s := by
  simp [quote, unquote, (string_ok s.toList 0).2]

theorem scan_quote (s : String) (d : Nat) :
    scan (.outside d) (quote s) = some (.outside d) := by
  change scan (.quoted d) (s.toList.flatMap escape ++ ['"']) = _
  rw [scan_append, (string_ok _ d).1]
  rfl

/-- Python's lexicographic order over the permitted preparation and
    detached submission keys. A missing optional field emits no member. -/
def keys := ["authority", "contract_address", "contract_alias", "creation_time_ms",
  "entrypoint", "fee_payment", "payload", "public_key_hex", "signature_b64",
  "transaction_payload_b64", "transaction_ttl_ms"]

def raw (k : String) := ["creation_time_ms", "fee_payment", "payload", "transaction_ttl_ms"].contains k

def Valid (f : Fields) : Prop :=
  ∀ k s, f k = some s → k ∈ keys ∧ (raw k → framed s)

theorem valid_submission {p : Submission.Parts} (original : Valid p.original)
    (fee : framed p.fee) : Valid (Submission.assemble p) := by
  intro k s h
  by_cases special : k ∈ ["transaction_payload_b64", "fee_payment", "public_key_hex", "signature_b64"]
  · simp at special
    rcases special with rfl | rfl | rfl | rfl
    · exact ⟨by decide, by intro hn; contradiction⟩
    · rw [(Submission.overwrite p).2.1] at h
      cases h
      exact ⟨by decide, fun _ => fee⟩
    · exact ⟨by decide, by intro hn; contradiction⟩
    · exact ⟨by decide, by intro hn; contradiction⟩
  rw [Submission.unchanged p k special] at h
  exact original k s h

def members (f : Fields) (ks : List String) : List (String × String) :=
  ks.filterMap fun k => (f k).map fun v => (k, v)

def member (p : String × String) : Text :=
  quote p.1 ++ ':' :: (if raw p.1 then p.2.toList else quote p.2)

def render (ps : List (String × String)) : Text :=
  [','].intercalate (ps.map member) ++ ['}']

def encode (f : Fields) : Bytes :=
  (String.ofList ('{' :: render (members f keys))).toUTF8.data.toList

/-- The final closing brace terminates the last member, if any. -/
def splitFields (m : Mode) (acc : Text) : Text → List Text
  | [] => []
  | c :: xs =>
    match step c m with
    | some n => splitFields n (c :: acc) xs
    | none => if acc.isEmpty then [] else acc.reverse :: splitFields (.outside 0) [] xs

def cut : Text → Text × Text
  | [] => ([], [])
  | c :: xs =>
    if c = ':' then ([], xs)
    else let (k, v) := cut xs
         (c :: k, v)

def recover (s : Text) : String × String :=
  let (tag, v) := cut s
  let k := unquote tag
  (k, if raw k then String.ofList v else unquote v)

def decode (bs : Bytes) : Fields :=
  let body := (String.fromUTF8? ⟨bs.toArray⟩).getD ""
  let ps := (splitFields (.outside 0) [] body.toList.tail).map recover
  fun k => ps.lookup k

theorem scan_split {m n : Mode} {xs : Text} (ok : scan m xs = some n)
    (acc tail : Text) :
    splitFields m acc (xs ++ tail) = splitFields n (xs.reverse ++ acc) tail := by
  induction xs generalizing m acc with
  | nil => simp [scan] at ok; simp [ok]
  | cons c xs ih =>
    rw [scan] at ok
    obtain ⟨q, next, rest⟩ := Option.bind_eq_some_iff.mp ok
    simp [splitFields, next, ih rest]

theorem cut_append (tag v : Text) (ok : ':' ∉ tag) :
    cut (tag ++ ':' :: v) = (tag, v) := by
  induction tag with
  | nil => rfl
  | cons c tag ih =>
    simp at ok
    simp [cut, Ne.symm ok.1, ih ok.2]

private theorem keys_simple : ∀ k ∈ keys, ':' ∉ quote k := by decide

private theorem member_ok (p : String × String) (hk : p.1 ∈ keys)
    (hv : raw p.1 → framed p.2) :
    recover (member p) = p ∧ member p ≠ [] ∧
    scan (.outside 0) (member p) = some (.outside 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [member, recover, cut_append _ _ (keys_simple _ hk), unquote_quote]
    split <;> simp [unquote_quote]
  · simp [member, quote]
  · rw [member, scan_append, scan_quote]
    change scan (.outside 0) (if raw p.1 then p.2.toList else quote p.2) = _
    split
    · rename_i h
      have a := hv h
      simp [framed] at a
      exact a.2
    · exact scan_quote ..
private theorem parse_render (ps : List (String × String))
    (ok : ∀ p ∈ ps, p.1 ∈ keys ∧ (raw p.1 → framed p.2)) :
    (splitFields (.outside 0) [] (render ps)).map recover = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨left, nonempty, scanned⟩ :=
      member_ok p (ok p (by simp)).1 (ok p (by simp)).2
    have rest := ih fun q mem => ok q (List.mem_cons_of_mem _ mem)
    cases ps with
    | nil =>
      rw [render, List.map_singleton, List.intercalate_singleton,
        scan_split scanned, List.append_nil]
      simp [splitFields, step, nonempty, left]
    | cons b bs =>
      have expand : render (p :: b :: bs) = member p ++ ',' :: render (b :: bs) := by
        simp [render, List.intercalate_cons_cons]
      rw [expand, scan_split scanned, List.append_nil]
      simp [splitFields, step, nonempty, left, rest]

private theorem lookup_members (f : Fields) (ks : List String) (k : String) :
    (members f ks).lookup k = if k ∈ ks then f k else none := by
  induction ks with
  | nil => simp [members]
  | cons j ks ih =>
    unfold members at *
    by_cases e : k = j
    · subst j
      cases h : f k <;> simp [h, ih]
    · have ne : (k == j) = false := by simp [e]
      cases h : f j <;> simp [h, e, ih, List.lookup_cons, ne]

/-- Recovery works at every key, including absent and unknown names. -/
theorem round_trip {f : Fields} (ok : Valid f) : decode (encode f) = f := by
  have utf8 (s : String) : String.fromUTF8? ⟨s.toUTF8.data.toList.toArray⟩ = some s := by
    simp [String.fromUTF8?]
    exact s.isValidUTF8
  have schema : ∀ p ∈ members f keys, p.1 ∈ keys ∧ (raw p.1 → framed p.2) := by
    intro p mem
    obtain ⟨k, _, pair⟩ := List.mem_filterMap.mp mem
    obtain ⟨v, val, rfl⟩ := Option.map_eq_some_iff.mp pair
    exact ok k v val
  funext k
  simp only [encode, decode, utf8, Option.getD_some, String.toList_ofList, List.tail_cons,
    parse_render _ schema, lookup_members]
  split
  · rfl
  · rename_i outside
    cases h : f k with
    | none => rfl
    | some s => exact False.elim (outside (ok k s h).1)

theorem injective {f g : Fields} (hf : Valid f) (hg : Valid g) :
    encode f = encode g ↔ f = g := by
  refine ⟨fun h => ?_, congrArg encode⟩
  exact (round_trip hf).symm.trans ((congrArg decode h).trans (round_trip hg))

/-- An arbitrary nested value with numbers already spelled by the host.
    Primitives only need to exclude structural delimiters.
    Object keys can include quotes, control characters or any outer name. -/
inductive Fragment : Text → Prop where
  | atom (cs : Text) (nonempty : cs ≠ [])
      (safe : ∀ c ∈ cs, c ∉ ['"', '{', '[', '}', ']', ',']) : Fragment cs
  | string (s : String) : Fragment (quote s)
  | array (xs : List Text) (nested : ∀ x ∈ xs, Fragment x) :
      Fragment ('[' :: ([','].intercalate xs ++ [']']))
  | object (xs : List (String × Text)) (nested : ∀ x ∈ xs, Fragment x.2) :
      Fragment ('{' :: ([','].intercalate (xs.map fun p => quote p.1 ++ ':' :: p.2) ++ ['}']))

private theorem scan_nested (d : Nat) (xs : List Text)
    (ok : ∀ x ∈ xs, scan (.outside (d+1)) x = some (.outside (d+1))) :
    scan (.outside (d+1)) ([','].intercalate xs) = some (.outside (d+1)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head := ok x (by simp)
    have tail := ih fun y mem => ok y (List.mem_cons_of_mem _ mem)
    cases xs with
    | nil => rwa [List.intercalate_singleton]
    | cons y ys =>
      rw [List.intercalate_cons_cons, List.append_assoc, scan_append, head]
      exact tail

theorem Fragment.boundary {xs : Text} (h : Fragment xs) (d : Nat) :
    scan (.outside d) xs = some (.outside d) := by
  induction h generalizing d with
  | atom cs nonempty safe =>
    clear nonempty
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      have ordinary := safe c (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ordinary
      have stable : step c (.outside d) = some (.outside d) := by
        simp [step, ordinary]
      rw [scan, stable]
      exact ih fun a mem => safe a (List.mem_cons_of_mem _ mem)
  | string s => exact scan_quote s d
  | array xs _ ih =>
    change scan (.outside (d+1)) ([','].intercalate xs ++ [']']) = _
    rw [scan_append, scan_nested _ _ (fun x mem => ih x mem _)]
    rfl
  | object xs _ ih =>
    let fields := xs.map fun p => quote p.1 ++ ':' :: p.2
    have good : ∀ x ∈ fields, scan (.outside (d+1)) x = some (.outside (d+1)) := by
      intro x mem
      obtain ⟨p, inside, rfl⟩ := List.mem_map.mp mem
      rw [scan_append, scan_quote]
      exact ih p inside _
    change scan (.outside (d+1)) ([','].intercalate fields ++ ['}']) = _
    rw [scan_append, scan_nested _ _ good]
    rfl

theorem Fragment.framed {s : String} (h : Fragment s.toList) : BodyCodec.framed s := by
  have nonempty : s ≠ "" := by
    intro empty
    subst s
    change Fragment [] at h
    cases h with
    | atom _ ne _ => exact ne rfl
  simp [BodyCodec.framed, nonempty, h.boundary]

theorem framed_nat (n : Nat) : framed (toString n) := by
  have digits (m : Nat) : scan (.outside 0) (Nat.toDigits 10 m) = some (.outside 0) := by
    have clean : ∀ d : Fin 10,
        scan (.outside 0) [d.val.digitChar] = some (.outside 0) := by decide
    induction m using Nat.strongRecOn with
    | ind m ih =>
      rw [Nat.toDigits_eq_ite (by decide)]
      split
      · rename_i lt
        exact clean ⟨m, lt⟩
      · rw [scan_append, ih (m/10) (by omega)]
        exact clean ⟨m % 10, by omega⟩
  simp [framed, digits]

open SignedCalls (Context)
open BrowserSubmission (Input Delivery)
open DetachedSigning.Projection (Wire digest)

variable {c : Context} {i : Input c} {e : Protocol.Exchange (digest c.blake)} {w : Wire}

/-- Only the two nested JSON fragments are supplied by other codecs.
    Obligations concern their lexical boundaries, independent of consent,
    gas, key parsing, and successful UTF-8 recovery. -/
structure Fragments (i : Input c) : Prop where
  payload : ∀ s, i.prep.payload = some s → framed s
  fee : framed (i.writeFee i.prep.stable.fee)

theorem Fragments.of_nested (payload : ∀ s, i.prep.payload = some s → Fragment s.toList)
    (fee : Fragment (i.writeFee i.prep.stable.fee).toList) : Fragments i :=
  ⟨fun s eq => (payload s eq).framed, fee.framed⟩

/-- Derive the outer schema from the estimated browser branch and the
    four overwrite operations in the detached submission dictionary. -/
theorem valid_wire (ok : i.send = some (e, w)) (fragments : Fragments i) : Valid w.fields := by
  obtain ⟨_, _, _, _, _, _, _, link⟩ :=
    DetachedSigning.linked ((Input.send_iff ..).mp ok).2.2
  intro k s h
  by_cases special : k ∈ ["transaction_payload_b64", "fee_payment", "public_key_hex", "signature_b64"]
  · simp at special
    rcases special with rfl | rfl | rfl | rfl
    · exact ⟨by decide, by intro hn; contradiction⟩
    · rw [link.quote] at h
      cases h
      exact ⟨by decide, fun _ => fragments.fee⟩
    · exact ⟨by decide, by intro hn; contradiction⟩
    · exact ⟨by decide, by intro hn; contradiction⟩
  rw [link.original k special] at h
  change i.original k = some s at h
  unfold Input.original at h
  split at h
  · exact ⟨by decide, by intro hn; contradiction⟩
  · exact ⟨by decide, by intro hn; contradiction⟩
  · exact ⟨by decide, by intro hn; contradiction⟩
  · exact ⟨by decide, fun _ => fragments.payload s h⟩
  · cases h
    exact ⟨by decide, fun _ => framed_nat _⟩
  · cases h
    exact ⟨by decide, fun _ => framed_nat _⟩
  · simp at special
  · contradiction

/-- A specialization of the existing signer to executable functions in
    both directions. All other inputs remain arbitrary. -/
structure Codec (c : Context) : Prop where
  json : c.json = encode
  fields : c.fields = decode

theorem concrete (ctx : Context) :
    Codec {ctx with json := encode, fields := decode} := ⟨rfl, rfl⟩

theorem Codec.recover (codec : Codec c) {f : Fields} (valid : Valid f) :
    c.fields (c.json f) = f := by
  rw [codec.fields, codec.json]
  exact round_trip valid

/-- Constructs a browser delivery with no assumption about the decoder. -/
def delivery (codec : Codec c) (ok : i.send = some (e, w))
    (fragments : Fragments i) : Delivery c :=
  ⟨i, e, w, ok, codec.recover (valid_wire ok fragments)⟩

/-- Both signing runs and all budget, scope, payload and fee bindings
    now apply to the recovered fields of the UTF-8 byte string. -/
theorem authenticated (codec : Codec c) (ok : i.send = some (e, w))
    (fragments : Fragments i) :
    w.body = encode w.fields ∧ decode w.body = w.fields ∧
    ∃ sig, BrowserSubmission.Bound (delivery codec ok fragments) sig := by
  obtain ⟨_, _, _, _, _, _, _, link⟩ :=
    DetachedSigning.linked ((Input.send_iff ..).mp ok).2.2
  obtain ⟨sig, evidence⟩ := (delivery codec ok fragments).sent.evidence
  refine ⟨by rw [link.serialized, codec.json], ?_, sig, BrowserSubmission.bound evidence⟩
  rw [link.serialized, codec.json]
  exact round_trip (valid_wire ok fragments)

open CanonicalRequest (Request signed)

/-- Different field maps cannot induce the same canonical HTTP signing
    input except through an actual collision of distinct body bytes. -/
theorem substitution {a b : Request} (ha : CanonicalRequest.Valid a)
    (hb : CanonicalRequest.Valid b) (sha : Bytes → Bytes) {f g : Fields}
    (hf : Valid f) (hg : Valid g) (left : a.body = encode f) (right : b.body = encode g)
    (same : signed sha a = signed sha b) (changed : f ≠ g) :
    a.body ≠ b.body ∧ sha a.body = sha b.body := by
  refine ⟨?_, ((CanonicalRequest.signed_iff ha hb sha).mp same).2.2.2.2.1⟩
  rw [left, right]
  exact mt (injective hf hg).mp changed

/-- A preparation stays distinct from a submission on the same HTTP route,
    even when its nested payload also has a signature_b64 member. -/
theorem preparation_distinct (codec : Codec c) (ok : i.send = some (e, w))
    (fragments : Fragments i) (prep : Fields) (valid : Valid prep)
    (schema : ∀ k s, prep k = some s → k ∈ Submission.preparationKeys) :
    decode (encode prep) "signature_b64" = none ∧
    (∃ sig, decode w.body "signature_b64" = some sig) ∧
    encode prep ≠ w.body := by
  obtain ⟨_, _, _, _, _, _, sig, link⟩ :=
    DetachedSigning.linked ((Input.send_iff ..).mp ok).2.2
  have absent : decode (encode prep) "signature_b64" = none := by
    rw [round_trip valid]
    cases h : prep "signature_b64" with
    | none => rfl
    | some s =>
      have excluded : "signature_b64" ∉ Submission.preparationKeys := by decide
      exact False.elim (excluded (schema _ s h))
  have present : decode w.body "signature_b64" = some sig := by
    rw [link.serialized, codec.json, round_trip (valid_wire ok fragments)]
    exact link.signature
  refine ⟨absent, ⟨sig, present⟩, ?_⟩
  intro same
  rw [same, present] at absent
  contradiction

def normalizedName (name : String) :=
  FieldNames.project (String.ofList (name.toList.map Char.toLower))

/-- The decoded outer object contains no field classified by the extracted
    request credential list. This covers names only. Values supplied by the
    caller and nested objects need the separate disclosure policies. -/
theorem credentials_absent (codec : Codec c) (ok : i.send = some (e, w))
    (fragments : Fragments i) (k : String)
    (credential : normalizedName k ∈ Privacy.Source.requestKeys) :
    decode w.body k = none := by
  have clean : ∀ name ∈ keys, normalizedName name ∉ Privacy.Source.requestKeys := by
    decide
  rw [(authenticated codec ok fragments).2.1]
  cases h : w.fields k with
  | none => rfl
  | some v => exact False.elim (clean k (valid_wire ok fragments k v h).1 credential)

-- Keep elaboration of downstream examples from reducing entire UTF-8 bodies.
attribute [irreducible] decode

end SoraSwap.BodyCodec
