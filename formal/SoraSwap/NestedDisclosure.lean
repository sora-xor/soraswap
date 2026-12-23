/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BrowserTransport

/-!
Bind the console and trader POST credential gate to the serialized
user payload. Object members may be arbitrarily permuted by sorting.
The host supplies compatible Unicode lowercase conversion and the parsed
tree. Only inspect successful encodings of the modeled recursive values.
-/
namespace SoraSwap.NestedDisclosure

open BodyCodec (Text quote unquote escape control step scan splitFields Fragment)
open Privacy (Tree blank reject SafeRequest request_accepted_iff)
open Privacy.Source (requestKeys)
open BodyCodec.Mode

/-- Find the end of a quoted member name, skipping escaped quotes.
    Nested keys may contain colons, unlike the fixed outer field names. -/
def skipName (escaped : Bool) : Text → Text
  | [] => []
  | c :: cs =>
    if escaped then skipName false cs
    else if c = '"' then cs
    else skipName (c == '\\') cs

def afterName := skipName false

def readPair (s : Text) : String × Text :=
  let rest := afterName s.tail
  (unquote (s.take (s.length - rest.length)), rest.tail)

private theorem skip_control (n : Nat) (small : n < 32) (xs : Text) :
    afterName ('\\' :: (control n ++ xs)) = afterName xs := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29
  | 30 | 31 => rfl
  | _+32 => omega

private theorem skip_string (s xs : Text) :
    afterName (s.flatMap escape ++ '"' :: xs) = xs := by
  induction s with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, List.append_assoc, escape]
    split
    · exact ih
    · rename_i ordinary
      split
      · rename_i small
        rw [List.cons_append, skip_control _ small, ih]
      · simp only [List.singleton_append]
        conv => lhs; unfold afterName; rw [skipName]
        have regular : (c == '\\') = false := by simp [(not_or.mp ordinary).2]
        simp [regular, (not_or.mp ordinary).1]
        exact ih

theorem read_pair (k : String) (v : Text) :
    readPair (quote k ++ ':' :: v) = (k, v) := by
  have closed : afterName (quote k ++ ':' :: v).tail = ':' :: v := by
    simp [quote, skip_string]
  simp [readPair, closed, BodyCodec.unquote_quote]

private theorem scan_append (m : BodyCodec.Mode) (xs ys : Text) :
    scan m (xs ++ ys) = (scan m xs).bind (fun n => scan n ys) := by
  induction xs generalizing m with
  | nil => rfl
  | cons c xs ih =>
    simp only [List.cons_append, scan]
    cases step c m <;> simp [ih]

private theorem scan_split {m n : BodyCodec.Mode} {xs : Text} (ok : scan m xs = some n)
    (acc tail : Text) :
    splitFields m acc (xs ++ tail) = splitFields n (xs.reverse ++ acc) tail := by
  induction xs generalizing m acc with
  | nil => simp [scan] at ok; simp [ok]
  | cons c xs ih =>
    rw [scan] at ok
    obtain ⟨q, next, rest⟩ := Option.bind_eq_some_iff.mp ok
    simp [splitFields, next, ih rest]

private theorem members {last : Char} (close : last = ']' ∨ last = '}') (xs : List Text)
    (safe : ∀ x ∈ xs, x ≠ [] ∧ scan (.outside 0) x = some (.outside 0)) :
    splitFields (.outside 0) [] ([','].intercalate xs ++ [last]) = xs := by
  have done : step last (.outside 0) = none := by rcases close with rfl | rfl <;> rfl
  induction xs with
  | nil => simp [splitFields, done]
  | cons x xs ih =>
    obtain ⟨full, scanned⟩ := safe x (by simp)
    have rest := ih fun y mem => safe y (List.mem_cons_of_mem _ mem)
    cases xs with
    | nil =>
      rw [List.intercalate_singleton, scan_split scanned, List.append_nil]
      simp [splitFields, done, full]
    | cons y ys =>
      rw [List.intercalate_cons_cons, List.append_assoc, List.append_assoc,
        scan_split scanned, List.append_nil]
      simp [splitFields, step, full, rest]

abbrev Lower := String → String

def classify (lower : Lower) (key : String) := FieldNames.project (lower key)

/-- Native policy exceptions are only for public evidence. Array elements
    use the empty name, which is outside the credential list. -/
def entries : List (String × Tree) → Tree
  | [] => .empty
  | (name, value) :: rest => .entry name false value (entries rest)

/-- Privacy projection of the nested JSON. Read names with their original
    punctuation and escaping, then classify their decoded spelling. -/
def inspect (lower : Lower) : Nat → Text → Tree
  | 0, _ => .empty
  | _+1, [] => .empty
  | depth+1, c :: cs =>
    if c = '"' then .text (unquote (c :: cs))
    else if c = '[' then
      entries ((splitFields (.outside 0) [] cs).map fun x => ("", inspect lower depth x))
    else if c = '{' then
      entries ((splitFields (.outside 0) [] cs).map fun x =>
        let p := readPair x
        (classify lower p.1, inspect lower depth p.2))
    else if c :: cs = "null".toList then .null else .scalar (String.ofList (c :: cs))

structure Item where
  name : String
  value : Tree
  code : Text

def Item.pair (x : Item) := quote x.name ++ ':' :: x.code

/-- A relation between the original privacy tree and its emitted code.
    Non-string, non-null scalars retain the spelling supplied by the host.
    The object case allows any permutation, including recursive sorting.
    Depth is an upper bound supplied by the browser parser. -/
inductive Encoded (lower : Lower) : Nat → Text → Tree → Prop where
  | null {d} : Encoded lower (d+1) "null".toList .null
  | string {d} (s : String) : Encoded lower (d+1) (quote s) (.text s)
  | literal {d} (xs : Text) (nonempty : xs ≠ []) (other : xs ≠ "null".toList)
      (safe : ∀ c ∈ xs, c ∉ ['"', '{', '[', '}', ']', ',']) :
      Encoded lower (d+1) xs (.scalar (String.ofList xs))
  | array {d} (xs : List Item) (nested : ∀ x ∈ xs, Encoded lower d x.code x.value) :
      Encoded lower (d+1) ('[' :: ([','].intercalate (xs.map Item.code) ++ [']']))
        (entries (xs.map fun x => ("", x.value)))
  | object {d} (before after : List Item) (order : before.Perm after)
      (nested : ∀ x ∈ after, Encoded lower d x.code x.value) :
      Encoded lower (d+1) ('{' :: ([','].intercalate (after.map Item.pair) ++ ['}']))
        (entries (before.map fun x => (classify lower x.name, x.value)))

variable {lower : Lower} {d : Nat} {xs : Text} {t : Tree}

theorem fragment (h : Encoded lower d xs t) : Fragment xs := by
  induction h with
  | null => exact .atom _ (by decide) (by decide)
  | string s => exact .string s
  | literal xs full _ clean => exact .atom _ full clean
  | array xs _ ih =>
    apply Fragment.array
    intro s mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    exact ih x hx
  | object _ after _ _ ih =>
    have nested : ∀ p ∈ after.map (fun x => (x.name, x.code)), Fragment p.2 := by
      intro p mem
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
      exact ih x hx
    have obj := Fragment.object _ nested
    simp only [List.map_map, Function.comp_def] at obj
    exact obj

private theorem full (h : Encoded lower d xs t) : xs ≠ [] := by
  cases h <;> first | assumption | simp [quote]

structure Same (a b : Tree) : Prop where
  blankEq : blank a = blank b
  rejectEq : reject a = reject b

private theorem cons_same {v u a b : Tree} (key : String) (value : Same v u)
    (rest : Same a b) : Same (.entry key false v a) (.entry key false u b) :=
  ⟨rfl, by simp [reject, value.blankEq, value.rejectEq, rest.rejectEq]⟩

private theorem matched (xs : List Item) (key : Item → String)
    (ok : ∀ x ∈ xs, Same (inspect lower d x.code) x.value) :
    Same (entries (xs.map fun x => (key x, inspect lower d x.code)))
      (entries (xs.map fun x => (key x, x.value))) := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    exact cons_same (key x) (ok x (by simp)) (ih fun y mem => ok y (List.mem_cons_of_mem _ mem))

theorem reordered {a b : List (String × Tree)} (order : a.Perm b) :
    Same (entries a) (entries b) := by
  induction order with
  | nil => exact ⟨rfl,rfl⟩
  | cons x _ ih => exact cons_same x.1 ⟨rfl,rfl⟩ ih
  | swap x y rest =>
    refine ⟨rfl, ?_⟩
    simp [entries, reject, Bool.or_assoc, Bool.or_left_comm]
  | trans _ _ one two => exact ⟨one.blankEq.trans two.blankEq, one.rejectEq.trans two.rejectEq⟩

/-- Reading the emitted text has exactly the same blank classification and
    credential verdict as scanning the original tree in insertion order. -/
theorem inspect_eq (h : Encoded lower d xs t) : Same (inspect lower d xs) t := by
  induction h with
  | null => exact ⟨rfl, rfl⟩
  | string s =>
    rename_i depth
    have same : inspect lower (depth+1) (quote s) = .text s := by
      change Tree.text (unquote (quote s)) = _
      rw [BodyCodec.unquote_quote]
    rw [same]
    exact ⟨rfl,rfl⟩
  | literal xs nonempty other safe =>
    cases xs with
    | nil => contradiction
    | cons c cs =>
      have ordinary := safe c (by simp)
      simp at ordinary
      rw [inspect, ite_eq_right ordinary.1, ite_eq_right ordinary.2.2.1, ite_eq_right ordinary.2.1, ite_eq_right other]
      exact ⟨rfl,rfl⟩
  | array xs nested ih =>
    have good : ∀ s ∈ xs.map Item.code, s ≠ [] ∧ scan (.outside 0) s = some (.outside 0) := by
      intro s mem
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
      exact ⟨full (nested x hx), (fragment (nested x hx)).boundary 0⟩
    simp [inspect, members (Or.inl rfl) _ good, Function.comp_def]
    exact matched xs (fun _ => "") ih
  | object before after order nested ih =>
    have good : ∀ s ∈ after.map Item.pair, s ≠ [] ∧ scan (.outside 0) s = some (.outside 0) := by
      intro s mem
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
      refine ⟨by simp [Item.pair, quote], ?_⟩
      rw [Item.pair, scan_append, BodyCodec.scan_quote]
      exact (fragment (nested x hx)).boundary 0
    have parts := members (last := '}') (Or.inr rfl) _ good
    simp [inspect, parts, Function.comp_def]
    let key := fun x : Item => classify lower x.name
    have first := matched after key ih
    have second := reordered (order.symm.map fun x => (key x, x.value))
    refine ⟨?_, ?_⟩
    · simpa [Item.pair, read_pair, key] using first.blankEq.trans second.blankEq
    · simpa [Item.pair, read_pair, key] using first.rejectEq.trans second.rejectEq

abbrev Fields := List (String × Tree)

/-- Original browser fields, including any fields that never reach the
    detached signer. Every object and array below the root has already
    been projected to Privacy.Tree with the same classification function. -/
def request (lower : Lower) (fields : Fields) :=
  entries (fields.map fun p => (classify lower p.1, p.2))

/-- The request builder omits a missing or null payload. -/
def selected (fields : Fields) :=
  (fields.lookup "payload").filter (fun value => value != .null)

def Copied (lower : Lower) (depth : Nat) (fields : Fields) (out : Option String) : Prop :=
  match selected fields, out with
  | none, none => True
  | some t, some s => Encoded lower depth s.toList t
  | _, _ => False

def decoded (lower : Lower) (depth : Nat) (out : Option String) :=
  (out.map (fun s => inspect lower depth s.toList)).getD .empty

variable {fields : Fields} {out : Option String}

theorem copied_verdict (copy : Copied lower d fields out) :
    reject (decoded lower d out) = reject ((selected fields).getD .empty) := by
  unfold Copied at copy
  cases sel : selected fields <;> rw [sel] at copy <;> cases out
  · rfl
  · contradiction
  · contradiction
  · exact (inspect_eq copy).rejectEq

theorem copied_framed (copy : Copied lower d fields out) (s : String) (h : out = some s) :
    BodyCodec.framed s := by
  subst out
  unfold Copied at copy
  cases sel : selected fields <;> rw [sel] at copy
  · contradiction
  · exact (fragment copy).framed

private theorem safe_lookup (fields : Fields) (ok : SafeRequest (request lower fields))
    (key : String) (hit : fields.lookup key = some t) : SafeRequest t := by
  induction fields with
  | nil => contradiction
  | cons p xs ih =>
    have safe : SafeRequest p.2 ∧ SafeRequest (request lower xs) := by
      unfold request at ok
      rw [List.map_cons, entries, SafeRequest] at ok
      exact ok.2
    rw [List.lookup_cons] at hit
    split at hit
    · cases hit
      exact safe.1
    · exact ih safe.2 hit

theorem selected_safe (ok : SafeRequest (request lower fields)) :
    SafeRequest ((selected fields).getD .empty) := by
  unfold selected
  cases found : fields.lookup "payload" with
  | none => trivial
  | some t =>
    have safe := safe_lookup fields ok _ found
    simp only [Option.filter_some]
    split
    · exact safe
    · trivial

open SignedCalls (Context)
open BrowserSubmission (Input Delivery)
open DetachedSigning.Projection (Wire digest)
variable {c : Context} {i : Input c} {e : Protocol.Exchange (digest c.blake)} {w : Wire}

/-- Projection of both /api/call handlers onto the explicit credential
    rejection and the existing estimated call. Other admission requirements
    remain in the browser model or the host. -/
def dispatch (lower : Lower) (fields : Fields) (i : Input c) :=
  if reject (request lower fields) then none else i.send

def onWire (lower : Lower) (depth : Nat) (w : Wire) :=
  decoded lower depth (BodyCodec.decode w.body "payload")

/-- The recovered bytes belong to the same successful signed call that
    was checked for credentials. Framing of the prepared fee remains an
    independent premise. No credential property of that fee is inferred. -/
structure Protected (lower : Lower) (depth : Nat) (i : Input c)
    (e : Protocol.Exchange (digest c.blake)) (w : Wire) : Prop where
  bound : ∃ (del : Delivery c) (sig : String), del.input = i ∧ del.exchange = e ∧
    del.wire = w ∧ BrowserSubmission.Bound del sig
  same : BodyCodec.decode w.body "payload" = i.prep.payload
  clean : SafeRequest (onWire lower depth w)
  outer : ∀ k, BodyCodec.normalizedName k ∈ requestKeys → BodyCodec.decode w.body k = none

theorem protected_wire (codec : BodyCodec.Codec c)
    (copy : Copied lower d fields i.prep.payload)
    (fee : BodyCodec.framed (i.writeFee i.prep.stable.fee))
    (sent : dispatch lower fields i = some (e, w)) : Protected lower d i e w := by
  unfold dispatch at sent
  split at sent
  · contradiction
  rename_i admitted
  have good := (request_accepted_iff _).mp (Bool.eq_false_iff.mpr admitted)
  have fragments : BodyCodec.Fragments i := ⟨copied_framed copy, fee⟩
  obtain ⟨_, _, sig, binding⟩ := BodyCodec.authenticated codec sent fragments
  have same : BodyCodec.decode w.body "payload" = i.prep.payload := by
    rw [← codec.fields]
    exact binding.payload
  refine ⟨⟨BodyCodec.delivery codec sent fragments, sig, rfl, rfl, rfl, binding⟩,
    same, ?_, BodyCodec.credentials_absent codec sent fragments⟩
  rw [← request_accepted_iff, onWire, same, copied_verdict copy]
  exact (request_accepted_iff _).mpr (selected_safe good)

/-- Any object member at any nesting depth, with its normalized key.
    A sibling may be another member or another element of an array. -/
inductive Occurs (key : String) (v : Tree) : Tree → Prop where
  | here {native rest} : Occurs key v (.entry key native v rest)
  | child {name native t rest} : Occurs key v t → Occurs key v (.entry name native t rest)
  | sibling {name native t rest} : Occurs key v rest → Occurs key v (.entry name native t rest)

variable {key name : String} {v : Tree}

theorem no_value (ok : SafeRequest t) (sensitive : key ∈ requestKeys)
    (member : Occurs key v t) : v = .null ∨ v = .text "" := by
  induction member with
  | here => rw [SafeRequest] at ok; exact ok.1 sensitive
  | child _ ih => rw [SafeRequest] at ok; exact ih ok.2.1
  | sibling _ ih => rw [SafeRequest] at ok; exact ih ok.2.2

theorem blocked (i : Input c) (sensitive : key ∈ requestKeys)
    (member : Occurs key v (request lower fields))
    (nonblank : ¬ (v = .null ∨ v = .text "")) :
    dispatch lower fields i = none := by
  unfold dispatch
  split
  · rfl
  · rename_i admitted
    exact False.elim (nonblank (no_value ((request_accepted_iff _).mp
      (Bool.eq_false_iff.mpr admitted)) sensitive member))

/-- Alias coverage includes arbitrary ASCII case choices and any number
    of characters removed by the ASCII projection after lowercasing. -/
theorem Protected.alias (h : Protected lower d i e w) (sensitive : key ∈ requestKeys)
    (spelling : FieldNames.Spelling key.toList (lower name).toList)
    (member : Occurs (classify lower name) v (onWire lower d w)) :
    v = .null ∨ v = .text "" := by
  have known : key ∈ FieldNames.names := by simp [FieldNames.names, sensitive]
  have same : classify lower name = key := FieldNames.normalized known spelling
  rw [same] at member
  exact no_value h.clean sensitive member

open Privacy (Sink Clean sanitize)

/-- Unlike the gate, the display filters also remove classified names
    whose values are null or empty strings. -/
theorem display_excludes {sink : Sink} (browser : sink = .console ∨ sink = .trader)
    (sensitive : key ∈ requestKeys) (tree : Tree) :
    ¬ Occurs key v (sanitize sink tree) := by
  have remove {u : Tree} (found : Occurs key v u) (clean : Clean sink u) : False := by
    induction found with
    | @here native rest =>
      rw [Clean] at clean
      have hide := Privacy.hide_credentials sink key native sensitive
        (by rcases browser with rfl | rfl <;> simp)
      have denied := clean.1 hide
      exact browser.elim denied.1 denied.2.1
    | child _ ih => rw [Clean] at clean; exact ih clean.2.1
    | sibling _ ih => rw [Clean] at clean; exact ih clean.2.2
  exact fun found => remove found (Privacy.sanitized_clean sink tree)

/-- An observer needs only the body and account-authentication headers.
    Applying either browser display filter to that payload also removes
    the classified names. No display step is needed for the send guarantee. -/
theorem Protected.packet (h : Protected lower d i e w) (sensitive : key ∈ requestKeys) :
    let payload := decoded lower d
      (BrowserTransport.observe (BrowserDisclosure.transport w)).1.payload
    (∀ value, Occurs key value payload → value = .null ∨ value = .text "") ∧
    (∀ sink, sink = .console ∨ sink = .trader →
      ∀ value, ¬ Occurs key value (sanitize sink payload)) :=
  ⟨fun _ hit => no_value h.clean sensitive hit,
    fun _ browser _ => display_excludes browser sensitive _⟩

end SoraSwap.NestedDisclosure
