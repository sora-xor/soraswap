/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FieldNames

/-!
Console and trader access logs. The scanner processes the whole formatted
message after the first, userinfo substitution. Its correctness theorem
uses a well-formed query, a public prefix without query separators, and
a public tail starting at a value boundary. The URI match partition,
nested match groups, parsed user information and UTF-8 error recovery
come from the host. Values under sensitive names need no nested matches.
-/
namespace SoraSwap.AccessLog
open Privacy.Source

abbrev Text := List Char

namespace Projection

def limit : Nat := 256

def space (c : Char) : Bool :=
  [9, 10, 11, 12, 13, 28, 29, 30, 31, 32, 133, 160, 5760, 8192, 8193, 8194, 8195,
   8196, 8197, 8198, 8199, 8200, 8201, 8202, 8232, 8233, 8239, 8287, 12288].contains c.toNat

def lower (c : Char) :=
  if c.toNat = 304 then 'i' else if c.toNat = 8490 then 'k' else c.toLower

def normalize (s : String) :=
  FieldNames.project (String.ofList (s.toList.map lower))

def sensitive (s : String) := requestKeys.contains (normalize s)

def hex (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else none

def unquote : Text → List UInt8
  | [] => []
  | '+' :: rest => 32 :: unquote rest
  | '%' :: a :: b :: rest =>
    match hex a, hex b with
    | some hi, some lo => (16 * hi + lo).toUInt8 :: unquote rest
    | _, _ => 37 :: unquote (a :: b :: rest)
  | c :: rest => (String.singleton c).toUTF8.data.toList ++ unquote rest

structure Matches where
  urls : List (String × String)
  assignments : List String
  freeform : List String
  flags : List String

structure Host where
  repair : List UInt8 → String
  matchesOf : String → Matches

def decode (h : Host) (s : String) :=
  let bytes := unquote s.toList
  match String.fromUTF8? ⟨bytes.toArray⟩ with
  | some text => text
  | none => h.repair bytes

def nested (h : Host) (raw : String) :=
  let text := decode h raw
  let m := h.matchesOf text
  !text.isEmpty && (m.urls.any (fun (u, p) => !u.isEmpty || !p.isEmpty) ||
    m.assignments.any sensitive || m.freeform.any sensitive || m.flags.any sensitive)

structure Field where
  key : String
  value : String
  deriving DecidableEq

def hidden (h : Host) (f : Field) := sensitive (decode h f.key) || nested h f.value

inductive Release
  | redacted
  | truncated (length : Nat)
  | clear (value : String)
  deriving DecidableEq

def release (h : Host) (f : Field) :=
  if hidden h f then Release.redacted
  else if f.value.length > limit then .truncated f.value.length
  else .clear f.value

def render : Release → String
  | .redacted => "[redacted]"
  | .truncated n => "[truncated:" ++ toString n ++ "]"
  | .clear s => s

def visible (h : Host) (f : Field) : Field := ⟨f.key, render (release h f)⟩

def separator (c : Char) := c == '?' || c == '&'
def inValue (c : Char) := c != '&' && !space c && c != '"'
def inKey (c : Char) := c != '=' && inValue c

inductive Cursor
  | plain
  | key (sep : Char) (rev : Text)
  | value (sep : Char) (key : String) (rev : Text)

def pair (sep : Char) (f : Field) : Text := sep :: f.key.toList ++ '=' :: f.value.toList

def emit (h : Host) : Cursor → Text
  | .plain => []
  | .key sep rev => sep :: rev.reverse
  | .value sep name rev => pair sep (visible h ⟨name, String.ofList rev.reverse⟩)

def scan (h : Host) (state : Cursor) : Text → Text
  | [] => emit h state
  | c :: rest =>
    let again := fun _ : Unit =>
      if separator c then scan h (.key c []) rest else c :: scan h .plain rest
    match state with
    | .plain => again ()
    | .key sep rev =>
      if c = '=' ∧ rev ≠ [] then scan h (.value sep (String.ofList rev.reverse) []) rest
      else if inKey c then scan h (.key sep (c :: rev)) rest
      else emit h state ++ again ()
    | .value sep name rev =>
      if inValue c then scan h (.value sep name (c :: rev)) rest
      else emit h state ++ again ()

inductive Part
  | text (s : String)
  | userinfo (scheme credentials : String)

def scrub (parts : List Part) : Text :=
  parts.flatMap fun part => match part with
  | .text s => s.toList
  | .userinfo scheme _ => (scheme ++ "[redacted]@").toList

inductive Handler
  | console | trader

def write (handler : Handler) (client : String) (body : Text) :=
  let tag := match handler with
    | .console => "[contract-console] "
    | .trader => "[trader-ui] "
  tag ++ client ++ " - " ++ String.ofList body ++ "\n"

def log (h : Host) (handler : Handler) (client : String) (parts : List Part) :=
  write handler client (scan h .plain (scrub parts))

end Projection
open Projection

variable {h : Host} {f : Field} {xs ys : Text} {c sep : Char}

theorem clear_iff (h : Host) (f : Field) (v : String) :
    release h f = .clear v ↔
      normalize (decode h f.key) ∉ requestKeys ∧ nested h f.value = false ∧
      f.value.length ≤ limit ∧ f.value = v := by
  simp [release, hidden, sensitive]
  grind

theorem direct (classified : normalize (decode h f.key) ∈ requestKeys) (replacement : String) :
    release h { f with value := replacement } = .redacted := by
  have key : sensitive (decode h f.key) := List.contains_iff_mem.mpr classified
  simp [release, hidden, key]

theorem spelling {key : String} (known : key ∈ requestKeys)
    (alias : FieldNames.Spelling key.toList ((decode h f.key).toList.map lower))
    (replacement : String) : release h { f with value := replacement } = .redacted := by
  apply direct
  have allowed : key ∈ FieldNames.names := by simp [FieldNames.names, known]
  have same : normalize (decode h f.key) = key :=
    FieldNames.normalized allowed (by simpa using alias)
  exact same.symm ▸ known

theorem truncated_iff (h : Host) (f : Field) (n : Nat) :
    release h f = .truncated n ↔ hidden h f = false ∧ limit < f.value.length ∧ f.value.length = n := by
  unfold release
  split <;> simp [*] <;> split <;> simp [*]

theorem bounded (h : Host) (f : Field) : (visible h f).value = f.value ∨
    (visible h f).value = "[redacted]" ∨
    (f.value.length > limit ∧ (visible h f).value = "[truncated:" ++ toString f.value.length ++ "]") := by
  unfold visible release
  split
  · exact .inr (.inl rfl)
  · split
    · exact .inr (.inr ⟨by assumption, rfl⟩)
    · exact .inl rfl

def Signal (m : Matches) :=
  (∃ u p, (u, p) ∈ m.urls ∧ (u ≠ "" ∨ p ≠ "")) ∨
  ∃ key, key ∈ m.assignments ++ m.freeform ++ m.flags ∧ normalize key ∈ requestKeys

theorem hidden_iff (h : Host) (f : Field) :
    release h f = .redacted ↔ normalize (decode h f.key) ∈ requestKeys ∨
      (decode h f.value ≠ "" ∧ Signal (h.matchesOf (decode h f.value))) := by
  have empty (s : String) : s.isEmpty = false ↔ s ≠ "" := by simp
  have groups (m : Matches) :
      (m.assignments ++ m.freeform ++ m.flags).any sensitive =
        (m.assignments.any sensitive || m.freeform.any sensitive || m.flags.any sensitive) := by
    simp [List.any_append, Bool.or_assoc]
  have signal (m : Matches) : Signal m ↔
      (m.urls.any (fun (u, p) => !u.isEmpty || !p.isEmpty) ||
        m.assignments.any sensitive || m.freeform.any sensitive || m.flags.any sensitive) = true := by
    rw [Bool.or_assoc, Bool.or_assoc, ← Bool.or_assoc (m.assignments.any sensitive), ← groups]
    simp only [Signal, Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true', empty,
      Prod.exists, sensitive, List.contains_iff_mem]
  have redact : release h f = .redacted ↔ hidden h f := by
    unfold release
    split <;> simp [*] <;> split <;> simp
  rw [redact, signal]
  simp [hidden, nested, sensitive]

def Legal (f : Field) :=
  f.key.toList ≠ [] ∧ (∀ c ∈ f.key.toList, inKey c) ∧ (∀ c ∈ f.value.toList, inValue c)

def Boundary : Text → Prop
  | [] => True
  | c :: _ => inValue c = false

theorem prefix_scan (h : Host) (ys : Text) (plain : ∀ c ∈ xs, separator c = false) :
    scan h .plain (xs ++ ys) = xs ++ scan h .plain ys := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    have ordinary := plain c (List.mem_cons_self)
    rw [List.cons_append, scan]
    simp only [ordinary, Bool.false_eq_true, ite_false, List.cons_append]
    rw [ih (fun j seen => plain j (List.mem_cons_of_mem _ seen))]

private theorem key_scan (h : Host) (sep : Char) (rev ys : Text)
    (legal : ∀ c ∈ xs, inKey c) :
    scan h (.key sep rev) (xs ++ ys) = scan h (.key sep (xs.reverse ++ rev)) ys := by
  induction xs generalizing rev with
  | nil => rfl
  | cons c cs ih =>
    have ordinary := legal c List.mem_cons_self
    have notEq : c ≠ '=' := by
      intro eq
      simp [eq, inKey] at ordinary
    rw [List.cons_append, scan]
    simp only [notEq, false_and, ite_false, ordinary, ite_true, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    exact ih _ (fun j seen => legal j (List.mem_cons_of_mem _ seen))

private theorem value_scan (h : Host) (sep : Char) (name : String) (rev ys : Text)
    (legal : ∀ c ∈ xs, inValue c) :
    scan h (.value sep name rev) (xs ++ ys) =
      scan h (.value sep name (xs.reverse ++ rev)) ys := by
  induction xs generalizing rev with
  | nil => rfl
  | cons c cs ih =>
    have ordinary := legal c List.mem_cons_self
    rw [List.cons_append, scan]
    simp only [ordinary, ite_true, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih _ (fun j seen => legal j (List.mem_cons_of_mem _ seen))

private theorem boundary_scan (h : Host) (sep : Char) (name : String) (rev : Text)
    (bound : Boundary ys) :
    scan h (.value sep name rev) ys =
      emit h (.value sep name rev) ++ scan h .plain ys := by
  cases ys with
  | nil => simp [scan, emit]
  | cons c cs =>
    change inValue c = false at bound
    simp only [scan, bound, Bool.false_eq_true, ite_false]

theorem field_scan (h : Host) (first : separator sep) (legal : Legal f) (bound : Boundary ys) :
    scan h .plain (pair sep f ++ ys) = pair sep (visible h f) ++ scan h .plain ys := by
  obtain ⟨key, name, value⟩ := legal
  have nonempty : f.key.toList.reverse ≠ [] := by simpa using key
  unfold pair
  rw [List.append_assoc, List.cons_append, scan]
  simp only [first, ite_true]
  rw [key_scan _ _ _ _ name, List.append_nil, List.cons_append, scan]
  simp only [nonempty, ne_eq, not_false_eq_true, and_self, ite_true, List.reverse_reverse,
    String.ofList_toList]
  rw [value_scan _ _ _ _ _ value, List.append_nil, boundary_scan _ _ _ _ bound]
  simp [emit, pair]

def wire (sep : Char) : List Field → Text
  | [] => []
  | f :: rest => pair sep f ++ wire '&' rest

theorem query_scan (h : Host) (fs : List Field) (first : separator sep)
    (legal : ∀ f ∈ fs, Legal f) (bound : Boundary ys) :
    scan h .plain (wire sep fs ++ ys) =
      wire sep (fs.map (visible h)) ++ scan h .plain ys := by
  induction fs generalizing sep with
  | nil => rfl
  | cons f fs ih =>
    have tail : Boundary (wire '&' fs ++ ys) := by
      cases fs with
      | nil => exact bound
      | cons => rfl
    rw [wire, List.append_assoc, field_scan h first (legal _ List.mem_cons_self) tail,
      ih (sep := '&') (by decide) (fun j seen => legal j (List.mem_cons_of_mem _ seen))]
    simp [wire]

structure Request where
  handler : Handler
  client : String
  front : List Part
  fields : List Field
  tail : List Part

def WellFormed (r : Request) :=
  (∀ c ∈ scrub r.front, separator c = false) ∧
  (∀ f ∈ r.fields, Legal f) ∧ Boundary (scrub r.tail)

def record (h : Host) (r : Request) :=
  log h r.handler r.client (r.front ++ [.text (String.ofList (wire '?' r.fields))] ++ r.tail)

structure Public where
  handler : Handler
  client : String
  front : Text
  fields : List Field
  tail : Text

def view (h : Host) (r : Request) : Public :=
  ⟨r.handler, r.client, scrub r.front, r.fields.map (visible h), scan h .plain (scrub r.tail)⟩

def line (p : Public) := write p.handler p.client (p.front ++ wire '?' p.fields ++ p.tail)

/-- Every raw scanner result for this grammar factors through the public
    metadata and each individual release. Duplicates stay in position. -/
theorem projection (h : Host) (r : Request) (valid : WellFormed r) :
    record h r = line (view h r) := by
  have parts : scrub (r.front ++ [.text (String.ofList (wire '?' r.fields))] ++ r.tail) =
      scrub r.front ++ wire '?' r.fields ++ scrub r.tail := by simp [scrub]
  unfold record log
  rw [parts, List.append_assoc, prefix_scan h _ valid.1, query_scan h _ (by decide) valid.2.1 valid.2.2]
  simp [line, view]

/-- A changed length of a sensitive query value is private. For long
    unclassified values the exact character count remains public. -/
def Change (h : Host) (a b : Field) :=
  a.key = b.key ∧ (a.value = b.value ∨ normalize (decode h a.key) ∈ requestKeys ∨
    (nested h a.value ∧ nested h b.value) ∨
    (nested h a.value = false ∧ nested h b.value = false ∧
      a.value.length > limit ∧ a.value.length = b.value.length))

theorem changed {a b : Field} (same : Change h a b) : visible h a = visible h b := by
  obtain ⟨key, change⟩ := same
  unfold visible
  rw [← key]
  rcases change with eq | classified | ⟨x, y⟩ | ⟨x, y, long, len⟩
  · simp [release, hidden, key, eq]
  · have hiddenKey : sensitive (decode h a.key) := List.contains_iff_mem.mpr classified
    simp [release, hidden, ← key, hiddenKey]
  · simp [release, hidden, x, y]
  · have other : b.value.length > limit := len ▸ long
    simp [release, hidden, key, x, y, other, len]

inductive Changes (h : Host) : List Field → List Field → Prop where
  | nil : Changes h [] []
  | cons {a b : Field} {xs ys : List Field} (v : Change h a b) (tail : Changes h xs ys) :
      Changes h (a :: xs) (b :: ys)

theorem fields {a b : List Field} (same : Changes h a b) :
    a.map (visible h) = b.map (visible h) := by
  induction same with
  | nil => rfl
  | cons change _ ih => simp [changed change, ih]

def replace (edit : String → String) : Part → Part
  | .text text => .text text
  | .userinfo scheme who => .userinfo scheme (edit who)

theorem userinfo (parts : List Part) (edit : String → String) :
    scrub (parts.map (replace edit)) = scrub parts := by
  induction parts with
  | nil => rfl
  | cons x xs ih =>
    unfold scrub at ih ⊢
    cases x <;> simp only [List.map_cons, List.flatMap_cons, replace, ih]

/-- Neither the masked fields nor URI credentials can affect the log
    bytes for either handler. Public fields and the match partition are
    fixed. This also covers changes to the order of hidden values under
    identical repeated keys. -/
theorem noninterference {r : Request} {other : List Field} (valid : WellFormed r)
    (legal : ∀ f ∈ other, Legal f) (change : Changes h r.fields other)
    (edit : String → String) :
    record h { r with
      front := r.front.map (replace edit), tail := r.tail.map (replace edit), fields := other } = record h r := by
  have new : WellFormed { r with
      front := r.front.map (replace edit), tail := r.tail.map (replace edit), fields := other } := by
    simp only [WellFormed, userinfo]
    exact ⟨valid.1, legal, valid.2.2⟩
  rw [projection h _ new, projection h r valid]
  simp [view, userinfo, fields change]

theorem history (h : Host) (a b : List Request)
    (okA : ∀ r ∈ a, WellFormed r) (okB : ∀ r ∈ b, WellFormed r)
    (same : a.map (view h) = b.map (view h)) :
    a.map (record h) = b.map (record h) := by
  have publicOutput (xs : List Request) (ok : ∀ r ∈ xs, WellFormed r) :
      xs.map (record h) = (xs.map (view h)).map line := by
    rw [List.map_map]
    exact List.map_congr_left (fun r seen => projection h r (ok r seen))
  rw [publicOutput _ okA, publicOutput _ okB, same]

def substitute (h : Host) (change : Field → String) (f : Field) :=
  if sensitive (decode h f.key) then { f with value := change f } else f

def revise (h : Host) (change : Field → String) (edit : String → String) (r : Request) :=
  { r with
    front := r.front.map (replace edit)
    fields := r.fields.map (substitute h change)
    tail := r.tail.map (replace edit) }

/-- Change every classified value to any legal raw query value,
    independently of its previous length and content. The same URI
    userinfo spans must still apply. -/
theorem classified {r : Request} (valid : WellFormed r)
    (change : Field → String) (edit : String → String)
    (encoded : ∀ f ∈ r.fields, sensitive (decode h f.key) →
      ∀ c ∈ (change f).toList, inValue c) :
    record h (revise h change edit r) = record h r := by
  have legal : ∀ f ∈ r.fields.map (substitute h change), Legal f := by
    intro f found
    obtain ⟨old, seen, rfl⟩ := List.mem_map.mp found
    have accepted := valid.2.1 _ seen
    unfold substitute
    split
    · exact ⟨accepted.1, accepted.2.1, encoded _ seen (by assumption)⟩
    · exact accepted
  have same (xs : List Field) : Changes h xs (xs.map (substitute h change)) := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      refine .cons ?_ ih
      unfold substitute
      split
      · rename_i secret
        rw [sensitive, List.contains_iff_mem] at secret
        exact ⟨rfl, .inr (.inl secret)⟩
      · exact ⟨rfl, .inl rfl⟩
  exact noninterference valid legal (same _) edit

theorem classified_history (rs : List Request) (valid : ∀ r ∈ rs, WellFormed r)
    (change : Request → Field → String) (edit : Request → String → String)
    (encoded : ∀ r ∈ rs, ∀ f ∈ r.fields, sensitive (decode h f.key) →
      ∀ c ∈ (change r f).toList, inValue c) :
    (rs.map fun r => revise h (change r) (edit r) r).map (record h) = rs.map (record h) := by
  rw [List.map_map]
  exact List.map_congr_left fun r seen =>
    classified (valid r seen) _ _ (encoded r seen)

end SoraSwap.AccessLog
