/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ResponseTokens
import SoraSwap.OutputEscapes

/-!
The upstream response policy after JSON decoding. Request keys use the
existing normalized projection. Reply keys keep their original spelling.
The result is parametric in both the token encoders and the actual decoded
tree, without assuming that any JSON escape spelling is canonical.
-/
namespace SoraSwap.DecodedReply

open ResponseTokens Privacy

-- Objects and arrays are represented by sibling chains ending in other.
-- Other also denotes a scalar without text or no decoded result.
inductive Json where
  | other
  | text (s : String)
  | field (key : String) (value rest : Json)
  | item (value rest : Json)
  deriving DecidableEq, Repr

def strings : Json → List String
  | .other => []
  | .text s => [s]
  | .field key value rest => key :: (strings value ++ strings rest)
  | .item value rest => strings value ++ strings rest

-- The pair hook produces a list [key, value, ...] before any duplicate
-- is overwritten. The display decoder assigns fields in source order,
-- retaining the position of the first occurrence of each name.
def pairTree : Json → Json
  | .other => .other
  | .text s => .text s
  | .field key value rest => .item (.text key) (.item (pairTree value) (pairTree rest))
  | .item value rest => .item (pairTree value) (pairTree rest)

def assign (key : String) (value : Json) : Json → Json
  | .field k old rest =>
    if key = k then .field k value rest else .field k old (assign key value rest)
  | _ => .field key value .other

def accumulate : Json → Json → Json
  | .other, acc => acc
  | .text s, _ => .text s
  | .field key value rest, acc => accumulate rest (assign key (accumulate value .other) acc)
  | .item value rest, _ => .item (accumulate value .other) (accumulate rest .other)

def collapse (j : Json) := accumulate j .other

def blocked (c : Codecs) (auth : Auth) (hs : Headers) (payload : Tree)
    (body : String) (contentType : Option String) (decoded : Json) :=
  suppressedReply c auth hs payload body contentType ||
    (strings decoded).any (suppressed c auth hs payload)

-- Head of the list is top of the stack. A dictionary appends each
-- value, then its key. A list appends its elements in iteration order.
def push : Json → List Json → List Json
  | .other, pending => pending
  | .text s, pending => .text s :: pending
  | .field key value rest, pending => push rest (.text key :: value :: pending)
  | .item value rest, pending => push rest (value :: pending)

def scan (hit : String → Bool) : Nat → List Json → Option Bool
  | _, [] => some false
  | 0, _ :: _ => none
  | n+1, .other :: pending => scan hit n pending
  | n+1, .text s :: pending => if hit s then some true else scan hit n pending
  | n+1, .field key value rest :: pending => scan hit n (push rest (.text key :: value :: pending))
  | n+1, .item value rest :: pending => scan hit n (push rest (value :: pending))

-- A proof bound on stack pops. The Python loop has no fuel parameter.
def weight : Json → Nat
  | .other | .text _ => 1
  | .field _ value rest => 2 + weight value + weight rest
  | .item value rest => 1 + weight value + weight rest

def cost : List Json → Nat
  | [] => 0
  | j :: js => weight j + cost js

private theorem push_cost (j : Json) (p : List Json) :
    cost (push j p) ≤ weight j + cost p := by
  induction j generalizing p with
  | other | text => simp [push,weight,cost]
  | field k v r _ ih =>
    have h := ih (.text k :: v :: p)
    simp only [push,weight,cost] at h ⊢
    omega
  | item v r _ ih =>
    have h := ih (v :: p)
    simp only [push,weight,cost] at h ⊢
    omega

def pendingHit (hit : String → Bool) : List Json → Bool
  | [] => false
  | j :: js => (strings j).any hit || pendingHit hit js

private theorem push_hit (hit : String → Bool) (j : Json) (p : List Json) :
    pendingHit hit (push j p) = ((strings j).any hit || pendingHit hit p) := by
  induction j generalizing p with
  | other | text => simp [push,pendingHit,strings]
  | field k v r _ ih =>
    simp [push,ih,pendingHit,strings,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm]
  | item v r _ ih =>
    simp [push,ih,pendingHit,strings,Bool.or_assoc,Bool.or_comm]

theorem scan_eq (hit : String → Bool) (p : List Json) (n : Nat) (bound : cost p ≤ n) :
    scan hit n p = some (pendingHit hit p) := by
  induction n generalizing p with
  | zero =>
    cases p with
    | nil => rfl
    | cons x xs => cases x <;> simp [cost,weight] at bound
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons x xs =>
      rw [cost] at bound
      cases x with
      | other =>
        rw [weight] at bound
        simp [scan,pendingHit,strings,ih xs (by omega)]
      | text s =>
        rw [weight] at bound
        cases h : hit s <;> simp [scan,pendingHit,strings,h,ih xs (by omega)]
      | field k v r =>
        rw [weight] at bound
        have h := push_cost r (.text k :: v :: xs)
        simp only [cost,weight] at h
        rw [scan,ih _ (by omega),push_hit]
        simp [pendingHit,strings,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm]
      | item v r =>
        rw [weight] at bound
        have h := push_cost r (v :: xs)
        simp only [cost] at h
        rw [scan,ih _ (by omega),push_hit]
        simp [pendingHit,strings,Bool.or_assoc,Bool.or_comm]

theorem iterative (hit : String → Bool) (decoded : Json) :
    scan hit (weight decoded) [decoded] = some ((strings decoded).any hit) := by
  rw [scan_eq hit _ _ (by simp [cost])]
  simp [pendingHit]

-- A key or text leaf may be arbitrarily deep and need not belong to
-- any classified field. This relation is independent of traversal order.
inductive Occurs (s : String) : Json → Prop
  | value : Occurs s (.text s)
  | key {v r} : Occurs s (.field s v r)
  | member {k v r} : Occurs s v → Occurs s (.field k v r)
  | sibling {k v r} : Occurs s r → Occurs s (.field k v r)
  | element {v r} : Occurs s v → Occurs s (.item v r)
  | later {v r} : Occurs s r → Occurs s (.item v r)

theorem strings_iff (s : String) (j : Json) : s ∈ strings j ↔ Occurs s j := by
  constructor
  · induction j with
    | other => simp [strings]
    | text v =>
      intro h
      have eq := List.mem_singleton.mp h
      cases eq
      exact .value
    | field k v r hv hr =>
      simp only [strings,List.mem_cons,List.mem_append]
      rintro (rfl | h | h)
      · exact .key
      · exact .member (hv h)
      · exact .sibling (hr h)
    | item v r hv hr =>
      simp only [strings,List.mem_append]
      exact fun h => h.elim (fun a => .element (hv a)) (fun b => .later (hr b))
  · intro h
    induction h <;> simp_all [strings]

def VisibleText (body : String) (contentType : Option String) (decoded : Json) (s : String) :=
  s = body ∨ s = contentType.getD "" ∨ Occurs s decoded

abbrev Contains (s token : String) := List.IsInfix token.toList s.toList

theorem released_iff (c : Codecs) (auth : Auth) (hs : Headers) (payload : Tree)
    (body : String) (contentType : Option String) (decoded : Json) :
    blocked c auth hs payload body contentType decoded = false ↔
      ∀ seed, Origin c auth hs payload seed → ∀ token ∈ forms c seed, token ≠ "" →
        ∀ s, VisibleText body contentType decoded s → ¬ Contains s token := by
  have checked : blocked c auth hs payload body contentType decoded =
      (body :: contentType.getD "" :: strings decoded).any (suppressed c auth hs payload) := by
    simp [blocked,suppressedReply,Bool.or_assoc]
  rw [checked,List.any_eq_false]
  simp only [List.mem_cons,strings_iff,Bool.not_eq_true]
  constructor
  · exact fun h seed source token form ne s visible =>
      (ResponseTokens.released_iff c auth hs payload s).mp (h s visible) seed source token form ne
  · exact fun h s visible => (ResponseTokens.released_iff c auth hs payload s).mpr
      (fun seed source token form ne => h seed source token form ne s visible)

-- Dictionary selectors are exact and case-sensitive, after JSON parsing.
def lookup (key : String) : Json → Option Json
  | .field k value rest => if key = k then some value else lookup key rest
  | _ => none

def select (j : Json) : List String → Option Json
  | [] => some j
  | k :: ks => (lookup k j).bind fun child => select child ks

def trim (space : Char → Bool) (s : String) : String :=
  String.ofList (((s.toList.dropWhile space).reverse.dropWhile space).reverse)

def nonblank (space : Char → Bool) (j : Json) (path : List String) : Option String := do
  let .text s ← select j path | none
  let v := trim space s
  if v.isEmpty then none else some v

def errorPaths : List (List String) :=
  [["code"], ["error_code"], ["error","code"], ["error","error_code"]]

def errorCode (space : Char → Bool) (j : Json) (matched : Option String) :=
  (errorPaths.findSome? (nonblank space j)).or matched

def selected (space : Char → Bool) (j : Json) (matched : Option String) :=
  [errorCode space j matched,
   nonblank space j ["tx_hash_hex"],
   nonblank space j ["status","kind"]].filterMap id

def hit (ts : List String) (s : String) :=
  ts.any fun token => decide (Contains s token)

def gate (ts : List String) (body : String) (contentType : Option String)
    (decoded : Json) : Option Bool :=
  if ts.any (fun token => decide (Contains body token) ||
      decide (Contains (contentType.getD "") token)) then some true
  else if ts.isEmpty then some false
  else scan (hit ts) (weight decoded) [decoded]

def rawBytes (text : String) := text.toUTF8.data.toList

def escapedHit (ts : List String) (text : String) :=
  let decoded := OutputEscapes.decode (rawBytes text)
  ts.any fun token => decide (List.IsInfix (rawBytes token) decoded)

def wireGate (ts : List String) (body : String) (contentType : Option String)
    (decoded : Json) : Option Bool := do
  let prior ← gate ts body contentType decoded
  return prior || escapedHit ts body || escapedHit ts (contentType.getD "")

private theorem either (ts : List String) (body ct : String) :
    ts.any (fun token => decide (Contains body token) || decide (Contains ct token)) =
      (hit ts body || hit ts ct) := by
  apply Bool.eq_iff_iff.mpr
  simp only [hit,List.any_eq_true,Bool.or_eq_true]
  constructor
  · rintro ⟨x,mem,h|h⟩
    · exact .inl ⟨x,mem,h⟩
    · exact .inr ⟨x,mem,h⟩
  · rintro (⟨x,mem,h⟩|⟨x,mem,h⟩)
    · exact ⟨x,mem,.inl h⟩
    · exact ⟨x,mem,.inr h⟩

/-- Python may enumerate a set in any order. An early raw match always
    blocks, and skipping the decoded scan for an empty set is exact. -/
theorem short_circuit (c : Codecs) (auth : Auth) (hs : Headers) (payload : Tree)
    (body : String) (contentType : Option String) (decoded : Json) (ts : List String)
    (same : ∀ s, s ∈ ts ↔ s ∈ tokens c auth hs payload) :
    gate ts body contentType decoded =
      some (blocked c auth hs payload body contentType decoded) := by
  have eq : hit ts = suppressed c auth hs payload := by
    funext s
    apply Bool.eq_iff_iff.mpr
    simp only [hit,suppressed,Contains,List.any_eq_true,same]
  unfold gate blocked suppressedReply
  rw [either,← eq,iterative]
  cases ts with
  | nil => simp [hit]
  | cons t ts =>
    simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false]
    cases hit (t :: ts) body <;> cases hit (t :: ts) (contentType.getD "") <;> rfl

theorem trimmed (space : Char → Bool) (s : String) : Contains s (trim space s) := by
  have left := List.dropWhile_suffix (l := s.toList) space
  have right := (List.dropWhile_suffix (l := (s.toList.dropWhile space).reverse) space).reverse
  rw [List.reverse_reverse] at right
  simpa only [Contains,trim,String.toList_ofList] using right.isInfix.trans left.isInfix

private theorem lookup_occurs {j value : Json} {key s : String}
    (found : lookup key j = some value) (h : Occurs s value) :
    Occurs s j := by
  induction j with
  | field k v r _ ih =>
    rw [lookup] at found
    split at found
    · cases found
      exact .member h
    exact .sibling (ih found)
  | _ => simp [lookup] at found

theorem select_occurs {j value : Json} {path : List String} {s : String}
    (found : select j path = some value) (h : Occurs s value) :
    Occurs s j := by
  induction path generalizing j with
  | nil =>
    rw [select] at found
    cases found
    exact h
  | cons k rest ih =>
    rw [select,Option.bind_eq_some_iff] at found
    obtain ⟨child,field,sub⟩ := found
    exact lookup_occurs field (ih sub)

theorem nonblank_source {j : Json} {space : Char → Bool} {path : List String} {s : String}
    (found : nonblank space j path = some s) :
    ∃ raw, Occurs raw j ∧ Contains raw s ∧ s ≠ "" := by
  unfold nonblank at found
  cases sel : select j path with
  | none => simp [sel] at found
  | some v =>
    cases v with
    | text raw =>
      have src := select_occurs sel .value
      simp only [sel,bind,Option.bind] at found
      split at found
      · cases found
      · rename_i ok
        cases found
        exact ⟨raw,src,trimmed space raw,by simpa [String.isEmpty_iff] using ok⟩
    | _ => simp [sel] at found
/-- A single contiguous copy of text from the three reviewed sources. -/
def Copied (body : String) (contentType : Option String) (decoded : Json) (s : String) :=
  ∃ raw, VisibleText body contentType decoded raw ∧ Contains raw s

private theorem nonblank_copied {j : Json} {space : Char → Bool} {path : List String}
    {body s : String} {ct : Option String} (found : nonblank space j path = some s) :
    Copied body ct j s := by
  obtain ⟨raw,h,sub,_⟩ := nonblank_source found
  exact ⟨raw,.inr (.inr h),sub⟩

/-- The text regex fallback is only required to return a substring of the body. -/
theorem selected_source {body s : String} {contentType matched : Option String} {decoded : Json}
    {space : Char → Bool} (fallback : ∀ code, matched = some code → Contains body code)
    (found : s ∈ selected space decoded matched) :
    Copied body contentType decoded s := by
  obtain ⟨x,h,eq⟩ := List.mem_filterMap.mp found
  change x = some s at eq
  subst x
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h
  · have e := h.symm
    rw [errorCode,Option.or_eq_some_iff] at e
    rcases e with h|⟨_,h⟩
    · obtain ⟨_,_,_,_,f,_⟩ := List.findSome?_eq_some_iff.mp h
      exact nonblank_copied f
    · exact ⟨body,.inl rfl,fallback _ h⟩
  · exact nonblank_copied h.symm
  · exact nonblank_copied h.symm

theorem copy_safe {c : Codecs} {auth : Auth} {hs : Headers} {payload : Tree}
    {body seed token s : String} {contentType : Option String} {decoded : Json}
    (released : blocked c auth hs payload body contentType decoded = false)
    (copied : Copied body contentType decoded s) (src : Origin c auth hs payload seed)
    (form : token ∈ forms c seed) (ne : token ≠ "") :
    ¬ Contains s token := by
  obtain ⟨raw,visible,sub⟩ := copied
  have safe := (DecodedReply.released_iff _ _ _ _ _ _ _).mp released seed src token form ne raw visible
  exact fun found => safe (found.trans sub)

/-- Includes all three selected top-level strings under any whitespace predicate. -/
theorem selected_safe {c : Codecs} {auth : Auth} {hs : Headers} {payload : Tree}
    {ts : List String} {body seed token s : String} {contentType matched : Option String}
    {decoded : Json} {space : Char → Bool}
    (same : ∀ t, t ∈ ts ↔ t ∈ tokens c auth hs payload)
    (released : gate ts body contentType decoded = some false)
    (fallback : ∀ code, matched = some code → Contains body code)
    (found : s ∈ selected space decoded matched)
    (src : Origin c auth hs payload seed) (form : token ∈ forms c seed) (ne : token ≠ "") :
    ¬ Contains s token := by
  rw [short_circuit _ _ _ _ _ _ _ _ same, Option.some.injEq] at released
  exact copy_safe released (selected_source fallback found) src form ne

/-- Pair decoding preserves the sequence of all strings, even when the
    same name occurs twice or a whole object is overwritten. -/
theorem pairs (j : Json) : strings (pairTree j) = strings j := by
  induction j <;> simp_all [pairTree,strings]

/-- The scanner includes even the occurrences discarded by a dictionary. -/
theorem pair_gate {c : Codecs} {auth : Auth} {hs : Headers} {payload : Tree}
    {ts : List String} {body : String} {contentType : Option String} {j : Json}
    (same : ∀ t, t ∈ ts ↔ t ∈ tokens c auth hs payload) :
    gate ts body contentType (pairTree j) = some (blocked c auth hs payload body contentType j) := by
  rw [short_circuit _ _ _ _ _ _ _ _ same,blocked,pairs]
  rfl

theorem assigned (key name : String) (value acc : Json) :
    lookup name (assign key value acc) =
      if name = key then some value else lookup name acc := by
  induction acc with
  | other | item | text => simp [assign,lookup]
  | field k v r _ ih =>
    by_cases h : key = k
    · subst k
      by_cases e : name = key <;> simp [assign,lookup,e]
    · by_cases e : name = k
      · subst name
        simp [assign,lookup,h,Ne.symm h]
      · simp [assign,lookup,h,e,ih]

private theorem assign_mem {key s : String} {value acc : Json}
    (occ : s ∈ strings (assign key value acc)) :
    s = key ∨ s ∈ strings value ∨ s ∈ strings acc := by
  induction acc with
  | other | item | text =>
    simp only [assign,strings,List.append_nil,List.mem_cons] at occ
    exact occ.imp_right Or.inl
  | field k v r _ ih =>
    by_cases h : key = k
    · subst k
      simp only [assign,ite_true,strings,List.mem_cons,List.mem_append] at occ ⊢
      grind
    · simp only [assign,ite_eq_right h,strings,List.mem_cons,List.mem_append] at occ ⊢
      grind

private theorem accumulate_mem {s : String} {j acc : Json}
    (occ : s ∈ strings (accumulate j acc)) :
    s ∈ strings j ∨ s ∈ strings acc := by
  induction j generalizing acc with
  | other => exact Or.inr occ
  | text => exact Or.inl occ
  | item v r hv hr =>
    simp only [accumulate,strings,List.mem_append] at occ ⊢
    rcases occ with a|a
    · exact .inl (.inl (by simpa [strings] using hv a))
    · exact .inl (.inr (by simpa [strings] using hr a))
  | field k v r hv hr =>
    simp only [accumulate] at occ
    simp only [strings,List.mem_cons,List.mem_append]
    rcases hr occ with a|a
    · exact .inl (.inr (.inr a))
    rcases assign_mem a with b|b|b
    · exact .inl (.inl b)
    · exact .inl (.inr (.inl (by simpa [strings] using hv b)))
    · exact .inr b

theorem collapsed {j : Json} {s : String} (h : Occurs s (collapse j)) :
    Occurs s j := by
  apply (strings_iff _ _).mp
  have mem := (strings_iff _ _).mpr h
  unfold collapse at mem
  simpa [strings] using accumulate_mem mem

/-- Every string the display decoder can copy is covered, even if the
    gate and the display decoder treat duplicate object names differently. -/
theorem pair_safe {c : Codecs} {auth : Auth} {hs : Headers} {payload : Tree}
    {ts : List String} {body seed token s : String} {contentType : Option String}
    {j : Json} (same : ∀ t, t ∈ ts ↔ t ∈ tokens c auth hs payload)
    (released : gate ts body contentType (pairTree j) = some false)
    (copied : Copied body contentType (collapse j) s)
    (src : Origin c auth hs payload seed) (form : token ∈ forms c seed) (ne : token ≠ "") :
    ¬ Contains s token := by
  rw [pair_gate same, Option.some.injEq] at released
  obtain ⟨raw,visible,sub⟩ := copied
  apply copy_safe (decoded := j) released _ src form ne
  exact ⟨raw,visible.imp_right (fun h => h.imp_right collapsed),sub⟩

theorem selected_pairs {c : Codecs} {auth : Auth} {hs : Headers} {payload : Tree}
    {ts : List String} {body seed token s : String} {contentType matched : Option String}
    {j : Json} {space : Char → Bool}
    (same : ∀ t, t ∈ ts ↔ t ∈ tokens c auth hs payload)
    (released : gate ts body contentType (pairTree j) = some false)
    (fallback : ∀ code, matched = some code → Contains body code)
    (found : s ∈ selected space (collapse j) matched)
    (src : Origin c auth hs payload seed) (form : token ∈ forms c seed) (ne : token ≠ "") :
    ¬ Contains s token :=
  pair_safe same released (selected_source fallback found) src form ne

/-- Body and MIME parameters are separate wire fields. The byte check
    also applies to diagnostics that do not parse as JSON. -/
def Protected (body : String) (ct : Option String) (j : Json) (token : String) :=
  (∀ s, VisibleText body ct j s → ¬ Contains s token) ∧
    ∀ text ∈ [body,ct.getD ""], ¬ List.IsInfix (rawBytes token) (OutputEscapes.decode (rawBytes text))

theorem stages (ts : List String) (body : String) (ct : Option String) (j : Json) :
    wireGate ts body ct j = some false ↔
      gate ts body ct j = some false ∧
      ∀ token ∈ ts, ∀ text ∈ [body,ct.getD ""],
        ¬ List.IsInfix (rawBytes token) (OutputEscapes.decode (rawBytes text)) := by
  cases prior : gate ts body ct j with
  | none => simp [wireGate,prior]
  | some hit =>
    cases hit <;> simp [wireGate,prior,escapedHit,List.any_eq_false]
    grind

theorem wire_iff {c : Codecs} {auth : Auth} {hs : Headers} {payload : Tree}
    {ts : List String} {body : String} {ct : Option String} {j : Json}
    (same : ∀ t, t ∈ ts ↔ t ∈ tokens c auth hs payload) :
    wireGate ts body ct (pairTree j) = some false ↔
      ∀ seed, Origin c auth hs payload seed → ∀ t ∈ forms c seed, t ≠ "" →
        Protected body ct j t := by
  rw [stages,pair_gate same,Option.some.injEq,released_iff]
  constructor
  · rintro ⟨prior,additional⟩ seed src t form ne
    exact ⟨prior seed src t form ne, additional t
      ((same t).mpr ((tokens_iff ..).mpr ⟨ne,seed,src,form⟩))⟩
  · intro safe
    refine ⟨fun seed src t form ne => (safe seed src t form ne).1, ?_⟩
    intro t token
    obtain ⟨ne,seed,src,form⟩ := (tokens_iff ..).mp ((same t).mp token)
    exact (safe seed src t form ne).2

/-- A quoted sequence can end before a closing quote, including in an
    incomplete error body or a header parameter. Syntax beyond it is irrelevant. -/
theorem Protected.quoted {body text token : String} {ct : Option String} {j : Json}
    {wire plain : Bytes} (ok : Protected body ct j token) (field : text ∈ [body,ct.getD ""])
    (appears : List.IsInfix (34 :: wire) (rawBytes text))
    (encodes : OutputEscapes.Encoded wire plain) :
    ¬ List.IsInfix (rawBytes token) plain :=
  fun hit => ok.2 text field (hit.trans (OutputEscapes.quoted encodes _ appears))

theorem wire_selected {c : Codecs} {auth : Auth} {hs : Headers} {payload : Tree}
    {ts : List String} {body seed token s : String} {ct matched : Option String}
    {j : Json} {space : Char → Bool}
    (same : ∀ t, t ∈ ts ↔ t ∈ tokens c auth hs payload)
    (released : wireGate ts body ct (pairTree j) = some false)
    (fallback : ∀ code, matched = some code → Contains body code)
    (found : s ∈ selected space (collapse j) matched)
    (src : Origin c auth hs payload seed) (form : token ∈ forms c seed) (ne : token ≠ "") :
    ¬ Contains s token :=
  selected_pairs same ((stages ..).mp released).1 fallback found src form ne

end SoraSwap.DecodedReply
