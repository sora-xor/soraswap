/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DiagnosticText
import SoraSwap.SignerDiagnostics

/-!
The two path recognizers, POSIX basename, and literal checkout aliases in
redact_local_warning_paths. All paths are Unicode scalar strings. Unmatched
characters and filenames are public. A bare home directory under /Users
or /home projects to the fixed marker [user].
See WARNING_PATHS.md for conditional disclosure and the host boundary.
-/
namespace SoraSwap.WarningPaths

open DiagnosticText (Host Pass Piece rewritePath replacePath)
open SignerDiagnostics (Display Report Flags Outcome)
open Privacy (Secrets)
abbrev Text := List Char

namespace Projection

inductive Kind where
  | runtime | localPath
  deriving DecidableEq

def roots : Kind → List String
  | .runtime => ["/private/var/folders/", "/var/folders/", "/private/tmp/", "/tmp/"]
  | .localPath => ["/Users/", "/home/"]

def whitespace (x : Char) : Bool :=
  let n := x.toNat
  decide ((9 ≤ n ∧ n ≤ 13) ∨ (28 ≤ n ∧ n ≤ 32) ∨ (8192 ≤ n ∧ n ≤ 8202)) ||
    [133,160,5760,8232,8233,8239,8287,12288].contains n

def body (x : Char) : Bool :=
  !(whitespace x || ['"', ',', '}', ']'].contains x)

def boundary (prev : Option Char) : Bool :=
  !prev.any (fun x => x.isAlphanum || x == ':' || x == '/')

def matchesRoot (root : String) (xs : Text) : Bool :=
  root.toList.isPrefixOf xs && (xs.drop root.length).head?.any body

def selected (k : Kind) (prev : Option Char) (xs : Text) : Bool :=
  boundary prev && (roots k).any (fun r => matchesRoot r xs)

/-- Lexical POSIX Path.name on a reversed path. Ignore empty and "."
    components but keep "..". No filesystem or symlink resolution. -/
def lastPart : Text → Text
  | [] => []
  | '/' :: xs => lastPart xs
  | '.' :: '/' :: xs => lastPart xs
  | ['.'] => []
  | c :: cs => c :: cs.takeWhile (· != '/')

def basename (s : String) :=
  String.ofList (lastPart s.toList.reverse).reverse

def home (s : String) : Bool :=
  match (s.toList.splitOn '/').filter (fun part => part != [] && part != ['.']) with
  | [root,_] => s.toList.head? == some '/' && (root == "Users".toList || root == "home".toList)
  | _ => false

def visibleName (s : String) := if home s then "[user]" else basename s

def matched (c : Char) (cs : Text) := c :: cs.takeWhile body

/-- The preceding character for the next lookbehind belongs to the input.
    A successful match consumes its entire run up to the next delimiter. -/
def lex (k : Kind) : Nat → Option Char → Text → List Piece
  | 0, _, xs => [.gap (String.ofList xs)]
  | _+1, _, [] => []
  | n+1, prev, c :: cs =>
    if selected k prev (c :: cs) then
      let path := matched c cs
      .hit "" "" (String.ofList path) ::
        lex k n path.getLast? (cs.dropWhile body)
    else .gap (String.singleton c) :: lex k n (some c) cs

def scan (k : Kind) (s : String) := lex k (s.length + 1) none s.toList

def instantiate (h : Host) : Host :=
  { h with
    basename := visibleName
    scan := fun p x => match p with
      | .runtime => scan .runtime x
      | .localPath => scan .localPath x
      | _ => h.scan p x }

def stage : Kind → Pass
  | .runtime => .runtime
  | .localPath => .localPath

def scrub (h : Host) (k : Kind) (x : String) :=
  DiagnosticText.pass (instantiate h) (stage k) x

def runtime (h : Host) (x : String) := scrub h .runtime (h.paths x)

def warning (h : Host) (x : String) := scrub h .localPath (runtime h x)

def display (h : Host) (d : Display) : Display :=
  { d with warnings := fun xs => d.warnings (xs.map (warning h)) }

end Projection
open Projection

variable {k : Kind} {prev next : Option Char} {c d : Char} {cs ds xs ys : Text}
  {fuel spare : Nat} {h u : Host} {x y : String}

theorem selected_iff :
    selected k prev xs = true ↔ boundary prev = true ∧
      ∃ root ∈ roots k, ∃ first rest, xs = root.toList ++ first :: rest ∧ body first = true := by
  simp only [selected, Bool.and_eq_true, List.any_eq_true, matchesRoot,
    List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨ok, root, legal, ⟨suffix, rfl⟩, existsBody⟩
    rw [← String.length_toList, List.drop_left] at existsBody
    cases suffix with
    | nil => contradiction
    | cons a tail => exact ⟨ok,root,legal,a,tail,rfl,existsBody⟩
  · rintro ⟨ok,root,legal,a,tail,rfl,hit⟩
    refine ⟨ok,root,legal,⟨_,rfl⟩,?_⟩
    rw [← String.length_toList, List.drop_left]
    exact hit

private theorem tailPart (xs ys : Text) (nonempty : xs ≠ []) (dot : xs ≠ ['.'])
    (file : '/' ∉ xs) : lastPart (xs ++ '/' :: ys) = xs := by
  cases xs with
  | nil => contradiction
  | cons a rest =>
    have first : a ≠ '/' := by simp at file; exact Ne.symm file.1
    have kept : ∀ c ∈ rest, (c != '/') = true := by
      intro c mem
      exact bne_iff_ne.mpr (by rintro rfl; exact file (List.mem_cons_of_mem a mem))
    have done : (rest ++ '/' :: ys).takeWhile (· != '/') = rest := by
      rw [List.takeWhile_append_of_pos kept]
      simp
    rw [List.cons_append]
    by_cases period : a = '.'
    · subst a
      cases rest with
      | nil => contradiction
      | cons b rest =>
        have diff : b ≠ '/' := by intro e; apply file; simp [e]
        simp [lastPart, diff] at done ⊢
        exact done
    · simp [lastPart, period, done]

theorem basename_after (dir file : String) (present : file.toList ≠ [])
    (dot : file.toList ≠ ['.']) (single : '/' ∉ file.toList) :
    basename (dir ++ "/" ++ file) = file := by
  have keep : file.toList.reverse ≠ ['.'] := by
    intro bad
    have := congrArg List.reverse bad
    simp [dot] at this
  simp only [basename, String.toList_append, List.reverse_append]
  change String.ofList (lastPart (file.toList.reverse ++ '/' :: dir.toList.reverse)).reverse = _
  rw [tailPart _ _ (by simpa using present) keep (by simpa using single), List.reverse_reverse, String.ofList_toList]


private theorem bound (xs : Text) : (xs.dropWhile body).length ≤ xs.length :=
  (List.dropWhile_sublist body).length_le

/-- Scanning partitions the exact input, even when the next match changes
    length. The public plain characters are never silently discarded. -/
theorem lossless (k : Kind) (prev : Option Char) (xs : Text) (room : xs.length < fuel) :
    String.join ((lex k fuel prev xs).map (DiagnosticText.literal (stage k))) = String.ofList xs := by
  induction fuel generalizing prev xs with
  | zero => omega
  | succ n ih =>
    cases xs with
    | nil => simp [lex]
    | cons c cs =>
      have short : cs.length < n := Nat.lt_of_succ_lt_succ room
      rw [lex]
      split
      · have part := ih (matched c cs).getLast? (cs.dropWhile body)
          (Nat.lt_of_le_of_lt (bound cs) short)
        simp only [List.map_cons, String.join_cons, part]
        cases k <;>
          simp [stage, DiagnosticText.literal, matched, String.append_assoc, ← String.ofList_append,
            List.takeWhile_append_dropWhile]
      · rw [List.map_cons, String.join_cons, ih _ cs short]
        simp [DiagnosticText.literal]

/-- One certificate covers simultaneous edits of any number of matches.
    Lookbehind is evaluated separately on each original string. Every
    changed span must be selected and have the same visible name. -/
inductive Paired (k : Kind) : Option Char → Text → Option Char → Text → Prop
  | endOf (p q : Option Char) : Paired k p [] q []
  | plain {p q c xs ys} :
      selected k p (c :: xs) = false → selected k q (c :: ys) = false →
      Paired k (some c) xs (some c) ys → Paired k p (c :: xs) q (c :: ys)
  | path {p q a b xs ys} :
      selected k p (a :: xs) = true → selected k q (b :: ys) = true →
      visibleName (String.ofList (matched a xs)) = visibleName (String.ofList (matched b ys)) →
      Paired k (matched a xs).getLast? (xs.dropWhile body)
        (matched b ys).getLast? (ys.dropWhile body) →
      Paired k p (a :: xs) q (b :: ys)

theorem aligned (h : Host) (ok : Paired k prev xs next ys)
    (left : xs.length < fuel) (right : ys.length < spare) :
    DiagnosticText.Aligned (instantiate h) (stage k)
      (lex k fuel prev xs) (lex k spare next ys) := by
  induction ok generalizing fuel spare with
  | endOf =>
    cases fuel <;> cases spare <;> first | omega | exact .nil
  | plain x y _ ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      cases spare with
      | zero => omega
      | succ m =>
        simp only [lex, x, y, ite_false, Bool.false_eq_true]
        exact .keep _ (ih (Nat.lt_of_succ_lt_succ left) (Nat.lt_of_succ_lt_succ right))
  | @path _ _ _ _ a b x y leaf _ ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      cases spare with
      | zero => omega
      | succ m =>
        simp only [lex, x, y, ite_true]
        exact .path (by cases k <;> simp [stage]) leaf
          (ih (Nat.lt_of_le_of_lt (bound a) (Nat.lt_of_succ_lt_succ left))
              (Nat.lt_of_le_of_lt (bound b) (Nat.lt_of_succ_lt_succ right)))

/-- The text after either path callback depends on no other field of
    the diagnostic host, including its supplied captures and basename. -/
theorem scrubbed (ok : Paired k none x.toList none y.toList) :
    scrub h k x = scrub u k y := by
  have align := aligned h ok (fuel := x.length+1) (spare := y.length+1)
    (by rw [String.length_toList]; omega) (by rw [String.length_toList]; omega)
  have eq := congrArg String.join (DiagnosticText.replacements align)
  cases k <;> exact eq

theorem identical (k : Kind) (x : String) : scrub h k x = scrub u k x := by
  cases k <;> rfl

/-- Alias rewriting is literal and left-to-right. Only actually selected
    occurrences may be replaced in a comparison of two checkouts. -/
inductive AliasEdits (a b : Text) : Text → Text → Prop
  | done : AliasEdits a b [] []
  | plain {c : Char} {xs ys : Text} :
      a.isPrefixOf (c :: xs) = false → b.isPrefixOf (c :: ys) = false →
      AliasEdits a b xs ys → AliasEdits a b (c :: xs) (c :: ys)
  | replace {xs ys : Text} :
      a ≠ [] → b ≠ [] → AliasEdits a b xs ys → AliasEdits a b (a ++ xs) (b ++ ys)

private theorem rewrite_hit (key value rest : Text) (keyOk : key ≠ []) :
    rewritePath key value (fuel+1) (key ++ rest) =
      value ++ rewritePath key value fuel rest := by
  have found : key.isPrefixOf (key ++ rest) = true := List.isPrefixOf_iff_prefix.mpr ⟨_,rfl⟩
  cases key with
  | nil => contradiction
  | cons c cs =>
    simp only [List.cons_append] at found ⊢
    rw [rewritePath, ite_eq_left (by simp [found])]
    simp

private theorem alias_trace {a b : Text} (value : Text) (ok : AliasEdits a b xs ys)
    (left : xs.length ≤ fuel) (right : ys.length ≤ spare) :
    rewritePath a value fuel xs = rewritePath b value spare ys := by
  induction ok generalizing fuel spare with
  | done => cases fuel <;> cases spare <;> rfl
  | plain x y _ ih =>
    cases fuel with
    | zero => simp at left
    | succ n =>
      cases spare with
      | zero => simp at right
      | succ m =>
        rw [rewritePath, rewritePath, ite_eq_right (by simp [x]), ite_eq_right (by simp [y])]
        exact congrArg (List.cons _) (ih (Nat.le_of_succ_le_succ left) (Nat.le_of_succ_le_succ right))
  | replace x y _ ih =>
    have ha := List.length_pos_iff.mpr x
    have hb := List.length_pos_iff.mpr y
    rw [List.length_append] at left right
    cases fuel with
    | zero => omega
    | succ n =>
      cases spare with
      | zero => omega
      | succ m =>
        rw [rewrite_hit _ _ _ x, rewrite_hit _ _ _ y, ih (fuel := n) (spare := m) (by omega) (by omega)]

theorem aliases {a b : String} (value : String) (ok : AliasEdits a.toList b.toList x.toList y.toList) :
    replacePath x a value = replacePath y b value :=
  congrArg String.ofList (alias_trace (fuel := x.length) (spare := y.length) value.toList ok
    (by rw [String.length_toList]; omega) (by rw [String.length_toList]; omega))


def label : Kind → String
  | .runtime => "[runtime-path]/"
  | .localPath => "[local-path]/"

/-- One complete path, after preceding substitutions, exposes only its
    class and visible name. A final filename may itself be sensitive. -/
theorem whole_path (hit : selected k none x.toList = true) (allowed : ∀ a ∈ x.toList, body a = true) :
    scrub h k x = label k ++ visibleName x := by
  cases chars : x.toList with
  | nil =>
    have h₁ := selected_iff.mp hit
    obtain ⟨_, _, _, _, _, long, _⟩ := h₁
    simp [chars] at long
  | cons a rest =>
    have keep : ∀ a ∈ rest, body a = true := by
      intro u member
      apply allowed
      exact chars ▸ List.mem_cons_of_mem a member
    have take : rest.takeWhile body = rest := by
      simpa using List.takeWhile_append_of_pos (l₂ := []) keep
    have drop : rest.dropWhile body = [] := by
      simpa using List.dropWhile_append_of_pos (l₂ := []) keep
    have actual : String.ofList (a :: rest) = x := by rw [← chars, String.ofList_toList]
    have len := congrArg List.length chars
    rw [String.length_toList, List.length_cons] at len
    rw [chars] at hit
    have scanEq : scan k x = [.hit "" "" x] := by
      rw [scan, len, chars, lex, ite_eq_left hit]
      simp only [matched, take, drop, lex, actual]
    cases k <;>
      simp [scrub, stage, DiagnosticText.pass, instantiate, scanEq,
        DiagnosticText.render, DiagnosticText.hidden, label]

/-- A matched home directory reveals neither the username nor which
    of the recognized roots contained it. -/
theorem home_hidden (hit : selected .localPath none x.toList = true)
    (allowed : ∀ a ∈ x.toList, body a = true) (bare : home x = true) :
    scrub h .localPath x = "[local-path]/[user]" := by
  rw [whole_path hit allowed]
  simp [visibleName,bare,label]

theorem only_file {dir file : String} (present : file.toList ≠ [])
    (named : home (dir ++ "/" ++ file) = false)
    (dot : file.toList ≠ ['.']) (single : '/' ∉ file.toList)
    (hit : selected k none (dir ++ "/" ++ file).toList = true)
    (allowed : ∀ a ∈ (dir ++ "/" ++ file).toList, body a = true) :
    scrub h k (dir ++ "/" ++ file) = label k ++ file := by
  rw [whole_path hit allowed, visibleName, named]
  simp [basename_after _ _ present dot single]

def beforeParent (h : Host) (x : String) :=
  replacePath (replacePath x h.iroha "../iroha") h.repo h.repoName

/-- Each comparison uses the actual input to one pass. A chain allows
    simultaneous edits protected at different stages, including changes
    to checkout roots. Names left in plain text must remain public. -/
inductive Related : Host → String → Host → String → Prop where
  | parents {h u : Host} {x y : String} :
      AliasEdits h.parent.toList u.parent.toList
        (beforeParent h x).toList (beforeParent u y).toList → Related h x u y
  | runtime {h u : Host} {x y : String} :
      Paired .runtime none (h.paths x).toList none (u.paths y).toList → Related h x u y
  | localPath {h u : Host} {x y : String} :
      Paired .localPath none (runtime h x).toList none (runtime u y).toList → Related h x u y
  | chain {h u v : Host} {x y z : String} :
      Related h x u y → Related u y v z → Related h x v z

theorem noninterference (ok : Related h x u y) : warning h x = warning u y := by
  induction ok with
  | @parents h u x y ok =>
    have eq : h.paths x = u.paths y := aliases ".." ok
    unfold warning runtime
    rw [eq, identical (h := h) (u := u) .runtime, identical (h := h) (u := u) .localPath]
  | runtime ok =>
    unfold warning runtime
    rw [scrubbed (h := _) (u := _) ok]
    exact identical _ _
  | localPath ok => exact scrubbed ok
  | chain _ _ left right => exact left.trans right

theorem checkout {a b : Host} (names : a.repoName = b.repoName)
    (ok : AliasEdits a.repo.toList b.repo.toList
      (replacePath x a.iroha "../iroha").toList (replacePath y b.iroha "../iroha").toList) :
    beforeParent a x = beforeParent b y := by
  unfold beforeParent
  rw [names, aliases _ ok]

theorem sibling {a b : Host} (names : a.repoName = b.repoName) (repo : a.repo = b.repo)
    (ok : AliasEdits a.iroha.toList b.iroha.toList x.toList y.toList) :
    beforeParent a x = beforeParent b y := by
  unfold beforeParent
  rw [repo, names, aliases _ ok]

inductive Warnings (h u : Host) : List String → List String → Prop
  | nil : Warnings h u [] []
  | cons {x y : String} {xs ys : List String} :
      Related h x u y → Warnings h u xs ys → Warnings h u (x::xs) (y::ys)

/-- A changed checkout root is hidden even if it contains a private
    username, provided the repository name is public and the final parent
    pass selects the same remaining alias sites. -/
theorem relocated (names : h.repoName = u.repoName)
    (edits : AliasEdits h.repo.toList u.repo.toList
      (replacePath x h.iroha "../iroha").toList (replacePath y u.iroha "../iroha").toList)
    (rest : AliasEdits h.parent.toList u.parent.toList
      (beforeParent u y).toList (beforeParent u y).toList) :
    warning h x = warning u y := by
  apply noninterference
  apply Related.parents
  rw [checkout names edits]
  exact rest

theorem warning_list {xs ys : List String} (ok : Warnings h u xs ys) :
    xs.map (warning h) = ys.map (warning u) := by
  induction ok with
  | nil => simp only [List.map_nil]
  | cons first _ ih => simp only [List.map_cons, noninterference first, ih]

theorem snapshot (d : Display) (s t : Secrets) (authority : Option String)
    {xs ys : List String} (ok : Warnings h u xs ys) :
    SignerDiagnostics.snapshot (display h d) s (authority,xs) =
      SignerDiagnostics.snapshot (display u d) t (authority,ys) := by
  have eq := warning_list ok
  unfold SignerDiagnostics.snapshot display Privacy.project
  apply List.map_congr_left
  rintro ⟨name, i⟩ member
  have safe : Privacy.publicInput i = true :=
    List.all_eq_true.mp Privacy.only_permitted_inputs.1 _ (List.mem_append_left _ member)
  cases i <;> simp_all only [Privacy.publicInput, Privacy.read, Bool.false_eq_true]

theorem publish (d : Display) (s t : Secrets) (flags : Flags) (a b : Outcome)
    (same : SignerDiagnostics.observation flags a = SignerDiagnostics.observation flags b)
    (ok : ∀ report, SignerDiagnostics.Projection.load flags b = .ok report →
      Warnings h u report.2 report.2) :
    SignerDiagnostics.publish (display h d) s flags a =
      SignerDiagnostics.publish (display u d) t flags b := by
  unfold SignerDiagnostics.publish
  rw [SignerDiagnostics.diagnostics_noninterference flags a b same]
  cases loaded : SignerDiagnostics.Projection.load flags b with
  | error => simp only [Except.map]
  | ok report =>
    simp only [Except.map, snapshot d s t report.1 (ok report loaded)]

/-- The suffix is supplied by the same host regex engine in both runs. -/
theorem diagnostic (ok : Related h x u y) (same : h.scan = u.scan) :
    DiagnosticText.redact (instantiate h) x = DiagnosticText.redact (instantiate u) y := by
  let tail : List Pass := [.userinfo,.bearer,.assignment,.flag,.query]
  have split (a : Host) (v : String) :
      DiagnosticText.redact (instantiate a) v =
        DiagnosticText.run (instantiate a) tail (warning a v) := by
    simp only [DiagnosticText.redact, DiagnosticText.order, DiagnosticText.run, tail,
      List.foldl_cons, List.foldl_nil, warning, scrub, runtime, stage]
    rfl
  rw [split, split, noninterference ok]
  have suffix (p : Pass) (member : p ∈ tail) (s : String) :
      DiagnosticText.pass (instantiate h) p s = DiagnosticText.pass (instantiate u) p s := by
    cases p <;> simp [tail] at member <;>
      simp only [DiagnosticText.pass, instantiate, same] <;> rfl
  generalize warning u y = w
  suffices eq : ∀ ps : List Pass, (∀ p ∈ ps, p ∈ tail) → ∀ z,
      DiagnosticText.run (instantiate h) ps z = DiagnosticText.run (instantiate u) ps z from
    eq tail (by simp) w
  intro ps
  induction ps with
  | nil => intros; rfl
  | cons p ps ih =>
    intro all z
    change DiagnosticText.run (instantiate h) ps (DiagnosticText.pass (instantiate h) p z) =
      DiagnosticText.run (instantiate u) ps (DiagnosticText.pass (instantiate u) p z)
    rw [suffix p (all p (by simp)), ih (fun q member => all q (by simp [member]))]

/-- A selected preflight issue includes the entire redacted message.
    The clipping used for HTTP details preserves the same equality. -/
theorem clipped (ok : Related h x u y) (same : h.scan = u.scan) :
    DiagnosticText.clipped (instantiate h) x = DiagnosticText.clipped (instantiate u) y := by
  unfold DiagnosticText.clipped
  rw [diagnostic ok same]

end SoraSwap.WarningPaths
