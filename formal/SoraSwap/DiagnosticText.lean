/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AccessLog
import SoraSwap.CredentialRoute

/-!
Redaction of preflight health issues and the shell transport's error detail.
The host supplies repository paths, nonoverlapping regex captures at
each intermediate string, and Path.name. Matching and Unicode
correspondence are external. Successive passes may change the match sets.
-/
namespace SoraSwap.DiagnosticText

open AccessLog.Projection (normalize sensitive)

inductive Pass where
  | runtime | localPath | userinfo | bearer | assignment | flag | query
  deriving DecidableEq

def order : List Pass :=
  [.runtime,.localPath,.userinfo,.bearer,.assignment,.flag,.query]

inductive Piece where
  | gap (text : String)
  | hit (lead sep value : String)
  deriving DecidableEq

structure Host where
  iroha : String
  repo : String
  repoName : String
  parent : String
  basename : String → String
  scan : Pass → String → List Piece

/-- Left-to-right, nonoverlapping replacement of a nonempty path.
    Each step consumes at least one input character. -/
def rewritePath (key value : List Char) : Nat → List Char → List Char
  | 0, xs => xs
  | _+1, [] => []
  | n+1, c :: cs =>
    if key.isPrefixOf (c :: cs) && !key.isEmpty then
      value ++ rewritePath key value n ((c :: cs).drop key.length)
    else c :: rewritePath key value n cs

def replacePath (x key value : String) :=
  String.ofList (rewritePath key.toList value.toList x.length x.toList)

def Host.paths (h : Host) (x : String) :=
  let first := replacePath x h.iroha "../iroha"
  let second := replacePath first h.repo h.repoName
  replacePath second h.parent ".."

def quoted (c : Char) := c == '"' || c.toNat == 39

def schemeWord (value : String) : Bool :=
  let left := value.toList.dropWhile quoted
  let raw := (left.reverse.dropWhile quoted).reverse
  raw.map Char.toLower == "bearer".toList || value.toList.map Char.toLower == "basic".toList

def strict : List String :=
  ["secret", "mnemonic", "token", "password", "passphrase", "authorization"]

def assignment (key sep value : String) : Bool :=
  let name := normalize key
  let assigned := sep.toList.contains ':' || sep.toList.contains '='
  if name == "authorization" && !key.toList.head?.any quoted && schemeWord value then false
  else if strict.contains name && !assigned then false
  else sensitive key

def hidden : Pass → String → String → String → Bool
  | .runtime,_,_,_ | .localPath,_,_,_ => false
  | .userinfo,_,_,_ | .bearer,_,_,_ | .query,_,_,_ => true
  | .assignment,k,s,v => assignment k s v
  | .flag,f,_,_ => sensitive (String.ofList (f.toList.dropWhile (· == '-')))

def literal (p : Pass) : Piece → String
  | .gap x => x
  | .hit k s v => k ++ s ++ v ++ if p = .userinfo then "@" else ""

def render (h : Host) (p : Pass) : Piece → String
  | .gap x => x
  | .hit k s v =>
    if hidden p k s v then
      k ++ s ++ "[redacted]" ++ if p = .userinfo then "@" else ""
    else match p with
      | .runtime => "[runtime-path]/" ++ h.basename v
      | .localPath => "[local-path]/" ++ h.basename v
      | _ => literal p (.hit k s v)

def pass (h : Host) (p : Pass) (x : String) :=
  String.join ((h.scan p x).map (render h p))

def run (h : Host) (ps : List Pass) (x : String) := ps.foldl (fun y p => pass h p y) x

def redact (h : Host) (x : String) := run h order (h.paths x)

/-- A negative boundary. A lossless partition containing no hits releases
    the entire intermediate text, regardless of its contents. -/
theorem no_hits (h : Host) (p : Pass) (x : String) (parts : List String)
    (scan : h.scan p x = parts.map Piece.gap) (whole : String.join parts = x) :
    pass h p x = x := by
  simp [pass,scan,List.map_map,Function.comp_def,render,whole]

/-- The same public scaffolding, with independently variable hidden
    captures of any length. Passes that preserve filenames require only
    the basename of the matched path to agree. -/
inductive Aligned (h : Host) (p : Pass) : List Piece → List Piece → Prop where
  | nil : Aligned h p [] []
  | keep (a : Piece) {xs ys} : Aligned h p xs ys → Aligned h p (a :: xs) (a :: ys)
  | change {k s x y xs ys} :
      hidden p k s x = true → hidden p k s y = true → Aligned h p xs ys →
      Aligned h p (.hit k s x :: xs) (.hit k s y :: ys)
  | path {x y xs ys} :
      (p = .runtime ∨ p = .localPath) → h.basename x = h.basename y → Aligned h p xs ys →
      Aligned h p (.hit "" "" x :: xs) (.hit "" "" y :: ys)

theorem replacements {h : Host} {p : Pass} {xs ys : List Piece}
    (ok : Aligned h p xs ys) : xs.map (render h p) = ys.map (render h p) := by
  induction ok with
  | nil => rfl
  | keep a _ ih => simp [ih]
  | change x y _ ih => simp [render,x,y,ih]
  | path kind same _ ih =>
    rcases kind with rfl | rfl <;> simp [render,hidden,same,ih]

/-- Choose any pass. Its *actual inputs* after all earlier substitutions
    must admit aligned captures. Later regexes can scan the whole result.
    Chains permit separate edits protected by different passes. -/
inductive Variants (h : Host) : String → String → Prop where
  | paths {x y} : h.paths x = h.paths y → Variants h x y
  | captures {x y} (before : List Pass) (p : Pass) (after : List Pass) :
      order = before ++ p :: after →
      Aligned h p (h.scan p (run h before (h.paths x)))
                  (h.scan p (run h before (h.paths y))) →
      Variants h x y
  | chain {x y z} : Variants h x y → Variants h y z → Variants h x z

theorem noninterference {h : Host} {x y : String} (v : Variants h x y) :
    redact h x = redact h y := by
  induction v with
  | paths eq => rw [redact,redact,eq]
  | captures before p after stages ok =>
    have eq := replacements ok
    unfold run pass at eq
    simp only [redact,stages,run,List.foldl_append,List.foldl_cons,pass,eq]
  | chain _ _ ih ij => exact ih.trans ij

/-- The scheme pass masks both Bearer and Basic credentials. A captured
    credential can change independently of public text or other matches. -/
theorem authorization {h : Host} {x y lead a b : String} {before after : List Piece}
    (left : h.scan .bearer (run h [.runtime,.localPath,.userinfo] (h.paths x)) =
      before ++ .hit lead "" a :: after)
    (right : h.scan .bearer (run h [.runtime,.localPath,.userinfo] (h.paths y)) =
      before ++ .hit lead "" b :: after) :
    redact h x = redact h y := by
  apply noninterference
  apply Variants.captures [.runtime,.localPath,.userinfo] .bearer [.assignment,.flag,.query] rfl
  rw [left,right]
  clear left right
  have tail : Aligned h .bearer after after := by
    induction after with
    | nil => exact .nil
    | cons head _ ih => exact .keep head ih
  induction before with
  | nil => exact .change rfl rfl tail
  | cons head _ ih => exact .keep head ih

def issues (h : Host) : List (Option String) → List String
  | [] => []
  | none :: xs => issues h xs
  | some x :: xs =>
    if x = "" then issues h xs
    else ("preflight.latest.json health issue: " ++ redact h x) :: issues h xs

inductive Health (h : Host) : List (Option String) → List (Option String) → Prop where
  | nil : Health h [] []
  | skip {xs ys} : Health h xs ys → Health h (none :: xs) (none :: ys)
  | issue {x y xs ys} : (x = "" ↔ y = "") → Variants h x y → Health h xs ys →
      Health h (some x :: xs) (some y :: ys)

theorem health {h : Host} {xs ys} (ok : Health h xs ys) : issues h xs = issues h ys := by
  induction ok with
  | nil => rfl
  | skip _ ih => exact ih
  | issue same v _ ih => simp only [issues,same,noninterference v,ih]

def clipped (h : Host) (x : String) := String.ofList ((redact h x).toList.take 512)

theorem bounded (h : Host) (x : String) : (clipped h x).length ≤ 512 := by
  simp [clipped,Nat.min_le_left]

def diagnostic (h : Host) : Option String → String
  | none => ""
  | some detail => " — " ++ clipped h detail

/-- Only these exact strings can contribute a code to a shell error.
    An upstream-provided code can coincide with one of the labels. -/
def publicCodes : List String :=
  ["contract_call_detached_signing_failed", "contract_call_simulation_failed",
   "contract_call_submission_failed", "invalid_contract_call_submission_response"]

def publicCode : Option String → Option String
  | some c => if publicCodes.contains c then some c else none
  | none => none

theorem public_iff {code : Option String} {value : String} :
    publicCode code = some value ↔ code = some value ∧ value ∈ publicCodes := by
  cases code with
  | none => simp [publicCode]
  | some c =>
    by_cases eq : c = value
    · subst c
      simp [publicCode]
    · simp [publicCode,eq]

/-- Testing the original code for the detached or submission branch
    agrees with testing the public projection. -/
theorem recognized (code : Option String) {label : String} (allowed : label ∈ publicCodes) :
    (publicCode code == some label) = (code == some label) := by
  apply Bool.eq_iff_iff.mpr
  simp [public_iff,allowed]

structure Failure where
  context : String
  status : String
  code : Option String
  attempted : Option String

def Failure.suffix (f : Failure) :=
  match publicCode f.code with
  | some c => " (" ++ c ++ ")"
  | none => ""

def Failure.detached (f : Failure) :=
  publicCode f.code == some "contract_call_detached_signing_failed"

def detachedText (h : Host) : Option String → String
  | none => "detached signing failed"
  | some x => clipped h x

def failure (h : Host) (f : Failure) (detail rawError : Option String) :=
  match f.attempted with
  | some tx => f.context ++ " failed for " ++ tx ++ " (Torii HTTP " ++ f.status ++
      f.suffix ++ ")" ++ diagnostic h detail
  | none =>
    if f.detached then f.context ++ " failed: " ++ detachedText h rawError
    else f.context ++ " failed with Torii HTTP " ++ f.status ++ f.suffix ++ diagnostic h detail

def Equivalent (h : Host) : Option String → Option String → Prop
  | some x, some y => Variants h x y
  | none, none => True
  | _, _ => False

theorem suffix {h : Host} {x y} (v : Equivalent h x y) : diagnostic h x = diagnostic h y := by
  cases x <;> cases y <;> simp [Equivalent] at v ⊢
  simp [diagnostic,clipped,noninterference v]

theorem detached {h : Host} {x y} (v : Equivalent h x y) : detachedText h x = detachedText h y := by
  cases x <;> cases y <;> simp [Equivalent] at v ⊢
  simp [detachedText,clipped,noninterference v]

/-- The attempted hash branch precedes the detached error branch. Only
    the selected field needs to be protected by the substitutions. -/
theorem transport {h : Host} {x y a b} (f : Failure)
    (v : if f.attempted.isNone && f.detached then Equivalent h a b else Equivalent h x y) :
    failure h f x a = failure h f y b := by
  cases tx : f.attempted with
  | none =>
    cases d : f.detached <;> simp [tx,d] at v
    · simp [failure,tx,d,suffix v]
    · simp [failure,tx,d,detached v]
  | some t =>
    simp [tx] at v
    simp [failure,tx,suffix v]

theorem detached_bound (h : Host) (x : Option String) : (detachedText h x).length ≤ 512 := by
  cases x with
  | none =>
    change "detached signing failed".length ≤ 512
    decide
  | some s => exact bounded h s

/-- Assignments with a colon or equals sign also protect single words
    like token, unless the authorization scheme exception applies. -/
theorem explicit {k s x : String} (known : sensitive k = true)
    (sep : s.toList.contains ':' = true ∨ s.toList.contains '=' = true)
    (scheme : normalize k ≠ "authorization" ∨ schemeWord x = false) :
    hidden .assignment k s x = true := by
  simp only [List.contains_iff_mem] at sep
  rcases sep with a | a <;> rcases scheme with b | b <;>
    simp [hidden,assignment,a,b,known]

/-- Quoted diagnostic keys keep their original quotes. The unquoted
    authorization scheme exception does not expose a quoted field. -/
theorem quoted_assignment {k s : String} (known : sensitive k = true)
    (key : k.toList.head?.any quoted = true)
    (sep : s.toList.contains ':' = true ∨ s.toList.contains '=' = true)
    (h : Host) (x : String) :
    render h .assignment (.hit k s x) = k ++ s ++ "[redacted]" := by
  simp only [List.contains_iff_mem] at sep
  rcases sep with a | a <;> simp [render,hidden,assignment,key,a,known]

theorem flag_capture {k : String}
    (known : sensitive (String.ofList (k.toList.dropWhile (· == '-'))) = true)
    (h : Host) (s x : String) :
    render h .flag (.hit k s x) = k ++ s ++ "[redacted]" := by
  simp [render,hidden,known]

theorem unmatched (h : Host) (x : String) (paths : h.paths x = x)
    (clear : ∀ p ∈ order, h.scan p x = [.gap x]) : redact h x = x := by
  have all (ps : List Pass) (safe : ∀ p ∈ ps, h.scan p x = [.gap x]) : run h ps x = x := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      have step := no_hits h p x [x] (safe p (by simp)) (by simp)
      change run h ps (pass h p x) = x
      rw [step]
      exact ih (fun q hq => safe q (by simp [hq]))
  rw [redact,paths,all order clear]

/-- After dictionary lookups, retain only a string or the truth value of
    a non-string JSON value. Missing keys and null are falsy. -/
inductive Field where
  | text (s : String)
  | other (truthy : Bool)

def Field.truth : Field → Bool
  | .text x => !x.isEmpty
  | .other b => b

def Field.string? : Field → Option String
  | .text x => some x
  | .other _ => none

structure Body where
  nested : Field
  outer : Field
  error : Field

def Body.detail (body : Body) : Field :=
  if body.nested.truth then body.nested
  else if body.outer.truth then body.outer
  else body.error

def selected (f : Failure) (body : Body) : Option String :=
  if f.attempted.isNone && f.detached then body.error.string?
  else body.detail.string?

def response (h : Host) (f : Failure) (body : Body) :=
  failure h f body.detail.string? body.error.string?

/-- Selection may even change between the two failures. For fixed metadata,
    only the chosen strings (or the shared absence of one) matter. -/
theorem selected_field {h : Host} {f : Failure} {a b : Body}
    (same : Equivalent h (selected f a) (selected f b)) :
    response h f a = response h f b := by
  apply transport
  unfold selected at same
  split <;> rename_i branch <;> simpa [branch] using same

/-- A transport failure after submission has no HTTP status key. It is
    classified before selecting any diagnostic from the response. -/
def report (h : Host) (f : Failure) (hasStatus : Bool) (body : Body) :=
  match f.attempted with
  | some hash =>
    if publicCode f.code == some "contract_call_submission_failed" && !hasStatus then
      "Torii request failed. Check transaction " ++ hash ++ "."
    else response h f body
  | none => response h f body

theorem report_variants {h : Host} {f : Failure} {a b : Body}
    (hasStatus : Bool) (same : Equivalent h (selected f a) (selected f b)) :
    report h f hasStatus a = report h f hasStatus b := by
  simp only [report, selected_field same]

/-- Both the selected body and code may change when only their public
    projections agree. This includes all branches of the response. -/
theorem report_public {h : Host} {f : Failure} {x y : Option String} {a b : Body}
    (hasStatus : Bool) (agree : publicCode x = publicCode y)
    (same : Equivalent h (selected {f with code := x} a) (selected {f with code := y} b)) :
    report h {f with code := x} hasStatus a = report h {f with code := y} hasStatus b := by
  have chosen : selected {f with code := x} b = selected {f with code := y} b := by
    simp only [selected,Failure.detached,agree]
    rfl
  rw [← chosen] at same
  rw [report_variants (a := a) (b := b) hasStatus same]
  simp only [report,response,failure,Failure.suffix,Failure.detached,agree]
  rfl

theorem rejected_code (h : Host) (f : Failure) (hasStatus : Bool) (body : Body)
    (x : String) (rejected : x ∉ publicCodes) :
    report h {f with code := some x} hasStatus body =
    report h {f with code := none} hasStatus body := by
  simp [report,response,failure,Failure.suffix,Failure.detached,publicCode,rejected]

open CredentialRoute.Projection (dispatch Upstream retry)

/-- Even arbitrary upstream details and redaction hosts give the same
    transaction reference and terminal retry decision on this branch. -/
theorem reconcile {ts : List String} {parse : String → DecodedReply.Json}
    {input : Upstream} {expected saved message : String} {status : Nat}
    (failed : dispatch expected ts parse input = .error (status,saved,message))
    (h : Host) (f : Failure) (body : Body) :
    report h {f with attempted := some saved, code := some "contract_call_submission_failed"} false body =
      message ∧ saved = expected ∧ status = 75 ∧
      ∀ transient attempt limit, retry status transient attempt limit = false := by
  obtain ⟨_,exitCode,hash,text,noRetry⟩ := CredentialRoute.uncertain failed
  exact ⟨by rw [hash,text]; rfl,hash,exitCode,noRetry⟩


/-! Shell input validation. The JSON decoder calls the duplicate check on
    each object, including nested payloads. A schema check below models one
    invocation after authority checks and any earlier validation succeeded.
    Schema names are supplied in the public order used for missing fields. -/
namespace RequestFields

structure Schema where
  context : String
  required : List String
  optional : List String

structure Trace where
  status : Nat
  stderr : String
  stdout : String
  signerLoads : Nat
  dispatches : Nat

def stop (message : String) : Trace :=
  ⟨1, "current Torii contract request failed: " ++ message ++ "\n", "", 0, 0⟩

def decode (objects : List (List String)) (next : Trace) : Trace :=
  if objects.all (fun names => decide names.Nodup) then next
  else stop "request JSON contains duplicate field"

theorem duplicate {objects : List (List String)} {names : List String}
    (atDepth : names ∈ objects) (repeated : ¬ names.Nodup) (next : Trace) :
    decode objects next = stop "request JSON contains duplicate field" := by
  unfold decode
  split
  · rename_i ok
    exact False.elim (repeated (of_decide_eq_true (List.all_eq_true.mp ok names atDepth)))
  · rfl

variable {α : Type}

def missing (s : Schema) (fields : List (String × α)) :=
  s.required.filter fun key => !(fields.map Prod.fst).contains key

theorem missing_public {s : Schema} {fields : List (String × α)} {key : String} :
    key ∈ missing s fields ↔ key ∈ s.required ∧ key ∉ fields.map Prod.fst := by
  simp [missing]

def validate (s : Schema) (fields : List (String × α)) (next : Trace) : Trace :=
  if missing s fields ≠ [] then
    stop (s.context ++ " request is missing current field(s): " ++ String.intercalate ", " (missing s fields))
  else if fields.all (fun p => (s.required ++ s.optional).contains p.1) then next
  else stop (s.context ++ " request contains unsupported field(s)")

theorem unsupported {s : Schema} {fields : List (String × α)} {k : String} {v : α}
    (complete : missing s fields = []) (found : (k, v) ∈ fields)
    (extra : k ∉ s.required ++ s.optional) (next : Trace) :
    validate s fields next = stop (s.context ++ " request contains unsupported field(s)") := by
  unfold validate
  split
  · contradiction
  split
  · rename_i ok
    exact False.elim (extra (List.contains_iff_mem.mp (List.all_eq_true.mp ok (k,v) found)))
  · rfl

theorem rejected_names {s : Schema} {xs ys : List (String × α)} {k l : String} {v w : α}
    (same : missing s xs = missing s ys)
    (left : (k,v) ∈ xs) (right : (l,w) ∈ ys)
    (bad : k ∉ s.required ++ s.optional) (other : l ∉ s.required ++ s.optional)
    (a b : Trace) : validate s xs a = validate s ys b := by
  by_cases done : missing s xs = []
  · rw [unsupported done left bad, unsupported (same.symm.trans done) right other]
  · simp [validate, ← same, done]

end RequestFields

end SoraSwap.DiagnosticText
