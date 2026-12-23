/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CurlRelease

/-!
Protected Torii invocations only. Each option consumes zero or one argument.
We assume faithful argv delivery, correct URL parsing, trusted curl and
stage allocation, and curl's ordinary handling of the fixed option list
with globbing off, no default configuration and a final option terminator.
-/
namespace SoraSwap.CurlPlan

inductive Part where
  | flag (key : String)
  | pair (key value : String)
  | url (value : String)
  | missing
  deriving Repr, DecidableEq

namespace Projection
open Part

def flags := ["-s", "-S", "-f", "-sS", "-fsS", "--silent", "--show-error",
              "--fail", "--fail-with-body"]

def headers := ["Accept: application/json", "Content-Type: application/json",
                "MCP-Protocol-Version: 2026-07-28", "Mcp-Method: tools/list"]

def header (k : String) := k == "-H" || k == "--header"
def output (k : String) := k == "-o" || k == "--output"
def report (k : String) := k == "-w" || k == "--write-out"
def method (k : String) := k == "-X" || k == "--request"
def http (s : String) := s.startsWith "http://" || s.startsWith "https://"

def split : List String → List Part
  | [] => []
  | a :: rest =>
    if flags.contains a then flag a :: split rest
    else if http a then url a :: split rest
    else if a.startsWith "--url=" then url (a.drop 6).toString :: split rest
    else if a.startsWith "--header=" then pair "--header" (a.drop 9).toString :: split rest
    else if a.startsWith "--output=" then pair "--output" (a.drop 9).toString :: split rest
    else match rest with
      | [] => [missing]
      | v :: tail => (if a == "--url" then url v else pair a v) :: split tail

def digits (s : String) := !s.isEmpty && s.toList.all Char.isDigit

def timeout (s : String) :=
  match s.splitOn "." with
  | [a] => digits a
  | [a,b] => digits a && digits b
  | _ => false

def allowed : Part → Bool
  | missing => false
  | url v => http v
  | flag k => flags.contains k
  | pair k v =>
      if output k then !v.isEmpty && !v.contains '#'
      else if header k then headers.contains v
      else if method k then v == "GET" || v == "POST"
      else if report k then ["%{http_code}", "\\n%{http_code}", "\n%{http_code}"].contains v
      else if k == "--max-time" then timeout v
      else k == "--data-binary" && (!v.startsWith "@" || v == "@-")

def target : Part → Option String
  | .url v => some v
  | _ => none

def file : Part → Option String
  | .pair k v => if output k && v != "/dev/null" && v != "-" then some v else none
  | _ => none

def accepted (origin : String → Option String) (configured : String) (ps : List Part) :=
  ps.all allowed && match ps.filterMap target with
    | [v] => origin v == some configured
    | _ => false

/-- Replace the ordinary file values in order. Keep stdout and discard
    markers unchanged. Each fresh file is consumed exactly once. -/
def stage : List Part → List String → Option (List Part)
  | [], [] => some []
  | [], _ :: _ => none
  | p :: ps, paths =>
    match file p with
    | none => (stage ps paths).map (p :: ·)
    | some _ => match paths with
      | [] => none
      | x :: xs => (stage ps xs).map (.pair "-o" x :: ·)

end Projection
open Projection Part

variable {ps out : List Part} {paths : List String}
  {origin : String → Option String} {configured : String}

def Fresh (paths : List String) :=
  ∀ p ∈ paths, p ≠ "/dev/null" ∧ p ≠ "-"

theorem accepted_iff :
    accepted origin configured ps = true ↔
      (∀ p ∈ ps, allowed p = true) ∧
      ∃ v, ps.filterMap target = [v] ∧ origin v = some configured := by
  cases h : ps.filterMap target with
  | nil => simp [accepted, h]
  | cons v vs => cases vs <;> simp [accepted, h]

/-- The staged request contains exactly one approved target, and the only
    normal file values are the private files in capture order. Every other
    option retains its approved meaning. -/
theorem staged (ok : stage ps paths = some out) (fresh : Fresh paths) :
    out.filterMap target = ps.filterMap target ∧
    out.filterMap file = paths ∧ (ps.filterMap file).length = paths.length ∧
    ∀ p ∈ out, p ∈ ps ∨ ∃ s ∈ paths, p = pair "-o" s := by
  induction ps generalizing out paths with
  | nil =>
    cases paths <;> simp [stage] at ok
    subst out
    simp
  | cons p ps ih =>
    cases h : file p with
    | none =>
      simp only [stage, h, Option.map_eq_some_iff] at ok
      obtain ⟨ys, next, rfl⟩ := ok
      obtain ⟨t, f, len, mem⟩ := ih next fresh
      refine ⟨by simp [List.filterMap_cons, t], by simp [h, f], by simp [h, len], ?_⟩
      intro q member
      rcases List.mem_cons.mp member with rfl | member
      · exact .inl List.mem_cons_self
      · exact (mem q member).imp_left (List.mem_cons_of_mem _)
    | some v =>
      cases paths with
      | nil => simp [stage, h] at ok
      | cons x xs =>
        simp only [stage, h, Option.map_eq_some_iff] at ok
        obtain ⟨ys, next, rfl⟩ := ok
        obtain ⟨t, f, len, mem⟩ := ih next fun _ hx => fresh _ (List.mem_cons_of_mem _ hx)
        obtain ⟨a,b⟩ := fresh x List.mem_cons_self
        have notUrl : target p = none := by cases p <;> simp_all [file, target]
        refine ⟨by simp only [List.filterMap_cons, notUrl, t]; rfl, by simp [file, output, a, b, f],
                by simp [h, len], ?_⟩
        intro q member
        rcases List.mem_cons.mp member with rfl | member
        · exact .inr ⟨_, List.mem_cons_self, rfl⟩
        · rcases mem q member with hq | ⟨s, hs, eq⟩
          · exact .inl (List.mem_cons_of_mem _ hq)
          · exact .inr ⟨s, List.mem_cons_of_mem _ hs, eq⟩

/-- Independent output policy. Option names are closed, caller fields
    cannot supply authorization and only status-code formatting is public. -/
def Safe : Part → Prop
  | .flag k => k ∈ flags
  | .url v => http v = true
  | .missing => False
  | .pair k v =>
    output k = true ∨
    (header k = true ∧ v ∈ headers) ∨
    (method k = true ∧ (v = "GET" ∨ v = "POST")) ∨
    (report k = true ∧ (v = "%{http_code}" ∨ v = "\\n%{http_code}" ∨ v = "\n%{http_code}")) ∨
    (k = "--max-time" ∧ timeout v = true) ∨
    (k = "--data-binary" ∧ (v.startsWith "@" = false ∨ v = "@-"))

private theorem approved {p : Part} (ok : allowed p = true) : Safe p := by
  cases p with
  | missing => contradiction
  | flag => simpa [Safe, allowed] using ok
  | url => exact ok
  | pair k v =>
    unfold Safe
    simp only [allowed] at ok
    split at ok
    · exact .inl (by assumption)
    split at ok
    · exact .inr (.inl ⟨by assumption, List.contains_iff_mem.mp ok⟩)
    split at ok
    · exact .inr (.inr (.inl ⟨by assumption, by simpa using ok⟩))
    split at ok
    · exact .inr (.inr (.inr (.inl ⟨by assumption, by simpa using ok⟩)))
    split at ok
    · exact .inr (.inr (.inr (.inr (.inl ⟨beq_iff_eq.mp (by assumption), ok⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (by simpa using ok)))))

/-- In particular, the credentials selected by inspection accompany one
    request to that origin. The ordinary file list is exactly the list
    provided to the capture step, including multiple output options. -/
theorem protected_request {args : List String}
    {strip : String → String} {e : ClientOutput.Encoders} {p : ClientOutput.Public}
    {s : ClientOutput.Secret} {line : String}
    (pub : PublicKeyRole.Publication.publish strip
      { e with base64 := CurlBinding.Projection.base64 } p s .curl = some [configured, line])
    (allow : accepted origin configured (split args) = true)
    (built : stage (split args) paths = some out) (fresh : Fresh paths) :
    CurlBinding.Projection.saved line =
      CurlBinding.Projection.directive (CurlBinding.Projection.auth p s) ∧
    (∃ v, out.filterMap target = [v] ∧ origin v = some (p.inputs.field "origin")) ∧
    out.filterMap file = paths ∧ ((split args).filterMap file).length = paths.length ∧
    ∀ q ∈ out, Safe q := by
  obtain ⟨same, _, auth⟩ := CurlBinding.published pub
  obtain ⟨each, v, only, agrees⟩ := accepted_iff.mp allow
  obtain ⟨unchanged, stagedFiles, size, mem⟩ := staged built fresh
  refine ⟨auth, ⟨v, unchanged.trans only, by rw [agrees, same]⟩, stagedFiles, size, ?_⟩
  intro q member
  rcases mem q member with fromCaller | ⟨_, _, rfl⟩
  · exact approved (each _ fromCaller)
  · exact Or.inl rfl


open CurlBinding.Projection (base64 auth saved)
open Privacy (Bytes)

/-- Follow one inspected protected request to its released bytes. The
    ordered stage names must be the ones passed to the capture routine.
    The observed content at capture time need not remain on disk. -/
theorem delivered {args : List String} {strip : String → String}
    {e : ClientOutput.Encoders} {p : ClientOutput.Public} {s : ClientOutput.Secret}
    {line : String} {c : ResponseTokens.Codecs} {k : ClientEcho.Credentials}
    {capture : CurlRelease.Capture} {curlOK fanoutOK : Bool} {result : List Bytes}
    (pub : PublicKeyRole.Publication.publish strip { e with base64 := base64 } p s .curl =
      some [configured, line])
    (allow : accepted origin configured (split args) = true)
    (built : stage (split args) paths = some out) (fresh : Fresh paths)
    (observed : String → Bytes)
    (named : capture.bodies = paths.map fun path => (true, observed path))
    (valid : CurlBinding.Valid (auth p s)) (scan : CurlBinding.Valid k.login)
    (ok : CurlRelease.Projection.release c k (CurlBinding.Projection.read k.login
      (some (ClientEcho.utf8 (saved line) ++ [10]))) capture curlOK fanoutOK = some result) :
    (∃ v, out.filterMap target = [v] ∧ origin v = some (p.inputs.field "origin")) ∧
    (∀ q ∈ out, Safe q) ∧ auth p s = k.login ∧
    result = (out.filterMap file).map observed ++ [capture.stdout.2, capture.stderr.2] ∧
    ∀ bs ∈ result, CurlBinding.Protected c (auth p s) [(true, bs)] ∧
      CurlRelease.Guarded c k bs := by
  obtain ⟨_, unique, files, _, policy⟩ := protected_request pub allow built fresh
  obtain ⟨_, _, same, eq, guarded⟩ := CurlRelease.published pub valid scan ok
  refine ⟨unique, policy, same, ?_, guarded⟩
  simp [eq, CurlRelease.Projection.outputs, named, files]


/-! The process observer sees argv and inherited variables. The descriptor
    path, header path, normalized public arguments and presence of Basic
    authentication are public. The contents of both pipes stay private.
    Assume local non-exported variables and tracing disabled in the wrapper. -/
abbrev Environment := List (String × String)

structure Launch where
  argv : List String
  inherited : Environment
  configPipe : Option Bytes
  scanPipe : Bytes

namespace Process

def env (inherited : Environment) :=
  inherited.filter fun entry => entry.1 != "auth_line" && entry.1 != "inspected"

def launch (headers fd : String) (args : List String) (inherited : Environment)
    (sent : ResponseTokens.Auth) : Launch :=
  let payload := CurlBinding.Projection.descriptor sent
  let config := if sent.isSome then ["--config", fd] else []
  ⟨["-q", "--globoff", "--compressed", "--dump-header", headers] ++ config ++ args,
    env inherited, if sent.isSome then some payload else none, payload⟩

end Process

open Process

theorem hidden_slots (inherited : Environment) (previous savedLine : String) :
    env (("inspected", previous) :: ("auth_line", savedLine) :: inherited) = env inherited ∧
    ∀ pair ∈ env inherited, pair.1 ≠ "auth_line" ∧ pair.1 ≠ "inspected" := by
  simp [env]

theorem children (headers fd : String) (args : List String) {left right : Environment}
    (same : env left = env right) (p : ClientOutput.Public) (s t : ClientOutput.Secret) :
    let one := launch headers fd args left (auth p s)
    let two := launch headers fd args right (auth p t)
    one.argv = two.argv ∧ one.inherited = two.inherited ∧
    one.scanPipe = CurlBinding.Projection.descriptor (auth p s) ∧
    (if p.inputs.authPresent then one.configPipe = some one.scanPipe else
      one.configPipe = none ∧ one.scanPipe = [10]) := by
  cases h : p.inputs.authPresent <;> simp [launch, auth, same, h]
  rfl

end SoraSwap.CurlPlan
