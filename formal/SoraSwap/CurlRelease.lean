/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CurlBinding

/-!
Decision to release captured curl output. The read flags include successful
ownership checks and complete reads. The observed descriptor comes from
the protected pipe in CurlBinding. Assume faithful validation, encoders,
fanout classification for the captured headers, and output writers using
only the captured bytes. Destination writes can fail independently.

The scanner checks each component and the entire input in capture order.
The result is a list of separate payloads in delivery order. It makes no
claim about a subsequent concatenation of different destinations or about
arbitrary transformations, partial credential fragments or other channels.
-/
namespace SoraSwap.CurlRelease

open Privacy (Bytes)
open ResponseTokens (Auth Codecs)
open ClientEcho (Credentials utf8)

abbrev File := Bool × Bytes

structure Capture where
  stdout : File
  stderr : File
  headers : File
  bodies : List File

namespace Projection

def files (x : Capture) := x.stdout :: x.stderr :: x.headers :: x.bodies

def outputs (x : Capture) := x.bodies.map Prod.snd ++ [x.stdout.2, x.stderr.2]

def codecs (c : Codecs) := { c with base64 := CurlBinding.Projection.base64 }

def release (c : Codecs) (k : Credentials) (observed : Option Bytes)
    (x : Capture) (curlOK fanoutOK : Bool) : Option (List Bytes) :=
  if CurlBinding.Projection.checked c k observed (files x) &&
      (files x).all (fun f => ClientEcho.Projection.passed (codecs c) k [f]) &&
      (!curlOK || fanoutOK) then some (outputs x)
  else none

end Projection

open Projection
open CurlBinding.Projection (checked descriptor)
open ClientEcho.Projection (passed maximum)

variable {c : Codecs} {k : Credentials} {observed : Option Bytes} {x : Capture}
  {curlOK fanoutOK : Bool} {out : List Bytes}

/-- An unsuccessful curl still has diagnostics to guard. Only validation
    of the fanout headers is conditional on curl's success status. -/
theorem released_iff :
    release c k observed x curlOK fanoutOK = some out ↔
      observed = some (descriptor k.login) ∧
      passed (codecs c) k (files x) = true ∧
      (∀ f ∈ files x, passed (codecs c) k [f] = true) ∧
      (curlOK = true → fanoutOK = true) ∧ out = outputs x := by
  have some_iff (flag : Bool) :
      (if flag then some (outputs x) else none) = some out ↔ flag = true ∧ out = outputs x := by
    cases flag <;> simp [eq_comm]
  rw [release, some_iff]
  cases curlOK <;> simp [checked, CurlBinding.Projection.matched, codecs, and_assoc]

theorem rejected_iff :
    release c k observed x curlOK fanoutOK = none ↔
      observed ≠ some (descriptor k.login) ∨
      passed (codecs c) k (files x) = false ∨
      (∃ f ∈ files x, passed (codecs c) k [f] = false) ∨
      (curlOK = true ∧ fanoutOK = false) := by
  have none_iff (flag : Bool) :
      (if flag then some (outputs x) else none) = none ↔ flag = false := by
    cases flag <;> simp
  have fail (p q : Bool) : (p && q) = false ↔ p = false ∨ q = false := by
    cases p <;> cases q <;> decide
  rw [release, none_iff]
  simp only [checked, fail, List.all_eq_false, or_assoc]
  simp [CurlBinding.Projection.matched, codecs, or_assoc]

theorem failed_read {f : File} (member : f ∈ files x) (failed : f.1 = false) :
    release c k observed x curlOK fanoutOK = none := by
  apply rejected_iff.mpr
  right; left
  exact Bool.eq_false_iff.mpr fun pass =>
    Bool.false_ne_true (failed.symm.trans (((ClientEcho.passed_iff _).mp pass).1 f member))

/-- Every success selects exactly the captured bytes. Changing the headers,
    approvals or credentials cannot substitute any other output on success. -/
theorem exact_output (ok : release c k observed x curlOK fanoutOK = some out) :
    out = x.bodies.map Prod.snd ++ [x.stdout.2, x.stderr.2] :=
  (released_iff.mp ok).2.2.2.2

theorem same_capture {d : Codecs} {other : Credentials} {fd : Option Bytes}
    {y : Capture} {status fanout : Bool} {result : List Bytes}
    (first : release c k observed x curlOK fanoutOK = some out)
    (second : release d other fd y status fanout = some result)
    (stdout : x.stdout.2 = y.stdout.2) (stderr : x.stderr.2 = y.stderr.2)
    (bodies : x.bodies.map Prod.snd = y.bodies.map Prod.snd) :
    out = result := by
  rw [exact_output first, exact_output second, stdout, stderr, bodies]

/-- Read a stream literally, after the one-pass decoder, or as the
    contents of any supported quoted field in that stream. -/
inductive Reading (raw : Bytes) : Bytes → Prop where
  | literal : Reading raw raw
  | decoded : Reading raw (OutputEscapes.decode raw)
  | quoted {wire plain : Bytes} : List.IsInfix (34 :: wire) raw →
      OutputEscapes.Encoded wire plain → Reading raw plain

/-- The seed spelling checks include raw and DER bytes, padded and
    unpadded standard Base64, Base64 of the DER, and mixed-case hex. -/
def Hidden (key : SigningBoundary.Seed) (bs : Bytes) :=
  ¬ List.IsInfix key.val bs ∧
  ¬ List.IsInfix (SigningBoundary.der key) bs ∧
  ¬ List.IsInfix (SeedEcho.Projection.base64 key.val) bs ∧
  ¬ List.IsInfix (SeedEcho.Projection.base64 key.val).dropLast bs ∧
  ¬ List.IsInfix (SeedEcho.Projection.base64 (SigningBoundary.der key)) bs ∧
  ∀ spelling, SeedEcho.Hex spelling key.val → ¬ List.IsInfix spelling bs

def Guarded (c : Codecs) (k : Credentials) (raw : Bytes) : Prop :=
  raw.length ≤ maximum ∧ ∀ bs, Reading raw bs →
    (∀ token, ClientEcho.Covered (codecs c) k token → ¬ List.IsInfix (utf8 token) bs) ∧
    (∀ token, ClientEcho.Seed (codecs c) k token → ∀ key,
      SigningKeys.Projection.parse .secret token = some key → Hidden key bs)

theorem scan {fs : List File} (pass : passed (codecs c) k fs = true) :
    (∀ f ∈ fs, f.1 = true) ∧ Guarded c k (fs.map Prod.snd).flatten := by
  obtain ⟨complete, limit, tokens, seeds⟩ := (ClientEcho.passed_iff fs).mp pass
  refine ⟨complete, limit, ?_⟩
  intro bs how
  constructor
  · intro token covered
    cases how with
    | literal => exact (tokens token covered).1
    | decoded => exact (tokens token covered).2
    | quoted appears encodes => exact ClientEcho.quoted_scan pass appears encodes covered
  · intro token selected key parse
    have safe : SeedEcho.Safe key bs := by
      cases how with
      | literal => exact (seeds token selected key parse).1
      | decoded => exact (seeds token selected key parse).2
      | quoted appears encodes => exact ClientEcho.quoted_seed pass selected parse appears encodes
    exact ⟨safe.1, safe.private_der, safe.padded, safe.2.1, safe.2.2.1, fun _ h => safe.hex h⟩

/-- The header file participates in both scans even though no separate
    header payload is released. Repeated bytes keep their original order. -/
private theorem output_member {bs : Bytes} (ok : release c k observed x curlOK fanoutOK = some out)
    (mem : bs ∈ out) : ∃ f ∈ files x, f.2 = bs := by
  rw [exact_output ok, List.mem_append, List.mem_map] at mem
  rcases mem with ⟨f, body, rfl⟩ | tail
  · exact ⟨f, by simp [files, body], rfl⟩
  · rcases List.mem_cons.mp tail with rfl | last
    · exact ⟨x.stdout, by simp [files], rfl⟩
    · exact ⟨x.stderr, by simp [files], (List.mem_singleton.mp last).symm⟩

/-- The combined scan detects split secrets. Independent scans start
    decoding afresh so a preceding file cannot consume an opening escape. -/
theorem all_guarded (ok : release c k observed x curlOK fanoutOK = some out) :
    Guarded c k ((files x).map Prod.snd).flatten ∧
    (∀ f ∈ files x, f.1 = true ∧ Guarded c k f.2) ∧
    ∀ bs ∈ out, Guarded c k bs := by
  obtain ⟨_, combined, each, _⟩ := released_iff.mp ok
  obtain ⟨complete, whole⟩ := scan combined
  have one (f : File) (mem : f ∈ files x) : Guarded c k f.2 := by
    simpa using (scan (each f mem)).2
  refine ⟨whole, fun f mem => ⟨complete f mem, one f mem⟩, ?_⟩
  intro bs mem
  obtain ⟨f, captured, rfl⟩ := output_member ok mem
  exact one f captured

theorem sent_auth {sent : Auth} (valid : CurlBinding.Valid sent) (scanValid : CurlBinding.Valid k.login)
    (ok : release c k (CurlBinding.Projection.read k.login (some (descriptor sent)))
      x curlOK fanoutOK = some out) :
    sent = k.login ∧ CurlBinding.Protected c sent (files x) ∧
    (∀ f ∈ files x, CurlBinding.Protected c sent [f]) ∧
    ∀ bs ∈ out, CurlBinding.Protected c sent [(true, bs)] := by
  obtain ⟨fd, combined, each, _⟩ := released_iff.mp ok
  have bound : CurlBinding.Projection.matched (some (descriptor sent)) k.login = true := by
    rw [← CurlBinding.matched_read]
    exact beq_iff_eq.mpr fd
  have linked {fs : List File} (pass : passed (codecs c) k fs = true) :
      sent = k.login ∧ CurlBinding.Protected c sent fs :=
    CurlBinding.sent_checked valid scanValid (by rw [checked, bound, Bool.true_and]; exact pass)
  obtain ⟨same, protectedAll⟩ := linked combined
  refine ⟨same, protectedAll, fun f mem => (linked (each f mem)).2, ?_⟩
  intro bs mem
  obtain ⟨f, captured, rfl⟩ := output_member ok mem
  rw [← protectedAll.1 f captured]
  exact (linked (each f captured)).2

open CurlBinding.Projection (auth saved base64)

/-- Start from the original inspection, without assuming the config's
    second read returns the same credentials. Recover both the chosen
    Basic value and the stronger per-destination scan on every success. -/
theorem published {strip : String → String} {e : ClientOutput.Encoders}
    {p : ClientOutput.Public} {s : ClientOutput.Secret} {origin line : String}
    (pub : PublicKeyRole.Publication.publish strip { e with base64 := base64 } p s .curl =
      some [origin, line])
    (valid : CurlBinding.Valid (auth p s)) (scanValid : CurlBinding.Valid k.login)
    (ok : release c k (CurlBinding.Projection.read k.login (some (utf8 (saved line) ++ [10])))
      x curlOK fanoutOK = some out) :
    origin = p.inputs.field "origin" ∧ PublicKeyRole.Safe strip (strip s.configKey) origin ∧
    auth p s = k.login ∧ out = outputs x ∧
    ∀ bs ∈ out, CurlBinding.Protected c (auth p s) [(true, bs)] ∧ Guarded c k bs := by
  obtain ⟨same, safe, lineEq⟩ := CurlBinding.published pub
  rw [lineEq] at ok
  obtain ⟨linked, _, _, protectedOut⟩ := sent_auth valid scanValid ok
  exact ⟨same, safe, linked, exact_output ok,
    fun bs mem => ⟨protectedOut bs mem, (all_guarded ok).2.2 bs mem⟩⟩

-- Bodies precede stdout and stderr. Headers are scanned but omitted.
example : release ⟨id,id,id⟩ ⟨none,none,[]⟩ (some [10])
    ⟨(true,[1]), (true,[2]), (true,[3]), [(true,[4]), (true,[5])]⟩ true true =
      some [[4],[5],[1],[2]] := by decide

-- A clean aggregate can hide a leading escape in an individual body.
-- The previous file ends in a backslash, consuming the body's first one.
example :
    let x : Capture := ⟨(true,[]), (true,[]), (true,[92]), [(true,[92,117,48,48,54,49])]⟩
    let k : Credentials := ⟨none, none, ["a"]⟩
    checked ⟨id,id,id⟩ k (some [10]) (files x) = true ∧
      release ⟨id,id,id⟩ k (some [10]) x false false = none := by decide

-- Conversely an echo split across two captures must fail the combined scan.
example :
    let x : Capture := ⟨(true,[97]), (true,[98]), (true,[]), []⟩
    let k : Credentials := ⟨none, none, ["ab"]⟩
    (files x).all (fun f => passed (codecs ⟨id,id,id⟩) k [f]) = true ∧
      release ⟨id,id,id⟩ k (some [10]) x true true = none := by decide

end SoraSwap.CurlRelease
