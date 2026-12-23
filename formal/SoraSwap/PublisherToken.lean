/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ClientCleanup
import SoraSwap.ClientEcho

/-! The optional SoraCloud binding. Public inputs include the generated paths,
    the existence of a token and the decision to publish. The initial shell
    receives the credential. The modeled observer sees arguments and the
    inherited environment of its external children, not stdin or file data. -/
namespace SoraSwap.PublisherToken

open Privacy (Bytes)
open ClientEcho (Credentials utf8)
open FileIdentity (Stamp)

structure Public where
  config : String
  service : String
  binding : String
  origin : String

abbrev Env := List (String × String)

namespace Projection

def removed := ["SORASWAP_TORII_API_TOKEN", "api_token_value",
  "config_set_output_raw", "config_set_stderr_raw"]

def childEnv (env : Env) := env.filter fun p => !removed.contains p.1

def args (p : Public) (file : Option String) :=
  ["--machine", "--output-format", "json", "--config", p.config,
    "soracloud", "service", "config-set", "--service-name", p.service,
    "--config-name", "torii/app_api_binding", "--value-file", p.binding,
    "--torii-url", p.origin] ++
  match file with
  | none => []
  | some path => ["--api-token-file", path]

/-- A missing staging result or an empty path aborts a requested token
    handoff. An empty input selects the command without the API token. -/
def launch (p : Public) (env : Env) (token : String) (staged : Option String) :
    Option (List String × Env) :=
  if token = "" then some (args p none, childEnv env)
  else do
    let path ← staged
    if path = "" then none else some (args p (some path), childEnv env)

def stage (token : String) : Bytes := utf8 token ++ [10]

def acceptable (bs : Bytes) :=
  !bs.isEmpty && bs.all (fun b => 33 ≤ b.toNat && b.toNat ≤ 126)

def parse (raw : Bytes) : Option Bytes :=
  let token := if raw.getLast? = some 10 then raw.dropLast else raw
  if raw.length ≤ 65536 && acceptable token then some token else none

/-- File-backed route only. Failure to read never becomes a request
    without a token. The CLI rejects conflicting options. -/
def header (inlinePresent : Bool) (read : Option Bytes) :=
  if inlinePresent then none else read.bind parse

def keys (k : Credentials) (token : String) : Credentials :=
  { k with files := [token] }

def response (c : ResponseTokens.Codecs) (k : Credentials) (token : String)
    (stdout stderr : Bytes) : Option (Bytes × Bytes) :=
  if ClientEcho.Projection.passed c (keys k token) [(true,stdout ++ [10] ++ stderr)]
    then some (stdout, stderr) else none

end Projection

open Projection

theorem scrub (env : Env) : ∀ pair ∈ childEnv env, pair.1 ∉ removed := by
  simp [childEnv]

theorem inherited (env : Env) (s previous out err : String) :
    childEnv (("SORASWAP_TORII_API_TOKEN",s) :: ("api_token_value",previous) ::
      ("config_set_output_raw",out) :: ("config_set_stderr_raw",err) :: env) = childEnv env := by
  simp [childEnv, removed]

theorem no_downgrade (p : Public) (env : Env) {token : String} (nonempty : token ≠ "") :
    launch p env token none = none ∧ launch p env token (some "") = none := by
  simp [launch, nonempty]

/-- Vary the secret and any inherited copies in the cleared slots.
    Neither an argument nor an exported variable depends on their values. -/
theorem child_noninterference (p : Public) (path : Option String)
    {s t : String} {e f : Env} (present : s ≠ "") (other : t ≠ "")
    (publicEnv : childEnv e = childEnv f) :
    launch p e s path = launch p f t path := by
  simp [launch, present, other, publicEnv]

theorem denied (inlinePresent : Bool) (read : Option Bytes)
    (bad : inlinePresent = true ∨ read = none) : header inlinePresent read = none := by
  rcases bad with h | h <;> simp [header, h]

def Valid (s : String) : Prop :=
  (utf8 s).length < 65536 ∧ utf8 s ≠ [] ∧
  ∀ b ∈ utf8 s, 33 ≤ b.toNat ∧ b.toNat ≤ 126

theorem header_iff (s : String) (out : Bytes) :
    header false (some (stage s)) = some out ↔ Valid s ∧ utf8 s = out := by
  simp [header, parse, stage, acceptable, Valid, List.all_eq_true]
  grind

theorem no_header_injection {raw value : Bytes}
    (allowed : header false (some raw) = some value) :
    raw.length ≤ 65536 ∧ value ≠ [] ∧ 10 ∉ value ∧ 13 ∉ value ∧ 0 ∉ value := by
  simp [header, parse, acceptable, List.all_eq_true] at allowed
  obtain ⟨⟨limit, nonempty, visible⟩, rfl⟩ := allowed
  refine ⟨limit, nonempty, ?_, ?_, ?_⟩ <;> intro inside <;>
    have impossible := (visible _ inside).1 <;> contradiction

/-- The bytes from every write, including short writes, parse back to the
    very token covered by the echo check. Reading the staged file requires
    file identity and content to remain stable until use. -/
theorem handoff {user : Nat} {opened fd final : Stamp} {chunks : List ClientOutput.Chunk}
    (p : Public) (env : Env) (name : String) (named : name ≠ "")
    (s : String) (valid : Valid s)
    (writes : ClientOutput.Writes user opened 0 (stage s) chunks)
    (checked : ClientOutput.outputCheck user (stage s).length opened fd final) :
    launch p env s (some name) = some (args p (some name), childEnv env) ∧
    ClientOutput.privateOutput user (stage s).length opened fd final ∧
    header false (some (chunks.flatMap ClientOutput.Chunk.bytes)) = some (utf8 s) ∧
    ClientCleanup.Projection.single user ⟨name, some (opened.dev,opened.ino), final, final, final⟩ = true := by
  have nonempty : s ≠ "" := fun eq => valid.2.1 (by rw [eq]; rfl)
  refine ⟨by simp [launch, nonempty, named], ClientOutput.checked_path _ _ _ _ _ checked,
    ?_, ClientCleanup.published_file name checked⟩
  rw [(ClientOutput.exact_writes writes).1]
  exact (header_iff ..).mpr ⟨valid,rfl⟩

theorem checked_reply {c : ResponseTokens.Codecs} {k : Credentials} {s : String}
    {out err : Bytes} {released : Bytes × Bytes} (valid : Valid s)
    (ok : response c k s out err = some released) :
    released = (out, err) ∧
    let stream := out ++ [10] ++ err
    ¬ List.IsInfix (utf8 s) stream ∧
    ¬ List.IsInfix (utf8 s) (OutputEscapes.decode stream) := by
  unfold response at ok
  split at ok
  · rename_i pass
    have nonempty : s ≠ "" := fun eq => valid.2.1 (by rw [eq]; rfl)
    have secret : ClientEcho.Covered c (keys k s) s :=
      ⟨nonempty,s,.file (by simp [keys]),.inl rfl⟩
    have clean := ((ClientEcho.passed_iff _).mp pass).2.2.1 s secret
    exact ⟨(Option.some.inj ok).symm, by simpa using clean⟩
  · contradiction

end SoraSwap.PublisherToken
