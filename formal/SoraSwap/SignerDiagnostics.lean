import SoraSwap.Privacy

/-!
The configured signer path in scripts/serve_contract_console.py.
The projection is checked by scripts/check_signer_diagnostics.py. Inputs
cover either a decoder rejection or a config accepted by the other checks.
This model takes the converter result after authority validation.
Authority.lean proves that check for Ed25519. Other schemes trust the CLI. Its stdout
is modeled after splitting, stripping and dropping blank lines. When the
public key is a placeholder the unused converter result can be arbitrary.
-/

namespace SoraSwap.SignerDiagnostics

open Privacy

structure Flags where
  basename : String
  publicPlaceholder : Bool
  privatePlaceholder : Bool
  reservedEndpoint : Bool
  requested : Option String

inductive Run where
  | workspace (reason : String)
  | executable (path : String)
  | invalidPrefix (reason : String)
  | exception (detail : String)
  | finished (code : Int) (stdout : List String) (stderr : String)

inductive Outcome where
  | malformed (detail : String)
  | parsed (run : Run)

abbrev Report := Option String × List String

namespace Projection

def command (tool networkPrefix publicKey : String) :=
  [tool, "--output-format", "text", "tools", "address", "convert", "--network-prefix", networkPrefix, publicKey]

def convert : Run → Option String × Option String
  | .workspace _ => (none, some "unable to locate the Iroha workspace; set SORASWAP_IROHA_ROOT")
  | .executable _ => (none, some "missing executable iroha CLI; check SORASWAP_IROHA_CLI_BIN")
  | .invalidPrefix _ => (none, some "invalid authority network prefix; check the chain discriminant")
  | .exception _ => (none, some "failed to derive authority with sibling iroha CLI")
  | .finished code lines _ =>
    if code ≠ 0 then (none, some "failed to derive authority with sibling iroha CLI")
    else match lines.reverse with
      | [] => (none, some "failed to derive authority: empty iroha CLI output")
      | last :: _ => (some last, none)

def warnings (p : Flags) : List String :=
  (if p.publicPlaceholder then ["public key in " ++ p.basename ++ " still uses placeholder content"] else []) ++
  (if p.privatePlaceholder then ["private key in " ++ p.basename ++ " still uses placeholder content"] else []) ++
  (if p.reservedEndpoint then ["torii_url in " ++ p.basename ++ " still uses placeholder or local endpoint content"] else [])

def finish (p : Flags) (authority warning : Option String) : Report :=
  let initial := warnings p ++ warning.toList
  (authority, if authority.isNone then initial ++ ["no authority configured; provide --authority ENV=I105... or use a signer config that can be derived"] else initial)

def bind (p : Flags) (derived warning : Option String) : Except String Report :=
  if p.publicPlaceholder then .ok (finish p p.requested none)
  else if p.requested.isSome then
    if derived.isNone then .error "authority override cannot be verified against the configured signer public key"
    else if p.requested ≠ derived then .error "authority override does not match the configured signer public key"
    else .ok (finish p derived warning)
  else .ok (finish p derived warning)

def load (p : Flags) : Outcome → Except String Report
  | .malformed _ => .error "signer config is not valid UTF-8 TOML"
  | .parsed run => bind p (convert run).1 (convert run).2

end Projection

open Projection

theorem converter_command (tool networkPrefix publicKey : String) :
    command tool networkPrefix publicKey =
      [tool, "--output-format", "text", "tools", "address", "convert",
        "--network-prefix", networkPrefix, publicKey] := by
  rfl

/-- The allowed disclosures include the failure class. All process failures
    share one class, regardless of the exit code, output or exception text. -/
inductive Release where
  | workspace | executable | invalidPrefix | failed | empty
  | authority (value : String)

def release : Run → Release
  | .workspace _ => .workspace
  | .executable _ => .executable
  | .invalidPrefix _ => .invalidPrefix
  | .exception _ => .failed
  | .finished code lines _ =>
    if code = 0 then
      match lines.getLast? with
      | none => .empty
      | some last => .authority last
    else .failed

def disclosure : Release → Option String × Option String
  | .workspace => (none, some "unable to locate the Iroha workspace; set SORASWAP_IROHA_ROOT")
  | .executable => (none, some "missing executable iroha CLI; check SORASWAP_IROHA_CLI_BIN")
  | .invalidPrefix => (none, some "invalid authority network prefix; check the chain discriminant")
  | .failed => (none, some "failed to derive authority with sibling iroha CLI")
  | .empty => (none, some "failed to derive authority: empty iroha CLI output")
  | .authority last => (some last, none)

theorem converter_exact (r : Run) : convert r = disclosure (release r) := by
  cases r with
  | finished code lines stderr =>
    by_cases h : code = 0
    · simp only [convert, release, h, ne_eq, not_true_eq_false, ite_false, ite_true,
        ← List.head?_reverse]
      cases lines.reverse <;> rfl
    · simp [convert, release, h, disclosure]
  | _ => rfl

theorem override_checked (p : Flags) (a : String) (r : Run)
    (key : p.publicPlaceholder = false) (requested : p.requested = some a) :
    (∃ report, load p (.parsed r) = .ok report) ↔ release r = .authority a := by
  simp only [load, converter_exact, Projection.bind, key, requested]
  cases release r <;> simp [disclosure]
  split
  · simp_all [finish]
  · simp_all
    exact Ne.symm ‹a ≠ _›

/-- The observation of an invalid config has no detail. For validated
    configs only the selected public CLI result can matter. -/
def observation (p : Flags) : Outcome → Option (Option Release)
  | .malformed _ => none
  | .parsed r => some (if p.publicPlaceholder then none else some (release r))

theorem diagnostics_noninterference (p : Flags) (x y : Outcome)
    (same : observation p x = observation p y) : load p x = load p y := by
  cases x <;> cases y <;> simp [observation, load, converter_exact] at *
  by_cases skip : p.publicPlaceholder = true
  · simp [Projection.bind, skip]
  · simp [skip] at same
    rw [same]

/-- Use the extracted snapshot fields. The encoders include deterministic
    path redaction and serialization. All other metadata and the availability
    flags are held fixed as in Privacy.public_noninterference. -/
structure Display where
  visible : Visible
  authority : Option String → String
  warnings : List String → String

def snapshot (d : Display) (s : Secrets) (report : Report) :=
  let field := fun k =>
    if k = "signer.authority" then d.authority report.1
    else if k = "[redact_local_warning_paths(warning) for warning in signer.warnings]"
      then d.warnings report.2
    else d.visible.field k
  project Source.snapshot { d.visible with field := field } s

def publish (d : Display) (s : Secrets) (p : Flags) (o : Outcome) :=
  (load p o).map (snapshot d s)

theorem selected_fields (d : Display) (s : Secrets) (report : Report) :
    ("authority", d.authority report.1) ∈ snapshot d s report ∧
    ("warnings", d.warnings report.2) ∈ snapshot d s report := by
  simp [snapshot, project, Source.snapshot, Privacy.read]

/-- No equality of raw warnings, private keys, Basic auth or parser error
    text is required. Both loader errors and successful snapshots are covered. -/
theorem snapshot_noninterference (d : Display) (s t : Secrets) (p : Flags) (x y : Outcome)
    (same : observation p x = observation p y) :
    publish d s p x = publish d t p y := by
  unfold publish
  rw [diagnostics_noninterference p x y same]
  cases load p y with
  | error => rfl
  | ok report =>
    suffices snapshot d s report = snapshot d t report by
      exact congrArg Except.ok this
    unfold snapshot project
    apply List.map_congr_left
    rintro ⟨name, i⟩ member
    have safe : publicInput i = true :=
      List.all_eq_true.mp only_permitted_inputs.1 _ (List.mem_append_left _ member)
    cases i <;> simp_all only [publicInput, Privacy.read, Bool.false_eq_true]

theorem failed_output_hidden (d : Display) (s t : Secrets) (p : Flags) (code : Int)
    (stdout : List String) (stderr detail : String) (failed : code ≠ 0) :
    publish d s p (.parsed (.finished code stdout stderr)) =
      publish d t p (.parsed (.exception detail)) := by
  apply snapshot_noninterference
  simp [observation, release, failed]

end SoraSwap.SignerDiagnostics
