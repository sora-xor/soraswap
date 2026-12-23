import SoraSwap.FileIdentity

/-!
Successful output projections of scripts/secure_client_config.py, checked
against selected Python syntax by scripts/check_client_output.py. A line is
represented by its value before print adds a newline. File fields are logical
payload components before encoding, not a model of TOML parsing.

The model fixes all public values, including account.public_key, profile,
URLs, metadata (including size and timestamps), auth presence, CLI family,
temporary directory and the allocated filenames. These must not themselves
carry copied secrets. Assume deterministic encoders with only the shown inputs,
faithful standard streams, and that file writes target distinct private objects,
not stdout. No guarantees about errors, exit status, success/failure, timing,
subprocesses, filesystem races, or consumers of printed paths. The credential
check command is a separate filter, not a wrapper around other commands.
-/
namespace SoraSwap.ClientOutput
open Privacy FileIdentity

inductive Mode where
  | metadata | curl | authToml
  | materialize | treasuryRead | treasuryCreate | privateKeyFile | writeSecret
  | assertOutputClean | unlinkOwned | createOwnedDir | cleanupOwnedDir
  deriving DecidableEq

inductive Field where
  | metadata | origin | anonymous | authSection | login | password | basicHeader
  | treasuryPublic | filePath | dirPath
  | configPublic | configKey | overrideKey | stdin
  deriving DecidableEq

/-- The two credential-bearing inspect modes differ when Basic auth is absent. -/
def stdout (auth : Bool) : Mode → List Field
  | .metadata => [.metadata]
  | .curl => [.origin, if auth then .basicHeader else .anonymous]
  | .authToml => if auth then [.authSection, .login, .password] else []
  | .treasuryRead => [.treasuryPublic]
  | .privateKeyFile | .materialize | .writeSecret => [.filePath]
  | .createOwnedDir => [.dirPath]
  | .treasuryCreate | .assertOutputClean | .unlinkOwned | .cleanupOwnedDir => []

/-- A successful treasury creation requires both overrides. The configPublic
    component includes all non-secret rendered fields, including the chosen
    public key. A raw stdin file can itself contain arbitrary secrets. -/
def file (auth hasOverride : Bool) : Mode → List Field
  | .privateKeyFile => [.configKey]
  | .writeSecret => [.stdin]
  | .materialize => [.configPublic, if hasOverride then .overrideKey else .configKey] ++
      (if auth then [.login, .password] else [])
  | .treasuryCreate => [.configPublic, .overrideKey] ++
      (if auth then [.login, .password] else [])
  | _ => []

def releasesAuth (auth : Bool) (m : Mode) : Prop :=
  auth = true ∧ (m = .curl ∨ m = .authToml)

theorem stdout_policy (auth : Bool) (m : Mode) :
    let out := stdout auth m
    Field.configKey ∉ out ∧ Field.overrideKey ∉ out ∧ Field.stdin ∉ out ∧
    ((Field.login ∈ out ∨ Field.password ∈ out ∨ Field.basicHeader ∈ out) ↔
      releasesAuth auth m) ∧
    (Field.filePath ∈ out ↔ m = .materialize ∨ m = .privateKeyFile ∨ m = .writeSecret) ∧
    (Field.metadata ∈ out ↔ m = .metadata) ∧
    (Field.treasuryPublic ∈ out ↔ m = .treasuryRead) := by
  cases auth <;> cases m <;> simp [releasesAuth, stdout]

theorem file_policy (auth hasOverride : Bool) (m : Mode) :
    let out := file auth hasOverride m
    (Field.configKey ∈ out ↔ m = .privateKeyFile ∨ (m = .materialize ∧ hasOverride = false)) ∧
    (Field.overrideKey ∈ out ↔ m = .treasuryCreate ∨ (m = .materialize ∧ hasOverride = true)) ∧
    (Field.stdin ∈ out ↔ m = .writeSecret) ∧
    (Field.configPublic ∈ out ↔ m = .materialize ∨ m = .treasuryCreate) ∧
    (Field.login ∈ out ↔ Field.password ∈ out) ∧
    (Field.password ∈ out ↔ auth = true ∧ (m = .materialize ∨ m = .treasuryCreate)) := by
  cases auth <;> cases hasOverride <;> cases m <;> decide

structure Encoders where
  json : List (String × String) → String
  toml : String → String
  base64 : String → String

structure Public where
  inputs : Visible
  treasuryPublic : String
  filePath : String
  dirPath : String
  configPublic : String

structure Secret where
  configKey : String
  overrideKey : String
  stdin : String
  login : String
  password : String

/-- Reuse the checked metadata projection instead of treating inspect's
    serialized JSON as an unconstrained output. -/
def metadataValues (v : Visible) (s : Secret) :=
  project Source.metadata v ⟨s.configKey, s.login ++ ":" ++ s.password⟩

theorem metadata_public (v : Visible) (s t : Secret) :
    metadataValues v s = metadataValues v t := by
  unfold metadataValues project
  apply List.map_congr_left
  rintro ⟨name, i⟩ member
  have safe : publicInput i = true :=
    List.all_eq_true.mp only_permitted_inputs.1 _ (List.mem_append_right _ member)
  cases i <;> simp_all only [publicInput, Privacy.read, Bool.false_eq_true]

def value (e : Encoders) (p : Public) (s : Secret) : Field → String
  | .metadata => e.json (metadataValues p.inputs s)
  | .origin => p.inputs.field "origin"
  | .anonymous => "-"
  | .authSection => "[basic_auth]"
  | .login => "web_login = " ++ e.toml s.login
  | .password => "password = " ++ e.toml s.password
  | .basicHeader => "header = \"Authorization: Basic " ++
      e.base64 (s.login ++ ":" ++ s.password) ++ "\""
  | .treasuryPublic => p.treasuryPublic
  | .filePath => p.filePath
  | .dirPath => p.dirPath
  | .configPublic => p.configPublic
  | .configKey => s.configKey
  | .overrideKey => s.overrideKey
  | .stdin => s.stdin

def lines (e : Encoders) (p : Public) (s : Secret) (m : Mode) :=
  (stdout p.inputs.authPresent m).map (value e p s)

/-- At fixed public inputs, neither private key nor raw stdin influences
    stdout. The login and password need only agree on the two modes that
    deliberately disclose them when credentials are configured. -/
theorem stdout_noninterference (e : Encoders) (p : Public) (s t : Secret) (m : Mode)
    (allowed : releasesAuth p.inputs.authPresent m → s.login = t.login ∧ s.password = t.password) :
    lines e p s m = lines e p t m := by
  apply List.map_congr_left
  intro f member
  obtain ⟨hk, ho, hi, auth, _⟩ := stdout_policy p.inputs.authPresent m
  cases f
  case metadata => exact congrArg e.json (metadata_public p.inputs s t)
  all_goals try rfl
  · rw [value, value, (allowed (auth.mp (.inl member))).1]
  · rw [value, value, (allowed (auth.mp (.inr (.inl member)))).2]
  · obtain ⟨login, password⟩ := allowed (auth.mp (.inr (.inr member)))
    rw [value, value, login, password]
  · exact False.elim (hk member)
  · exact False.elim (ho member)
  · exact False.elim (hi member)

/-- The same guard runs before each write and after fsync. Identity is a
    metadata snapshot. A later filesystem change can invalidate the sample. -/
def outputCheck (user expected : Nat) (opened fd path : Stamp) : Prop :=
  ¬ (fd.dev ≠ opened.dev ∨ fd.ino ≠ opened.ino ∨ fd.kind ≠ 32768 ∨
     fd.mode ≠ 384 ∨ fd.nlink ≠ 1 ∨ fd.size ≠ expected ∨ fd.uid ≠ user) ∧
  ¬ fd ≠ path

def privateOutput (user expected : Nat) (opened fd path : Stamp) : Prop :=
  path = fd ∧ path.dev = opened.dev ∧ path.ino = opened.ino ∧
    path.kind = 32768 ∧ path.size = expected ∧ privateFile path user

theorem checked_path (user expected : Nat) (opened fd path : Stamp)
    (success : outputCheck user expected opened fd path) :
    privateOutput user expected opened fd path := by
  unfold outputCheck at success
  unfold privateOutput privateFile
  grind

structure Chunk where
  fd : Stamp
  path : Stamp
  bytes : List UInt8

/-- A successful write consumes a positive prefix, possibly a short write.
    Assume os.write consumes exactly the reported prefix of the passed view. -/
inductive Writes (user : Nat) (opened : Stamp) : Nat → List UInt8 → List Chunk → Prop
  | empty (offset) : Writes user opened offset [] []
  | step {offset : Nat} {view : List UInt8} {fd path : Stamp} {n : Nat} {rest : List Chunk}
      (check : outputCheck user offset opened fd path) (progress : 0 < n)
      (fits : n ≤ view.length)
      (tail : Writes user opened (offset + n) (view.drop n) rest) :
      Writes user opened offset view (⟨fd, path, view.take n⟩ :: rest)

/-- The emitted prefixes concatenate to the original input. Before every
    chunk, including each retry, the sampled path is private and its size is
    the number of bytes consumed so far. -/
theorem exact_writes {user offset : Nat} {opened : Stamp} {view : List UInt8} {chunks : List Chunk}
    (h : Writes user opened offset view chunks) :
    chunks.flatMap Chunk.bytes = view ∧
    ∀ prior c suffix, chunks = prior ++ c :: suffix →
      privateOutput user (offset + (prior.flatMap Chunk.bytes).length) opened c.fd c.path ∧
      0 < c.bytes.length := by
  induction h with
  | empty =>
    refine ⟨rfl, ?_⟩
    intro prior c suffix
    cases prior <;> simp
  | @step offset view fd path n rest check progress fits tail ih =>
    refine ⟨by simp [ih.1], ?_⟩
    intro prior c suffix eq
    cases prior with
    | nil =>
      obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact ⟨checked_path _ _ _ _ _ check, by simpa [Nat.min_eq_left fits] using progress⟩
    | cons first more =>
      obtain ⟨rfl, later⟩ := List.cons.inj eq
      simpa [Nat.min_eq_left fits, Nat.add_assoc] using ih.2 more c suffix later

end SoraSwap.ClientOutput
