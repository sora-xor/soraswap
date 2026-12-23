import SoraSwap.ClientOutput

/-!
Testnet branch of secure_client_config.py. The current constants are supplied
by common.sh. Assume the intended helper and --public-env testnet with those
exact --taira-* arguments. The Python executable also accepts other arguments.
Model the identity projection after TOML decoding and profile strip().lower().
The optional public network file contains its decoded ASCII characters.
File access, parsing, hash/CRC, URL, production, key and output checks can
reject additional inputs. Assume successful serialization preserves the
selected values. No assertion about the remote peer, key ownership, agreement
of public/private keys, or the identity of any later read or later signer.
-/
namespace SoraSwap.ClientIdentity
open ClientOutput

structure Identity where
  chain : String
  network : String
  discriminant : Int
  deriving DecidableEq

namespace Source

def taira : Identity :=
  ⟨"fc56984b-2be7-431d-840e-21514d1883f0",
   "hash:82531CE8EAE8BFF6BEECA4698BFD13A3BC8BEC5F0EE0D23D428C97FC17AB0F3B#3E94", 369⟩

def retired := ["SORASWAP_TESTNET_CHAIN_ID", "SORASWAP_TESTNET_CHAIN_DISCRIMINANT"]

def expected (name : String) : Option Int :=
  if name = "taira" then some 369 else if name = "minamoto" then some 753 else none

end Source

open Source

/-- Distinguish non-integer TOML values, including booleans, from integers. -/
inductive Value where
  | absent | text (name : String) | number (value : Int) | other
  deriving DecidableEq

structure Account where
  profile : Value
  explicit : Value

def normalized : Value → Option String
  | .absent => some ""
  | .text name => some name
  | _ => none

def integer : Value → Option (Option Int)
  | .absent => some none
  | .number n => if 1 ≤ n ∧ n ≤ 65535 then some (some n) else none
  | _ => none

/-- Outer none means a configuration error. Inner none is missing data. -/
def resolve (a : Account) : Option (Option Int) := do
  let d ← integer a.explicit
  let name ← normalized a.profile
  if name = "" then return d
  let n ← expected name
  if d.isSome && d != some n then none else some (some n)

def Compatible (a : Account) : Prop :=
  (a.explicit = .absent ∧ a.profile = .text "taira") ∨
  (a.explicit = .number 369 ∧
    (a.profile = .absent ∨ a.profile = .text "" ∨ a.profile = .text "taira"))

theorem resolves_taira (a : Account) : resolve a = some (some 369) ↔ Compatible a := by
  rcases a with ⟨profile, explicit⟩
  cases profile <;> cases explicit <;>
    simp [resolve, integer, normalized, expected, Compatible] <;>
    grind

theorem missing (a : Account) (h : resolve a = some none) :
    a.explicit = .absent ∧ (a.profile = .absent ∨ a.profile = .text "") := by
  rcases a with ⟨profile, explicit⟩
  cases profile <;> cases explicit <;>
    simp [resolve, integer, normalized, expected] at * <;> grind

structure Request where
  chain : String
  inlineId : Option String
  file : Option (List Char)
  account : Account

/-- A filename and inline value cannot both be present. Remove exactly
one final LF, with no trimming of the remaining bytes. -/
def readNetwork (q : Request) : Option String :=
  match q.inlineId, q.file with
  | some n, none => some n
  | none, some line =>
    match line.reverse with
    | '\n' :: xs => some (String.ofList xs.reverse)
    | _ => none
  | _, _ => none

def ExactSource (q : Request) (n : String) : Prop :=
  (q.inlineId = some n ∧ q.file = none) ∨
    (q.inlineId = none ∧ q.file = some (n.toList ++ ['\n']))

theorem exact_source (q : Request) (n : String) :
    readNetwork q = some n ↔ ExactSource q n := by
  rcases q with ⟨chain, inlineId, file, account⟩
  cases inlineId <;> cases file <;> simp [readNetwork, ExactSource]
  rename_i line
  constructor
  · split
    next xs eq =>
      intro ok
      have eqStr := Option.some.inj ok
      rw [← eqStr, String.toList_ofList, ← List.reverse_cons, ← eq, List.reverse_reverse]
    next => simp
  · rintro rfl
    simp

abbrev Present := String → Bool

/-- The identity flags are values supplied to the CLI. The two unsupported
environment overrides are tested for presence, even when their value is empty. -/
def validate (flags : Identity) (env : Present) (a : Account)
    (chain network : String) (d : Option Int) : Bool :=
  if retired.any env then false
  else if chain != flags.chain then false
  else if network != flags.network then false
  else match d with
    | none => normalized a.profile == some "taira"
    | some n => n == flags.discriminant

def NoOverrides (env : Present) :=
  env "SORASWAP_TESTNET_CHAIN_ID" = false ∧ env "SORASWAP_TESTNET_CHAIN_DISCRIMINANT" = false

theorem fallback (flags : Identity) (env : Present) (a : Account) (chain network : String) :
    validate flags env a chain network none = true ↔
      NoOverrides env ∧ chain = flags.chain ∧ network = flags.network ∧ a.profile = .text "taira" := by
  cases h : a.profile <;>
    simp [validate, NoOverrides, retired, h, normalized] <;> grind

/-- Unlike a direct call to the validator on hand-constructed metadata,
the loader resolves named profiles first. Missing metadata cannot pass. -/
theorem resolved (flags : Identity) (env : Present) (a : Account) (chain network : String)
    (d : Option Int) (read : resolve a = some d) :
    validate flags env a chain network d = true ↔
      NoOverrides env ∧ chain = flags.chain ∧ network = flags.network ∧
      d = some flags.discriminant := by
  cases d with
  | none =>
    rw [fallback]
    have := missing a read
    grind
  | some n => simp [validate, NoOverrides, retired] <;> grind

def select (flags : Identity) (env : Present) (q : Request) : Option Identity :=
  (readNetwork q).bind fun n =>
  (resolve q.account).bind fun d =>
  if validate flags env q.account q.chain n d then
    some ⟨q.chain, n, d.getD flags.discriminant⟩
  else none

def Canonical (env : Present) (q : Request) :=
  NoOverrides env ∧ q.chain = taira.chain ∧ ExactSource q taira.network ∧ Compatible q.account

theorem selected (env : Present) (q : Request) (result : Identity) :
    select taira env q = some result ↔ Canonical env q ∧ result = taira := by
  simp only [select, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨n,net,d,read,ok⟩
    split at ok
    · rename_i passed
      obtain ⟨clear,chain,network,disc⟩ := (resolved _ _ _ _ _ _ read).mp passed
      subst n d
      rw [chain] at ok
      exact ⟨⟨clear,chain,(exact_source _ _).mp net,(resolves_taira _).mp read⟩,
        (Option.some.inj ok).symm⟩
    · contradiction
  · rintro ⟨⟨clear,chain,network,account⟩,rfl⟩
    have read : resolve q.account = some (some taira.discriminant) :=
      (resolves_taira _).mpr account
    refine ⟨_, (exact_source _ _).mpr network, _, read, ?_⟩
    rw [ite_eq_left ((resolved _ _ _ _ _ _ read).mpr ⟨clear,chain,rfl,rfl⟩), chain]
    rfl

inductive Action where
  | metadata | curl | authToml | privateKeyFile | materialize
  deriving DecidableEq

def mode : Action → Mode
  | .metadata => .metadata
  | .curl => .curl
  | .authToml => .authToml
  | .privateKeyFile => .privateKeyFile
  | .materialize => .materialize

structure Result where
  selected : Identity
  rendered : Option Identity
  out : List Field
  payload : List Field

/-- Identity-checked output shapes for inspect, private-key-file and
materialize. A private key override changes only the materialized key field. -/
def invoke (flags : Identity) (env : Present) (q : Request) (a : Action)
    (auth override : Bool) : Option Result :=
  (select flags env q).map fun m =>
    ⟨m, if a = .materialize then some { m with discriminant := flags.discriminant } else none,
      stdout auth (mode a), file auth override (mode a)⟩

theorem successful {env : Present} {q : Request} {a : Action} {auth override : Bool}
    {r : Result} (ok : invoke taira env q a auth override = some r) :
    Canonical env q ∧ r.selected = taira ∧
    r.rendered = (if a = .materialize then some taira else none) ∧
    Field.configKey ∉ r.out ∧ Field.overrideKey ∉ r.out ∧
    (Field.configKey ∈ r.payload ↔ a = .privateKeyFile ∨ (a = .materialize ∧ override = false)) ∧
    (Field.overrideKey ∈ r.payload ↔ a = .materialize ∧ override = true) := by
  obtain ⟨m,checked,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨bound,rfl⟩ := (selected _ _ _).mp checked
  have noKeys := stdout_policy auth (mode a)
  obtain ⟨config,other,_⟩ := file_policy auth override (mode a)
  refine ⟨bound,rfl,rfl,noKeys.1,noKeys.2.1,?_,?_⟩
  · cases a <;> simpa [mode] using config
  · cases a <;> simpa [mode] using other

end SoraSwap.ClientIdentity
