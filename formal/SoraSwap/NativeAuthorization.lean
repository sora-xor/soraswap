import SoraSwap.FieldNames

/-!
Public authorization metadata in structured evidence. Each immutable parsed
object has a distinct identity. Comparing labeled objects models Python's
id-based membership on the same live document, including when distinct
objects contain equal fields. Fields have unique raw names per dictionary.
Array items use the empty name. The sibling-list terminator is not JSON null.
-/
namespace SoraSwap.NativeAuthorization

open Privacy Privacy.Source

inductive Json where
  | null
  | text (s : String)
  | number (literal : String)
  | boolean (b : Bool)
  | obj (identity : Nat) (fields : Json)
  | arr (items : Json)
  | field (key : String) (value rest : Json)
  | stop
  deriving DecidableEq

namespace Json

private def lookup (k : String) : Json → Json
  | .field name value rest => if name = k then value else lookup k rest
  | _ => .stop

def get (j : Json) (key : String) : Json :=
  match j with
  | .obj _ fields => lookup key fields
  | _ => .stop

def isString : Json → Bool | .text _ => true | _ => false
def isBool : Json → Bool | .boolean _ => true | _ => false
def isObject : Json → Bool | .obj _ _ => true | _ => false
def isArray : Json → Bool | .arr _ => true | _ => false

def pair (value : Json) (a b : String) : Bool :=
  match value with
  | .obj _ (.field x _ (.field y _ .stop)) => (x == a && y == b) || (x == b && y == a)
  | _ => false

private def values : Json → List Json
  | .field _ x rest => x :: values rest
  | _ => []

def items : Json → List Json
  | .arr xs => values xs
  | _ => []

def objects : Json → List Json
  | .obj i fields => .obj i fields :: objects fields
  | .arr xs => objects xs
  | .field _ x rest => objects x ++ objects rest
  | _ => []

end Json

/-- Python fullmatch with re.ASCII. No Unicode case transformation. -/
def identifier (name : String) : Bool :=
  let start := fun c : Char => c.isAlpha || c == '_'
  match name.toList with
  | [] => false
  | c :: cs => start c && cs.all (fun x => start x || x.isDigit)

def header (m : Json) : Bool :=
  ["code_hash", "abi_hash", "compiler_fingerprint"].all (fun k => (m.get k).isString) &&
  (m.get "entrypoints").isArray && (m.get "permissions").isArray

def declared (m : Json) (name : String) : Bool :=
  identifier name && (m.get "permissions").items.any (fun row => decide (row.get "name" = .text name))

def variant (m policy : Json) : Bool :=
  match policy.get "kind", policy.get "value" with
  | .text kind, .null => kind == "Anyone" || kind == "RuntimeLifecycle"
  | .text "Permission", .text name => declared m name
  | _, _ => false

def policies (document : Json) : List Json :=
  document.objects.flatMap fun m =>
    if header m then
      (m.get "entrypoints").items.filterMap fun entry =>
        let policy := entry.get "authorization"
        if (entry.get "name").isString && policy.pair "kind" "value" && variant m policy then
          some policy
        else none
    else []

def aliasRecord (value : Json) : Bool :=
  let permission := value.get "manage_alias_permission"
  value.pair "account_exists" "manage_alias_permission" &&
  (value.get "account_exists").isBool &&
  permission.pair "name" "payload" &&
  decide (permission.get "name" = .text "CanManageAccountAlias") &&
  (permission.get "payload").isObject

def exempt (document : Json) (key : String) (value : Json) : Bool :=
  key == "authorization" && value.isObject &&
    (decide (value ∈ policies document) || aliasRecord value)

/-- A permission must be declared in the same manifest as this exact
entrypoint policy. Other snapshots cannot contribute names. -/
def Manifest (document policy : Json) : Prop :=
  ∃ m ∈ document.objects, header m = true ∧
    ∃ entry ∈ (m.get "entrypoints").items, (entry.get "name").isString = true ∧
      entry.get "authorization" = policy ∧ policy.pair "kind" "value" = true ∧
      ((policy.get "kind" = .text "Anyone" ∨ policy.get "kind" = .text "RuntimeLifecycle") ∧
        policy.get "value" = .null ∨
       policy.get "kind" = .text "Permission" ∧
        ∃ name, policy.get "value" = .text name ∧ identifier name = true ∧
          ∃ row ∈ (m.get "permissions").items, row.get "name" = .text name)

private theorem variant_iff (m p : Json) :
    variant m p = true ↔
      ((p.get "kind" = .text "Anyone" ∨ p.get "kind" = .text "RuntimeLifecycle") ∧
        p.get "value" = .null ∨
       p.get "kind" = .text "Permission" ∧
        ∃ name, p.get "value" = .text name ∧ identifier name = true ∧
          ∃ row ∈ (m.get "permissions").items, row.get "name" = .text name) := by
  unfold variant
  cases p.get "kind" <;> cases p.get "value" <;> simp [declared]
  split <;> simp_all [List.any_eq_true]

theorem policies_iff (document policy : Json) :
    policy ∈ policies document ↔ Manifest document policy := by
  simp only [policies, List.mem_flatMap, Manifest]
  apply exists_congr
  intro m
  by_cases h : header m = true
  · simp only [h, ite_true, true_and, List.mem_filterMap]
    apply and_congr_right
    intro _
    apply exists_congr
    intro entry
    apply and_congr_right
    intro _
    by_cases eq : entry.get "authorization" = policy
    · simp [eq, variant_iff, and_assoc]
      grind
    · split <;> simp [eq]
  · simp [h]

def Alias (value : Json) : Prop :=
  let p := value.get "manage_alias_permission"
  value.pair "account_exists" "manage_alias_permission" = true ∧
    (∃ b, value.get "account_exists" = .boolean b) ∧
    p.pair "name" "payload" = true ∧ p.get "name" = .text "CanManageAccountAlias" ∧
    ∃ id fields, p.get "payload" = .obj id fields

theorem alias_iff (value : Json) : aliasRecord value = true ↔ Alias value := by
  have boolean (x : Json) : x.isBool = true ↔ ∃ b, x = .boolean b := by
    cases x <;> simp [Json.isBool]
  have object (x : Json) : x.isObject = true ↔ ∃ id fields, x = .obj id fields := by
    cases x <;> simp [Json.isObject]
  simp [aliasRecord, Alias, boolean, object, and_assoc]

/-- A decorated or case-changed spelling never grants an exemption, even
if it normalizes to the same credential name. -/
theorem exempt_iff (document : Json) (key : String) (value : Json) :
    exempt document key value = true ↔
    key = "authorization" ∧ value.isObject = true ∧
      (Manifest document value ∨ Alias value) := by
  simp [exempt, policies_iff, alias_iff, and_assoc]

/-- The lowercasing function is supplied by the host. Use the raw key
for the exception and the normalized copy for credential detection. -/
def encode (lower : String → String) (document : Json) : Json → Tree
  | .null => .null
  | .text s => .text s
  | .number n => .scalar n
  | .boolean b => .scalar (toString b)
  | .stop => .empty
  | .obj _ fields | .arr fields => encode lower document fields
  | .field k v rest =>
    .entry (FieldNames.project (lower k)) (exempt document k v)
      (encode lower document v) (encode lower document rest)

def release (lower : String → String) (document value : Json) :=
  sanitize .evidence (encode lower document value)

theorem mask_ineligible (lower : String → String) (document : Json) (k : String)
    (value rest : Json) (classified : FieldNames.project (lower k) ∈ requestKeys)
    (invalid : ¬ (k = "authorization" ∧ (Manifest document value ∨ Alias value))) :
    release lower document (.field k value rest) =
      .entry (FieldNames.project (lower k)) false marker (release lower document rest) := by
  have denied : exempt document k value = false := by
    apply Bool.eq_false_iff.mpr
    intro allowed
    obtain ⟨raw, _, data⟩ := (exempt_iff _ _ _).mp allowed
    exact invalid ⟨raw, data⟩
  have hide := hide_credentials .evidence _ false classified (by simp)
  simp [release, encode, denied, sanitize, hide]

/-- Every classified field in the output must have the constant marker
or be the recursively sanitized projection of an eligible authorization.
The predicate descends under both forms, including arbitrary alias payloads. -/
def Protected (lower : String → String) (document : Json) : Tree → Prop
  | .entry key native value rest =>
    (key ∈ requestKeys → value = marker ∨
      (key = "authorization" ∧ native = true ∧
       ∃ raw, (Manifest document raw ∨ Alias raw) ∧
         value = release lower document raw)) ∧
    Protected lower document value ∧ Protected lower document rest
  | _ => True

private theorem evidence_summary (name : String) (raw cleaned : Tree) :
    summarize .evidence name raw cleaned = cleaned := by
  cases raw <;> rfl

theorem classified_children (lower : String → String) (document input : Json) :
    Protected lower document (release lower document input) := by
  induction input with
  | obj _ fields ih | arr fields ih => exact ih
  | field key value rest ih it =>
    unfold release at *
    simp only [encode, sanitize, evidence_summary]
    split
    · simp [Protected, marker, it]
    · rename_i visible
      refine ⟨fun h => Or.inr ?_, ih, it⟩
      have granted : FieldNames.project (lower key) = "authorization" ∧
          exempt document key value = true := by
        apply Classical.byContradiction
        intro denied
        exact visible (hide_credentials .evidence _ _ h (fun x => denied x.2))
      exact ⟨granted.1, granted.2, value, ((exempt_iff _ _ _).mp granted.2).2.2, rfl⟩
  | _ => trivial

/-- Only the structural tests are modeled. The phase guard and diagnostic
scanner can reject more evidence on their separate free-text checks. -/
inductive Gate where
  | phase | diagnostic

def permitted (gate : Gate) (value : Json) : Bool :=
  match gate with
  | .phase => decide (value = .text "[redacted]")
  | .diagnostic => decide (value = .null ∨ value = .text "")

def accepts (gate : Gate) (lower : String → String) (document : Json) : Json → Bool
  | .obj _ xs | .arr xs => accepts gate lower document xs
  | .field k v rest =>
    (!requestKeys.contains (FieldNames.project (lower k)) ||
       exempt document k v || permitted gate v) &&
      accepts gate lower document v && accepts gate lower document rest
  | _ => true

def Checked (gate : Gate) (lower : String → String) (document : Json) : Json → Prop
  | .obj _ xs | .arr xs => Checked gate lower document xs
  | .field k v rest =>
    (FieldNames.project (lower k) ∈ requestKeys →
        (k = "authorization" ∧ v.isObject = true ∧ (Manifest document v ∨ Alias v)) ∨
        permitted gate v = true) ∧
      Checked gate lower document v ∧ Checked gate lower document rest
  | _ => True

theorem inspect_children (gate : Gate) (lower : String → String) (document input : Json) :
    accepts gate lower document input = true ↔ Checked gate lower document input := by
  induction input with
  | obj _ _ ih | arr _ ih => exact ih
  | field k v rest ih it =>
    by_cases key : FieldNames.project (lower k) ∈ requestKeys <;>
      simp [Checked, accepts, key, ih, it, exempt_iff, and_assoc]
  | _ => simp [accepts, Checked]

end SoraSwap.NativeAuthorization
