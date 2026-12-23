import SoraSwap.Persistence

/-!
Credential classification is applied to a copy of a field name. The host
provides the lowercased string. Unicode case conversion (including expansion
to more than one code point) is outside this proof. We also cover arbitrary
ASCII case choices for all names on the extracted lists.
-/
namespace SoraSwap.FieldNames
open Privacy Privacy.Source

def keep (c : Char) : Bool :=
  decide ('a' ≤ c ∧ c ≤ 'z' ∨ '0' ≤ c ∧ c ≤ '9')

def project (lowered : String) : String := String.ofList (lowered.toList.filter keep)

def names := requestKeys ++ largeKeys ++ consoleKeys ++ traderKeys ++ evidenceKeys

private theorem ascii (key : String) (h : key ∈ names) :
    ∀ c ∈ key.toList, keep c = true ∧ c.toLower = c ∧ c.toUpper.toLower = c := by
  have all : ∀ k ∈ requestKeys ++ largeKeys,
      ∀ c ∈ k.toList, keep c = true ∧ c.toLower = c ∧ c.toUpper.toLower = c := by
    decide
  obtain ⟨_, hc, ht, he, _⟩ := key_policy
  apply all
  simp only [names, hc, ht, he, List.mem_append] at h ⊢
  rcases h with ((same | field) | field) | field
  · exact same
  all_goals exact Or.inl field

/-- The ASCII projection cannot lose a previously classified credential
or signing field. The previous Unicode predicate may retain *any* additional
characters, as long as it retains ASCII lowercase letters and digits. -/
theorem preserves (old : Char → Bool) (superset : ∀ c, keep c = true → old c = true)
    (lowered : String)
    (known : String.ofList (lowered.toList.filter old) ∈ names) :
    project lowered = String.ofList (lowered.toList.filter old) := by
  have fixed := ascii _ known
  simp only [String.toList_ofList] at fixed
  have unchanged : (lowered.toList.filter old).filter keep = lowered.toList.filter old :=
    List.filter_eq_self.mpr fun c h => (fixed c h).1
  rw [List.filter_filter] at unchanged
  have both : (fun c => keep c && old c) = keep := by
    funext c
    cases h : keep c with
    | false => simp
    | true => simp [superset c h]
  unfold project
  congr 1
  simpa only [both] using unchanged

/-- Between any two characters, before the first or after the last, an
alias can have arbitrarily many characters filtered out after lowercasing.
Case choices are independent at each occurrence. -/
inductive Spelling : List Char → List Char → Prop
  | empty : Spelling [] []
  | skip {key lowered : List Char} (c : Char) (separator : keep c = false) :
      Spelling key lowered → Spelling key (c :: lowered)
  | copy {key lowered : List Char} (c : Char) (upper : Bool) :
      Spelling key lowered →
      Spelling (c :: key) ((if upper then c.toUpper else c).toLower :: lowered)

theorem normalized {key lowered : String} (allowed : key ∈ names)
    (shape : Spelling key.toList lowered.toList) : project lowered = key := by
  have chars := ascii key allowed
  suffices ∀ {xs ys}, Spelling xs ys →
      (∀ c ∈ xs, keep c = true ∧ c.toLower = c ∧ c.toUpper.toLower = c) →
      ys.filter keep = xs by
    simp [project, this shape chars]
  intro xs ys spelling
  induction spelling with
  | empty => simp
  | skip c sep _ ih => intro good; simp [sep, ih good]
  | copy c upper _ ih =>
    intro good
    obtain ⟨kept, ordinary, capital⟩ := good c List.mem_cons_self
    have tail := ih fun d h => good d (List.mem_cons_of_mem _ h)
    cases upper <;> simp [tail, capital, ordinary, kept]

/-- These spellings are rejected on nonblank inputs, omitted from the
history preview, and insensitive to any replacement of the value in
every redacted projection. The intentional public evidence exception
is limited to a separately classified native authorization record. -/
theorem credential_hidden {key lowered : String} (credential : key ∈ requestKeys)
    (shape : Spelling key.toList lowered.toList)
    (sink : Sink) (native : Bool)
    (privateField : ¬ (sink = .evidence ∧ key = "authorization" ∧ native))
    (value other rest : Tree) (nonblank : blank value = false) (details : Persistence.Value) :
    reject (.entry (project lowered) native value rest) = true ∧
    Persistence.visible project (lowered, details) = false ∧
    sanitize sink (.entry (project lowered) native value rest) =
      sanitize sink (.entry (project lowered) native other rest) := by
  have spelled := normalized (key := key) (lowered := lowered) (by simp [names, credential]) shape
  have hide := hide_credentials sink key native credential privateField
  obtain ⟨_, hc, _⟩ := key_policy
  simp [reject, spelled, credential, nonblank, Persistence.visible, hc, sanitize, hide]

end SoraSwap.FieldNames
