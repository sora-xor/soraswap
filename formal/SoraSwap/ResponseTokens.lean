import SoraSwap.Privacy

/-!
Console upstream body echo policy. Privacy.Tree contains normalized keys, with
"" for array edges. The evidence-only authorization exception is irrelevant.
We model Python sets by membership, so order and duplicate strings do not
matter. Codecs are total functions on encodable strings. The matched response
is decoded text, including any replacement characters, before JSON parsing.
Header values in this model are request headers, with unique case-sensitive
keys. The returned Content-Type is checked alongside the body. Other response
headers, earlier exceptions, partial echoes and transformations
outside the specified forms are outside this result.
-/
namespace SoraSwap.ResponseTokens

open Privacy Privacy.Source

/-- The flag travels down a subtree, never across to its siblings. -/
def visit (sensitive : Bool) : Tree → List String
  | .text s => if sensitive && !s.isEmpty then [s] else []
  | .entry key _ child rest =>
    visit (sensitive || requestKeys.contains key) child ++ visit sensitive rest
  | _ => []

/-- Independent description of a path from the root to a string value.
    Skipping a sibling contributes no key to the path. -/
inductive Path : Tree → List String → String → Prop
  | leaf (s : String) : Path (.text s) [] s
  | child {k a v r ks s} : Path v ks s → Path (.entry k a v r) (k :: ks) s
  | sibling {k a v r ks s} : Path r ks s → Path (.entry k a v r) ks s

theorem visit_iff (t : Tree) (sensitive : Bool) (s : String) :
    s ∈ visit sensitive t ↔
      s ≠ "" ∧ ∃ path, Path t path s ∧ (sensitive || path.any requestKeys.contains) = true := by
  induction t generalizing sensitive with
  | entry key native child rest ih it =>
    rw [visit, List.mem_append, ih, it]
    constructor
    · rintro (⟨ne,ks,p,h⟩ | ⟨ne,ks,p,h⟩)
      · exact ⟨ne,_,.child p,by simpa only [List.any_cons, Bool.or_assoc] using h⟩
      · exact ⟨ne,_,.sibling p,h⟩
    · rintro ⟨ne,ks,p,h⟩
      cases p with
      | child p => exact .inl ⟨ne,_,p,by simpa only [List.any_cons, Bool.or_assoc] using h⟩
      | sibling p => exact .inr ⟨ne,_,p,h⟩
  | text value =>
    constructor
    · simp only [visit]
      split
      · rename_i guard
        simp at guard
        rintro h
        obtain rfl := List.mem_singleton.mp h
        exact ⟨guard.2,[],.leaf _,by simp [guard.1]⟩
      · simp
    · rintro ⟨ne,ks,p,h⟩
      cases p
      simpa [visit, ne, String.isEmpty_iff] using h
  | _ =>
    constructor
    · simp [visit]
    · rintro ⟨_,_,p,_⟩; cases p

/-- Signing data is selected only from the outer dictionary. Contract
    arguments that happen to use the same names do not supply these seeds. -/
def signingSeeds : Tree → List String
  | .entry key _ value rest =>
    let chosen := match value with
      | .text s => if largeKeys.contains key && !s.isEmpty then [s] else []
      | _ => []
    chosen ++ signingSeeds rest
  | _ => []

def Outer (name s : String) : Tree → Prop
  | .entry key _ value rest => (key = name ∧ value = .text s) ∨ Outer name s rest
  | _ => False

theorem signing_iff (payload : Tree) (s : String) :
    s ∈ signingSeeds payload ↔ s ≠ "" ∧ ∃ k ∈ largeKeys, Outer k s payload := by
  induction payload with
  | entry key native child rest _ ih =>
    have here : (∃ k ∈ largeKeys, Outer k s (.entry key native child rest)) ↔
        (key ∈ largeKeys ∧ child = .text s) ∨ ∃ k ∈ largeKeys, Outer k s rest := by
      simp only [Outer]
      grind
    rw [here]
    cases child <;> simp [signingSeeds, ih]
    grind
  | _ => simp [signingSeeds, Outer]

structure Codecs where
  jsonEscape : String → String
  urlQuote : String → String
  base64 : String → String

abbrev Auth := Option (String × String)
abbrev Headers := List (String × String)

def headerNames : List String := ["X-Iroha-Signature", "X-Iroha-Nonce"]

def basicSeeds (c : Codecs) : Auth → List String
  | none => []
  | some (login, password) =>
    let joined := login ++ ":" ++ password
    let encoded := c.base64 joined
    [password, joined, encoded, "Basic " ++ encoded]

def headerSeeds (hs : Headers) :=
  (headerNames.filterMap (fun key => hs.lookup key)).filter (fun s => !s.isEmpty)

def seeds (c : Codecs) (auth : Auth) (hs : Headers) (payload : Tree) :=
  basicSeeds c auth ++ headerSeeds hs ++ (signingSeeds payload ++ visit false payload)

/-- The Base64 and Basic header forms of a joined login are seeds in
    their own right. Only one expansion pass is performed on each seed. -/
def forms (c : Codecs) (s : String) :=
  [s, c.jsonEscape s, c.urlQuote s, c.base64 s]

def tokens (c : Codecs) (auth : Auth) (hs : Headers) (payload : Tree) :=
  ((seeds c auth hs payload).flatMap (forms c)).filter (fun s => !s.isEmpty)

def suppressed (c : Codecs) (auth : Auth) (hs : Headers) (payload : Tree) (body : String) :=
  (tokens c auth hs payload).any fun s => decide (List.IsInfix s.toList body.toList)

def suppressedReply (c : Codecs) (auth : Auth) (hs : Headers) (payload : Tree)
    (body : String) (contentType : Option String) :=
  suppressed c auth hs payload body || suppressed c auth hs payload (contentType.getD "")

/-- A seed must have one of four specific origins in the request. -/
def Origin (c : Codecs) (auth : Auth) (hs : Headers) (payload : Tree) (s : String) : Prop :=
  (∃ u p, auth = some (u,p) ∧
    (s = p ∨ s = u ++ ":" ++ p ∨ s = c.base64 (u ++ ":" ++ p) ∨
      s = "Basic " ++ c.base64 (u ++ ":" ++ p))) ∨
  (s ≠ "" ∧ ∃ key ∈ headerNames, hs.lookup key = some s) ∨
  (s ≠ "" ∧ ∃ k ∈ largeKeys, Outer k s payload) ∨
  (s ≠ "" ∧ ∃ path, Path payload path s ∧ ∃ key ∈ path, key ∈ requestKeys)

theorem seeds_iff (c : Codecs) (auth : Auth) (hs : Headers) (payload : Tree) (s : String) :
    s ∈ seeds c auth hs payload ↔ Origin c auth hs payload s := by
  cases auth with
  | none => simp [seeds, basicSeeds, headerSeeds, Origin, visit_iff, signing_iff,
      List.any_eq_true, and_comm]
  | some pair =>
    rcases pair with ⟨u,p⟩
    simp [Origin, and_assoc]
    simp [seeds, basicSeeds, headerSeeds, visit_iff, signing_iff, List.any_eq_true, and_comm, or_assoc]

theorem tokens_iff (c : Codecs) (auth : Auth) (hs : Headers) (payload : Tree) (y : String) :
    y ∈ tokens c auth hs payload ↔
      y ≠ "" ∧ ∃ s, Origin c auth hs payload s ∧ y ∈ forms c s := by
  simp [tokens, seeds_iff, and_comm]

/-- An exact characterization of successful body checks on both normal
    responses and HTTP errors. No assumption of an externally supplied
    complete set of credentials is needed. -/
theorem released_iff (c : Codecs) (auth : Auth) (hs : Headers) (payload : Tree) (body : String) :
    suppressed c auth hs payload body = false ↔
      ∀ s, Origin c auth hs payload s → ∀ y ∈ forms c s,
        y ≠ "" → ¬ List.IsInfix y.toList body.toList := by
  simp only [suppressed, List.any_eq_false, decide_eq_true_eq, tokens_iff]
  constructor
  · exact fun h s src y variant ne => h y ⟨ne,s,src,variant⟩
  · rintro h y ⟨ne,s,src,variant⟩
    exact h s src y variant ne

/-- The caller can observe two strings. On a successful release neither
    string contains any nonempty encoding selected by the request policy. -/
theorem reply_iff (c : Codecs) (auth : Auth) (hs : Headers) (payload : Tree)
    (body : String) (contentType : Option String) :
    suppressedReply c auth hs payload body contentType = false ↔
      ∀ s, Origin c auth hs payload s → ∀ y ∈ forms c s, y ≠ "" →
        ¬ List.IsInfix y.toList body.toList ∧
        ¬ List.IsInfix y.toList (contentType.getD "").toList := by
  simp only [suppressedReply, Bool.or_eq_false_iff, released_iff]
  constructor
  · rintro ⟨a,b⟩ s src y variant ne
    exact ⟨a s src y variant ne, b s src y variant ne⟩
  · intro h
    exact ⟨fun s src y variant ne => (h s src y variant ne).1,
           fun s src y variant ne => (h s src y variant ne).2⟩

/-- Adding public or private siblings or new header values cannot re-enable a
    blocked reply if all earlier header bindings and text paths survive. -/
theorem extension {c : Codecs} {auth : Auth} {hs hs' : Headers} {payload payload' : Tree}
    {body : String} (keys : ∀ k ∈ headerNames, ∀ v, hs.lookup k = some v → hs'.lookup k = some v)
    (outer : ∀ k s, Outer k s payload → Outer k s payload')
    (paths : ∀ ks s, Path payload ks s → Path payload' ks s)
    (blocked : suppressed c auth hs payload body = true) :
    suppressed c auth hs' payload' body = true := by
  simp only [suppressed, List.any_eq_true, tokens_iff] at blocked ⊢
  obtain ⟨y,⟨ne,s,src,variant⟩,hit⟩ := blocked
  refine ⟨y,⟨ne,s,?_,variant⟩,hit⟩
  rcases src with h | ⟨n,k,hk,h⟩ | ⟨n,k,hk,h⟩ | ⟨n,ks,p,h⟩
  · exact .inl h
  · exact .inr (.inl ⟨n,k,hk,keys k hk s h⟩)
  · exact .inr (.inr (.inl ⟨n,k,hk,outer k s h⟩))
  · exact .inr (.inr (.inr ⟨n,ks,paths ks s p,h⟩))

theorem accepted_empty (payload : Tree) (ok : reject payload = false) :
    visit false payload = [] := by
  rw [request_accepted_iff] at ok
  induction payload with
  | entry key native child rest ih it =>
    rw [SafeRequest] at ok
    rw [visit, it ok.2.2, List.append_nil]
    by_cases secret : key ∈ requestKeys
    · rcases ok.1 secret with rfl | rfl <;> simp [visit]
    · simpa [secret] using ih ok.2.1
  | _ => simp [visit]

/-- Admitted requests cannot contain a nonempty credential subtree.
    The canonical headers and outer signing fields still supply seeds. -/
theorem canonical_seeds (c : Codecs) (auth : Auth) (v : Visible) (s : Secrets)
    (payload : Tree) (ok : reject payload = false) :
    seeds c auth (project headers v s) payload =
      basicSeeds c auth ++ [v.requestSignature, v.field "nonce"].filter (fun x => !x.isEmpty) ++
        signingSeeds payload := by
  rw [seeds, accepted_empty payload ok, List.append_nil]
  rfl

theorem signing_origin (c : Codecs) (auth : Auth) (hs : Headers)
    {payload : Tree} {key value : String} (large : key ∈ largeKeys)
    (sent : Outer key value payload) (nonempty : value ≠ "") :
    Origin c auth hs payload value :=
  .inr (.inr (.inl ⟨nonempty, key, large, sent⟩))

theorem signing_echo (c : Codecs) (auth : Auth) (hs : Headers)
    {payload : Tree} {key value : String} (large : key ∈ largeKeys)
    (sent : Outer key value payload) (nonempty : value ≠ "") :
    suppressed c auth hs payload value = true := by
  cases h : suppressed c auth hs payload value with
  | true => rfl
  | false => exact False.elim ((released_iff ..).mp h value
    (signing_origin c auth hs large sent nonempty) value (by simp [forms]) nonempty
    ⟨[], [], by simp⟩)

end SoraSwap.ResponseTokens
