import SoraSwap.PrivacySource

/-!
Signer and data-release properties of SoraSwap. Source projections come from
`scripts/check_privacy.py`. The trust boundary is described in `formal/PRIVACY.md`.
-/

namespace SoraSwap.Privacy

open Source

/-- On production paths all three file checks accept exactly the same metadata.
    384 is permission mode 0600. Other open, read and schema checks can still fail. -/
theorem production_file_guards (mode links owner user : Nat) :
    let safe := mode = 384 ∧ links = 1 ∧ owner = user
    (denySigner true mode links owner user = false ↔ safe) ∧
    (denyConfig true mode links owner user = false ↔ safe) ∧
    (denyToken mode links owner user = false ↔ safe) := by
  simp [denyConfig, denyToken, denySigner, and_assoc]

theorem bound_signer (c sk pk a n : Bool) (requested bound requestedEnv boundEnv : String) :
    denyCall c sk pk a n requested bound requestedEnv boundEnv = false ↔
      c ∧ sk ∧ pk ∧ a ∧ n ∧ requested = bound ∧ requestedEnv = boundEnv := by
  simp [denyCall, canCall, and_assoc]

/-- Normalized, nonduplicated request selectors. Only absence defaults to the
    selected account. The CLI additionally checks its stdin account and both
    parsed origins. Origin parsing and account derivation are trusted. -/
inductive Caller where
  | browser (explicit : Option String)
  | shell (argument body : String) (configuredOrigin : Option String) (targetOrigin : String)

structure Scope where
  caller : Caller
  configured : Bool
  hasPrivate : Bool
  hasPublic : Bool
  account : String
  network : String
  requestedEnv : String
  signerEnv : String

def Scope.check (s : Scope) (account : String) : Bool :=
  !denyCall s.configured s.hasPrivate s.hasPublic (s.account != "") (s.network != "")
    account s.account s.requestedEnv s.signerEnv

def Scope.entry (s : Scope) : Bool :=
  match s.caller with
  | .browser explicit => s.check (browserAccount explicit s.account)
  | .shell cli body origin target =>
    !denyShellAccount body cli && s.check cli && !denyShellOrigin origin target

def Scope.Bound (s : Scope) : Prop :=
  s.configured ∧ s.hasPrivate ∧ s.hasPublic ∧ s.account ≠ "" ∧ s.network ≠ "" ∧
  s.requestedEnv = s.signerEnv ∧
  match s.caller with
  | .browser explicit => explicit = none ∨ explicit = some s.account
  | .shell cli body origin target => cli = s.account ∧ body = s.account ∧ origin = some target

theorem entry_binding (s : Scope) : s.entry = true ↔ s.Bound := by
  unfold Scope.entry Scope.Bound
  cases s.caller with
  | browser explicit =>
    cases explicit <;> simp [Scope.check, browserAccount, bound_signer] <;> grind
  | shell cli body origin target =>
    simp [Scope.check, denyShellAccount, denyShellOrigin, bound_signer]
    grind

def Scope.binding (s : Scope) (outgoing : String) : Bool :=
  s.requestedEnv != "" && s.check outgoing

theorem payload_binding (s : Scope) (outgoing : String) :
    s.entry = true ∧ s.binding outgoing = true ↔
      s.Bound ∧ s.requestedEnv ≠ "" ∧ outgoing = s.account := by
  rw [entry_binding]
  simp [Scope.binding, Scope.check, bound_signer]
  unfold Scope.Bound
  grind

/-- Basic auth is an explicit disclosure to a selected upstream. The proxy
    uses the same HTTPS requirement in both origin parses when it is present. -/
theorem basic_auth_origin (rootScheme requestScheme upstream configured : String) :
    denyScheme true rootScheme = false ∧ denyScheme true requestScheme = false ∧
      denyOrigin upstream configured = false ↔
    rootScheme = "https" ∧ requestScheme = "https" ∧ upstream = configured := by
  simp [denyScheme, denyOrigin]

/-- Network separation of canonical account request signing inputs.
    This result precedes signing and requires no cryptographic assumptions. -/
def message (network target : List UInt8) := domain ++ network ++ target

theorem message_injective (n₁ n₂ t₁ t₂ : List UInt8)
    (h₁ : n₁.length = 32) (h₂ : n₂.length = 32) :
    message n₁ t₁ = message n₂ t₂ ↔ n₁ = n₂ ∧ t₁ = t₂ := by
  simp only [message, List.append_assoc]
  exact ⟨fun h => List.append_inj (List.append_cancel_left h) (h₁.trans h₂.symm), by rintro ⟨rfl, rfl⟩; rfl⟩

/-! ## Detached call sequencing -/

/-- The extracted signing argv uses the first descriptor for the DER key
    and the second for the message. Their contents are absent from argv. -/
theorem signing_argv (tool : String) (keyFd messageFd : Nat) :
    signingCommand tool keyFd messageFd =
      [tool, "pkeyutl", "-sign", "-rawin", "-inkey", s!"/dev/fd/{keyFd}",
       "-keyform", "DER", "-in", s!"/dev/fd/{messageFd}"] := by
  rfl

/-- Successful parser, local verifier and signing outcomes remain explicit.
    The three clock samples need not be equal or monotonic. -/
structure Draft where
  scope : Scope
  initialAccount : String
  outbound : String
  payload : List UInt8
  signingMessage : List UInt8
  wellFormed : Bool
  simulationMatches : Bool
  localIntentVerified : Bool
  signatureVerified : Bool
  publicKeyDecoded : Bool
  assembled : Bool
  beforeVerify : Nat
  beforeSign : Nat
  beforeSend : Nat
  expires : Nat

def passed (digest : List UInt8 → List UInt8) (d : Draft) : Stage → Bool
  | .entry => d.scope.entry
  | .initialBinding => d.scope.binding d.initialAccount
  | .binding => d.scope.binding d.outbound
  | .draft => d.wellFormed && !denyDraft digest d.payload d.signingMessage
  | .simulation => d.simulationMatches
  | .beforeVerify => !expired d.beforeVerify d.expires
  | .verify => d.localIntentVerified
  | .beforeSign => !expired d.beforeSign d.expires
  | .sign => d.signatureVerified
  | .publicKey => d.publicKeyDecoded
  | .assemble => d.assembled
  | .beforeSend => !expired d.beforeSend d.expires
  | .send => true

/-- A stage is reached exactly when earlier stages have all succeeded. -/
def reaches (ok : Stage → Bool) (target : Stage) : List Stage → Bool
  | [] => false
  | stage :: tail => stage == target || (ok stage && reaches ok target tail)

def reachesHTTP (s : Scope) (outgoing : String) : Bool :=
  reaches (fun | .entry => s.entry | .binding => s.binding outgoing | _ => false)
    .sign httpStages

theorem http_binding (s : Scope) (outgoing : String) :
    reachesHTTP s outgoing = true ↔ s.Bound ∧ s.requestedEnv ≠ "" ∧ outgoing = s.account := by
  simpa [reachesHTTP, reaches, httpStages] using payload_binding s outgoing

theorem reaches_signing (digest : List UInt8 → List UInt8) (d : Draft) :
    reaches (passed digest d) .sign stages ↔
      d.wellFormed ∧ d.signingMessage.length = 32 ∧ d.signingMessage = digest d.payload ∧
      d.simulationMatches ∧ d.beforeVerify < d.expires ∧ d.localIntentVerified ∧
      d.beforeSign < d.expires ∧ d.scope.Bound ∧ d.scope.requestedEnv ≠ "" ∧
      d.initialAccount = d.scope.account ∧ d.outbound = d.scope.account := by
  have initial := payload_binding d.scope d.initialAccount
  have final := payload_binding d.scope d.outbound
  simp [stages, reaches, passed, denyDraft, expired, and_assoc]
  grind

/-- The child can open a signer file. Its diagnostic bytes are always
    discarded. On failure even arbitrary stdout bytes are unobservable,
    regardless of what a successful reply decoder would do with them. -/
theorem verifier_streams (decode : List UInt8 → Except String String)
    (rc : Int) (out err out' err' : List UInt8) :
    verifierReply decode rc out err = verifierReply decode rc out err' ∧
    (rc ≠ 0 → verifierReply decode rc out err = verifierReply decode rc out' err' ∧
      verifierReply decode rc out err = .error "prepared call failed native intent verification") := by
  refine ⟨rfl, fun failed => ?_⟩
  simp [verifierReply, failed]

/-- Reaching the signing call requires both a zero process status and
    successful validation of the bytes on stdout. -/
theorem verifier_before_sign (digest : List UInt8 → List UInt8) (d : Draft)
    (decode : List UInt8 → Except String String) (rc : Int) (out err : List UInt8)
    (bound : d.localIntentVerified = (verifierReply decode rc out err).isOk)
    (signed : reaches (passed digest d) .sign stages = true) :
    rc = 0 ∧ (decode out).isOk = true := by
  have ok := ((reaches_signing digest d).mp signed).2.2.2.2.2.1
  rw [bound] at ok
  by_cases h : rc = 0
  · exact ⟨h, by simpa [verifierReply, h] using ok⟩
  · simp [verifierReply, h, Except.isOk, Except.toBool] at ok

/-- Connect verify-call's successful comparisons and the extracted network
    check on its reply to the signing gate. Assume faithful JSON codecs and
    that the builder computes the digest for the reported network, account,
    executable, fee, creation time and TTL. No collision resistance or
    uniqueness of serialized payloads is inferred. -/
theorem intent_before_signature (digest : List UInt8 → List UInt8) (d : Draft)
    (size : Nat) (selected nativeNetwork code artifact canonical arguments : String)
    (computed : List UInt8) (keyBound feeValid : Bool) {built : List UInt8}
    (native : d.localIntentVerified = true →
      intentChecks size d.outbound selected nativeNetwork d.scope.network code artifact canonical arguments
        built d.payload computed d.signingMessage keyBound feeValid = true)
    (reached : reaches (passed digest d) .sign stages) :
    size ≤ 2097152 ∧ d.scope.account = selected ∧ d.scope.network = nativeNetwork ∧
    keyBound ∧ feeValid ∧
    code = artifact ∧ canonical = arguments ∧
    computed = d.signingMessage ∧ computed = digest d.payload ∧
    built = d.payload ∧ 0 < d.payload.length ∧ d.payload.length ≤ 16777216 := by
  have chain := (reaches_signing digest d).mp reached
  have checks := native chain.2.2.2.2.2.1
  simp [intentChecks] at checks
  grind

theorem reaches_submission (digest : List UInt8 → List UInt8) (d : Draft) :
    reaches (passed digest d) .send stages ↔
      reaches (passed digest d) .sign stages ∧ d.signatureVerified ∧
      d.publicKeyDecoded ∧ d.assembled ∧ d.beforeSend < d.expires := by
  simp [stages, reaches, passed, expired, and_assoc]

theorem admission_hash_binding (tx entry receiptTx receiptEntry expected : String) :
    denyReceipt tx entry receiptTx receiptEntry = false ∧ denyAdmission tx entry expected = false ↔
      tx = expected ∧ entry = expected ∧ receiptTx = expected ∧ receiptEntry = expected := by
  simp [denyReceipt, denyAdmission]
  grind

/-! ## Explicit information flow of the four extracted output dictionaries -/

abbrev Projection := List (String × Input)

structure Secrets where
  privateKey : String
  credentials : String

/-- Observable inputs to a successful result, including intentional disclosures. -/
structure Visible where
  field : String → String
  callEnabled : Bool
  authPresent : Bool
  requestSignature : String
  transactionSignature : String

def read (v : Visible) (s : Secrets) : Input → String
  | .visible k => v.field k
  | .callEnabled => toString v.callEnabled
  | .authPresent => toString v.authPresent
  | .requestSignature => v.requestSignature
  | .transactionSignature => v.transactionSignature
  | .privateKey => s.privateKey
  | .credentials => s.credentials

def project (p : Projection) (v : Visible) (s : Secrets) : List (String × String) :=
  p.map fun (k, i) => (k, read v s i)

/-- Browser signer snapshots and inspect metadata never publish either signature. -/
def publicInput : Input → Bool
  | .visible _ | .callEnabled | .authPresent => true
  | _ => false

def wireInput : Input → Bool
  | .visible _ | .requestSignature | .transactionSignature => true
  | _ => false

def publicFields := snapshot ++ metadata
def wireFields := headers ++ submission

theorem only_permitted_inputs :
    publicFields.all (publicInput ·.2) = true ∧
    wireFields.all (wireInput ·.2) = true ∧
    headers.filter (fun i => !publicInput i.2) = [("X-Iroha-Signature", .requestSignature)] ∧
    submission.filter (fun i => !publicInput i.2) = [("signature_b64", .transactionSignature)] := by
  decide

/-- Arbitrary changes to secrets and signatures cannot change these successful
    public projections given equal ordinary inputs and availability flags. -/
theorem public_noninterference (v w : Visible) (s t : Secrets)
    (fields : v.field = w.field) (calls : v.callEnabled = w.callEnabled)
    (auth : v.authPresent = w.authPresent) :
    project publicFields v s = project publicFields w t := by
  apply List.map_congr_left
  rintro ⟨k, i⟩ hi
  have ok : publicInput i = true := List.all_eq_true.mp only_permitted_inputs.1 _ hi
  cases i <;> simp_all only [publicInput, read, Bool.false_eq_true]

/-- At fixed message, public inputs and signatures, the header and submission
    fields cannot carry any additional private key or password information. -/
theorem wire_noninterference (v : Visible) (s t : Secrets) :
    project wireFields v s = project wireFields v t := by
  apply List.map_congr_left
  rintro ⟨k, i⟩ hi
  have ok : wireInput i = true := List.all_eq_true.mp only_permitted_inputs.2.1 _ hi
  cases i <;> simp_all only [wireInput, read, Bool.false_eq_true]

/-! ## Trader tab storage -/

/-- Each receipt inherits the scope of its session. Values are modeled
    after encoding as strings. The flags capture JS truthiness of hash and outcome. -/
structure Receipt where
  scope : String → String
  fields : String → String
  hasHash : Bool
  resolved : Bool

def stored (r : Receipt) :=
  (tradeScope.map r.scope, (pendingFields r.hasHash).map fun key => (key, r.fields key))

def pending (rs : List Receipt) :=
  (rs.filter fun r => !r.resolved).map stored

theorem pending_membership (rs : List Receipt) (item : List String × List (String × String)) :
    item ∈ pending rs ↔ ∃ r ∈ rs, r.resolved = false ∧ stored r = item := by
  simp [pending, and_assoc]

/-- With a hash the timestamp is omitted. Neither branch selects an attempted
    flag, request data, signatures or errors. The field names distinguish the
    two records even if all their encoded values happen to coincide. -/
theorem pending_projection (a b : Receipt) :
    stored a = stored b ↔
      a.scope "env?.name" = b.scope "env?.name" ∧
      a.scope "env?.chain_fingerprint?.chain" = b.scope "env?.chain_fingerprint?.chain" ∧
      a.scope "env?.torii_url" = b.scope "env?.torii_url" ∧
      a.scope "currentAuthority()" = b.scope "currentAuthority()" ∧
      a.hasHash = b.hasHash ∧
      if a.hasHash then
        a.fields "hash" = b.fields "hash" ∧ a.fields "label" = b.fields "label"
      else a.fields "label" = b.fields "label" ∧ a.fields "startedAtMs" = b.fields "startedAtMs" := by
  cases ha : a.hasHash <;> cases hb : b.hasHash <;>
    simp [stored, tradeScope, pendingFields, ha, hb, and_assoc]

/-! ## Recursive request, display and evidence policies -/

theorem key_policy :
    requestKeys = ["accesstoken", "apikey", "apitoken", "authorization", "bearertoken",
      "clientsecret", "mnemonic", "passphrase", "password", "privatekey", "refreshtoken",
      "secret", "token"] ∧
    consoleKeys = requestKeys ∧ traderKeys = requestKeys ∧ evidenceKeys = requestKeys ∧
    largeKeys = ["destinationproofb64", "nativeproofb64", "signatureb64", "transactionpayloadb64"] := by
  decide

/-- A list of siblings represents an object or array. Names are normalized
    before this stage. An empty name also represents an unkeyed array item.
    Native authorization classification is supplied by native_authorization.py. -/
inductive Tree where
  | null
  | text (value : String)
  | scalar (literal : String)
  | empty
  | entry (name : String) (native : Bool) (value rest : Tree)
  deriving DecidableEq

open Tree

def blank : Tree → Bool
  | .null => true
  | .text s => s.isEmpty
  | _ => false

def reject : Tree → Bool
  | .entry name _ value rest =>
    (requestKeys.contains name && !blank value) || reject value || reject rest
  | _ => false

/-- Independent structural specification, including empty arrays and objects
    which are unacceptable as credentials even though they have no children. -/
def SafeRequest : Tree → Prop
  | .entry name _ value rest =>
    (name ∈ requestKeys → value = .null ∨ value = .text "") ∧
      SafeRequest value ∧ SafeRequest rest
  | _ => True

theorem request_accepted_iff (tree : Tree) : reject tree = false ↔ SafeRequest tree := by
  have blank_iff (v : Tree) : blank v = true ↔ v = .null ∨ v = .text "" := by
    cases v <;> simp [blank, String.isEmpty_iff]
  induction tree with
  | entry name native value rest ih it =>
    simp [reject, SafeRequest, ih, it, blank_iff, and_assoc]
  | _ => simp [reject, SafeRequest]

inductive Sink where
  | console | trader | proxy | evidence
  deriving DecidableEq

def hidden (sink : Sink) (key : String) (native : Bool) : Bool :=
  match sink with
  | .console => consoleKeys.contains key
  | .trader => traderKeys.contains key
  | .proxy => requestKeys.contains key
  | .evidence => evidenceKeys.contains key && !(key == "authorization" && native)

theorem hide_credentials (sink : Sink) (key : String) (native : Bool)
    (sensitive : key ∈ requestKeys)
    (unprivileged : ¬ (sink = .evidence ∧ key = "authorization" ∧ native)) :
    hidden sink key native = true := by
  obtain ⟨_, hc, ht, he, _⟩ := key_policy
  cases sink <;> simp [hidden, hc, ht, he, sensitive]
  by_cases h : key = "authorization"
  · exact Or.inr (Bool.not_eq_true _ ▸ fun hn => unprivileged ⟨rfl, h, hn⟩)
  · exact Or.inl h

def marker := Tree.text "[redacted]"

/-- Signing strings in the proxy request summary disclose only their length.
    A non-string value still requires recursive redaction. -/
def summarize (sink : Sink) (name : String) (raw cleaned : Tree) : Tree :=
  match raw with
  | .text s =>
    if sink = .proxy ∧ name ∈ largeKeys then
      .text s!"[omitted-base64:{s.length}]"
    else cleaned
  | _ => cleaned

def sanitize (sink : Sink) : Tree → Tree
  | .entry name native value rest =>
    let tail := sanitize sink rest
    if hidden sink name native then
      if sink = .console ∨ sink = .trader then tail
      else .entry name native marker tail
    else
      .entry name native (summarize sink name value (sanitize sink value)) tail
  | tree => tree

/-- Every retained classified field must be masked. UI results contain none. -/
def Clean (sink : Sink) : Tree → Prop
  | .entry name native value rest =>
    (hidden sink name native → sink ≠ .console ∧ sink ≠ .trader ∧ value = marker) ∧
      Clean sink value ∧ Clean sink rest
  | _ => True

theorem sanitized_clean (sink : Sink) (tree : Tree) : Clean sink (sanitize sink tree) := by
  induction tree with
  | entry name native value rest ih it =>
    simp only [sanitize]
    split
    · split
      · exact it
      · next h => simp [Clean, it, marker, not_or.mp h]
    · next h =>
        simp only [Clean, h, Bool.false_eq_true, false_implies, true_and, it, and_true]
        unfold summarize
        split
        · split
          · trivial
          · exact ih
        · exact ih
  | _ => trivial

/-- Replace whole classified subtrees, including their shape and data types.
    The caller fixes the native-policy classifications of surrounding fields. -/
def changeSecrets (sink : Sink) (change : String → Tree → Tree) : Tree → Tree
  | .entry name native value rest =>
    .entry name native
      (if hidden sink name native then change name value else changeSecrets sink change value)
      (changeSecrets sink change rest)
  | tree => tree

theorem sanitized_noninterference (sink : Sink) (change : String → Tree → Tree) (tree : Tree) :
    sanitize sink (changeSecrets sink change tree) = sanitize sink tree := by
  induction tree with
  | entry name native value rest ih it =>
    by_cases h : hidden sink name native
    · simp [changeSecrets, sanitize, h, it]
    · simp [changeSecrets, sanitize, h, ih, it]
      cases value <;> rfl
  | _ => rfl

theorem proxy_summary_equal_length (key a b : String) (hk : key ∈ largeKeys)
    (len : a.length = b.length) (x y : Tree) :
    summarize .proxy key (.text a) x = summarize .proxy key (.text b) y := by
  simp [summarize, hk, len]

/-! ## Exact credential-echo suppression -/

abbrev Bytes := List UInt8

/-- One encoding pass, as in assert_output_has_no_credentials and
    _response_credential_tokens. The actual codecs are parameters. -/
def variants (jsonEscape urlQuote base64 : Bytes → Bytes) (token : Bytes) :=
  [token, jsonEscape token, urlQuote token, base64 token]

def suppress (tokens : List Bytes) (raw : Bytes) :=
  tokens.any fun token => !token.isEmpty && decide (List.IsInfix token raw)

theorem no_echo (jsonEscape urlQuote base64 : Bytes → Bytes) (tokens : List Bytes)
    (token raw encoded : Bytes) (ht : token ∈ tokens)
    (he : encoded ∈ variants jsonEscape urlQuote base64 token) (hne : encoded ≠ [])
    (released : suppress (tokens.flatMap (variants jsonEscape urlQuote base64)) raw = false) :
    ¬ List.IsInfix encoded raw := by
  have excluded := List.any_eq_false.mp released encoded (List.mem_flatMap.mpr ⟨token, ht, he⟩)
  simpa [hne] using excluded

end SoraSwap.Privacy
