import SoraSwap.SigningBoundary

/-!
Observable sign/verify return values and diagnostic strings in
iroha_canonical_request_auth.py. Assume faithful multihash parsing, Base64
round trips and ordinary runtime behavior. A Child is an observation of an
attempt, including descriptor setup or cleanup failures. The proof does
not assume honest child output. Authenticity needs a trustworthy verifier.
Process memory, exception-object introspection, timing and arbitrary
exceptions outside the modeled failures are excluded.
-/
namespace SoraSwap.SigningResult

open SigningFiles SigningBoundary

namespace Projection

structure Codec where
  encode : Bytes → String
  decode : String → Option Bytes

inductive Child where
  | missing
  | failure (detail : String)
  | exited (code : Int) (stdout stderr : Bytes)

abbrev RunTool := List Bytes → Child

def publicDer (key : Seed) : Bytes :=
  [48, 42, 48, 5, 6, 3, 43, 101, 112, 3, 33, 0] ++ key.val

def missing := "local Ed25519 signing requires the openssl executable"
def failed := "local Ed25519 signing failed to execute"
def invalidPublic := "Ed25519 signing requires a canonical public key"
def unmatched := "configured Ed25519 public and private keys do not form a signing pair"

def signReply (ctx : String) : Child → Except String Bytes
  | .missing => .error missing
  | .failure _ => .error failed
  | .exited code out _ =>
    if code ≠ 0 ∨ out.length ≠ 64 then .error ("local " ++ ctx ++ " failed") else .ok out

def verifyReply : Child → Except String Bool
  | .missing => .error missing
  | .failure _ => .error failed
  | .exited code _ _ => .ok (code == 0)

def verify (c : Codec) (run : RunTool) (publicKey : Option Seed)
    (msg : Bytes) (text : String) : Except String Bool :=
  match c.decode text with
  | none => .ok false
  | some raw =>
    if raw.length ≠ 64 ∨ c.encode raw ≠ text then .ok false else
    match publicKey with
    | none => .error invalidPublic
    | some key => verifyReply (run [publicDer key, msg, raw])

def sign (c : Codec) (run : RunTool) (ctx : String) (privateKey publicKey : Option Seed)
    (msg : Bytes) : Except String String :=
  match privateKey with
  | none => .error (ctx ++ " requires a canonical Ed25519 private key")
  | some key =>
    match signReply ctx (run [der key, msg]) with
    | .error err => .error err
    | .ok raw =>
      let text := c.encode raw
      match verify c run publicKey msg text with
      | .error err => .error err
      | .ok false => .error unmatched
      | .ok true => .ok text

end Projection

open Projection

variable {c : Codec} {run : RunTool} {sk pk : Option Seed} {msg : Bytes} {ctx text : String}

theorem verified_iff (roundTrip : ∀ b, c.decode (c.encode b) = some b) : verify c run pk msg text = .ok true ↔
    ∃ k raw stdout stderr, pk = some k ∧ raw.length = 64 ∧ text = c.encode raw ∧
      run [publicDer k, msg, raw] = .exited 0 stdout stderr := by
  constructor
  · unfold verify
    split
    · simp
    rename_i raw decoded
    split
    · simp
    rename_i h
    cases pk
    · simp
    rename_i k
    dsimp only
    cases reply : run [publicDer k, msg, raw] <;> simp [verifyReply]
    grind
  · rintro ⟨k, raw, stdout, stderr, rfl, size, rfl, child⟩
    simp [verify, roundTrip, size, child, verifyReply]

/-- A returned signature comes from the exact message both tools received.
    A 64-byte signing output alone cannot authorize its release. -/
theorem released_iff (roundTrip : ∀ b, c.decode (c.encode b) = some b) : sign c run ctx sk pk msg = .ok text ↔
    ∃ key pub raw err stdout stderr, sk = some key ∧ pk = some pub ∧
      run [der key, msg] = .exited 0 raw err ∧ raw.length = 64 ∧
      run [publicDer pub, msg, raw] = .exited 0 stdout stderr ∧ text = c.encode raw := by
  constructor
  · unfold sign
    cases sk
    · simp
    rename_i key
    dsimp only
    cases reply : run [der key, msg] with
    | missing | failure => simp [signReply]
    | exited code raw err =>
      by_cases ok : code = 0 ∧ raw.length = 64
      · obtain ⟨rfl, size⟩ := ok
        simp only [signReply, size, ne_eq, not_true_eq_false, or_self, ↓reduceIte]
        cases verified : verify c run pk msg (c.encode raw) with
        | error => simp
        | ok out =>
          cases out with
          | false => simp
          | true =>
            obtain ⟨pub, bytes, stdout, stderr, hp, _, same, accepted⟩ := (verified_iff roundTrip).mp verified
            have eq : raw = bytes := Option.some.inj (by rw [← roundTrip, same, roundTrip])
            intro h
            exact ⟨key, pub, raw, err, stdout, stderr, rfl, hp, reply, size,
              eq.symm ▸ accepted, (Except.ok.inj h).symm⟩
      · have bad : code ≠ 0 ∨ raw.length ≠ 64 := by grind
        simp [signReply, bad]
  · rintro ⟨key, pub, raw, err, stdout, stderr, rfl, rfl, child, size, accepted, rfl⟩
    simp [sign, signReply, child, size, verify, roundTrip, accepted, verifyReply]

/-- Erase all private diagnostic data and all child output except the
    64-byte candidate of a successful two-input signing process. -/
def scrub (argv : List Bytes) : Child → Child
  | .missing => .missing
  | .failure _ => .failure ""
  | .exited code raw _ =>
    .exited code (if argv.length = 2 ∧ code = 0 ∧ raw.length = 64 then raw else []) []

def sanitized (run : RunTool) : RunTool := fun args => scrub args (run args)

theorem verify_scrub : verify c (sanitized run) pk msg text = verify c run pk msg text := by
  unfold verify
  split
  · rfl
  rename_i raw _
  split
  · rfl
  cases pk with
  | none => rfl
  | some key =>
    unfold sanitized
    cases h : run [publicDer key, msg, raw] <;> simp [h, scrub, verifyReply]

theorem sign_scrub : sign c (sanitized run) ctx sk pk msg = sign c run ctx sk pk msg := by
  have clean (key : Seed) : signReply ctx (sanitized run [der key, msg]) =
      signReply ctx (run [der key, msg]) := by
    unfold sanitized
    cases run [der key, msg] <;> simp [scrub, signReply] <;> split <;> simp_all <;> grind
  cases sk <;> simp only [sign, clean, verify_scrub]

def diagnostics (ctx : String) : List String :=
  [ctx ++ " requires a canonical Ed25519 private key", "local " ++ ctx ++ " failed",
   missing, failed, invalidPublic, unmatched]

/-- Diagnostic text exposes a failure class. Even a verifier rejecting a
    full-size candidate cannot attach the candidate to the diagnostic. -/
theorem failure_allowed (rejected : sign c run ctx sk pk msg = .error text) :
    text ∈ diagnostics ctx := by
  have verifier (x : String) :
      verify c run pk msg x = .error text → text ∈ diagnostics ctx := by
    unfold verify
    split
    · simp
    rename_i raw _
    split
    · simp
    cases pk with
    | none => simp [diagnostics]; grind
    | some k =>
      cases h : run [publicDer k, msg, raw] <;> simp [h, verifyReply, diagnostics] <;> grind
  cases sk with
  | none => simp [sign] at rejected; simp [← rejected, diagnostics]
  | some k =>
    cases h : run [der k, msg] with
    | missing | failure =>
      simp [sign, h, signReply] at rejected
      simp [← rejected, diagnostics]
    | exited code raw err =>
      simp only [sign, h, signReply] at rejected
      by_cases bad : code ≠ 0 ∨ raw.length ≠ 64
      · simp [bad] at rejected
        simp [← rejected, diagnostics]
      · rw [ite_eq_right bad] at rejected
        cases v : verify c run pk msg (c.encode raw) with
        | error e =>
          simp [v] at rejected
          exact verifier _ (rejected ▸ v)
        | ok b =>
          cases b <;> simp [v] at rejected
          simp [← rejected, diagnostics]

end SoraSwap.SigningResult
