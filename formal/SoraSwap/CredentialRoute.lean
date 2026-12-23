/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.MutationConsent
import SoraSwap.DecodedReply

/-!
The console and trader use the same catalog, then the same HTTP opener.
Origin comparison is over parsed, normalized origins. The query encoder,
TLS stack, refusal of redirects and stable signer lookup are host assumptions.
-/
namespace SoraSwap.CredentialRoute

open MutationConsent (Endpoint Deployment Selected)
open MutationConsent.Projection (select)
open Privacy.Source (denyScheme denyOrigin)
open ResponseTokens (Auth Codecs Headers forms suppressedReply)

/-- The other validation results concern the selected root, path and
    request. They include successful serialization and any required signing. -/
structure Request where
  deployed : Deployment
  signer : Option Endpoint
  rootScheme : String
  requestScheme : String
  target : String
  accepted : Bool

namespace Projection

def checked (dep : Deployment) (cfg : Option Endpoint) (auth : Auth) :=
  if auth.isSome && cfg.isNone then Deployment.invalid else dep

def notice (cfg : Option Endpoint) (auth : Auth) : List String :=
  if auth.isSome && cfg.isNone then
    ["Basic Auth requires a configured signer Torii origin; refusing proxy requests"]
  else []

def catalog (dep : Deployment) (cfg : Option Endpoint) (auth : Auth) :=
  select (checked dep cfg auth) cfg

def header (c : Codecs) (login password : String) :=
  "Basic " ++ c.base64 (login ++ ":" ++ password)

def outgoing (c : Codecs) (r : Request) (a : Auth) : Option (String × String) := do
  let root ← catalog r.deployed r.signer a
  guard (r.accepted && !denyScheme a.isSome r.rootScheme &&
    !denyScheme a.isSome r.requestScheme && !denyOrigin r.target root.origin)
  let (login, password) ← a
  return (r.target, header c login password)

inductive Failure where
  | os | invalid | protocol | timedOut | reset | refused | address

abbrev Reply := Nat × String × Option String
abbrev Upstream := Except (Failure × String) Reply

def handoff (ts : List String) (parse : String → DecodedReply.Json) :
    Upstream → Except String Reply
  | .error _ => .error "Torii request failed."
  | .ok (status,body,mime) =>
    if DecodedReply.wireGate ts body mime (DecodedReply.pairTree (parse body)) = some false then
      .ok (status,body,mime)
    else .error "Torii request failed."

def diagnostic (submit : Bool) (cause : Failure) :=
  if submit then "Torii request failed."
  else match cause with
    | .timedOut => "Torii request timed out."
    | .reset => "Connection reset by Torii."
    | .refused => "Connection refused by Torii."
    | .address => "Torii connection failed (EADDRNOTAVAIL)."
    | _ => "Torii request failed."

def shell (submit : Bool) (ts : List String) (parse : String → DecodedReply.Json) :
    Upstream → Except String Reply
  | .error (cause,_) => .error (diagnostic submit cause)
  | .ok response => handoff ts parse (.ok response)

def dispatch (hash : String) (ts : List String) (parse : String → DecodedReply.Json)
    (input : Upstream) : Except (Nat × String × String) Reply :=
  match shell true ts parse input with
  | .ok response => .ok response
  | .error _ => .error (75, hash, "Torii request failed. Check transaction " ++ hash ++ ".")

def retry (code : Nat) (transient : Bool) (attempt limit : Nat) :=
  code != 75 && transient && decide (attempt < limit)

end Projection
open Projection

variable {dep : Deployment} {cfg : Option Endpoint} {url : Endpoint}
  {user password : String} {c : Codecs} {r : Request} {a : Auth} {target value : String}

theorem notice_independent (x y : String × String) :
    notice cfg (some x) = notice cfg (some y) := by
  simp [notice]

theorem notice_blocks (a : Auth) (shown : notice cfg a ≠ []) :
    catalog dep cfg a = none := by
  cases a <;> cases cfg <;> simp_all [notice, catalog, checked, select]

theorem unauthenticated : catalog dep cfg none = select dep cfg := by
  simp [catalog, checked]

theorem selected : catalog dep cfg (some (user, password)) = some url ↔
    Selected dep cfg url ∧ ∃ signer, cfg = some signer ∧ signer.origin = url.origin := by
  cases cfg with
  | none => simp [catalog, checked, select]
  | some s =>
    simp only [catalog, checked, Option.isNone_some, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, MutationConsent.route]
    refine ⟨fun h => ⟨h, s, rfl, ?_⟩, And.left⟩
    rcases h with ⟨_, eq⟩ | ⟨_, same⟩
    · rw [Option.some.inj eq]
    · exact (same _ rfl).symm

/-- The same missing-origin check precedes detached signing. -/
theorem signer_required {norm flags digest d}
    (uses : MutationConsent.reachesKey norm flags
      (checked dep cfg (some (user, password))) cfg digest d = some url) :
    ∃ signer, cfg = some signer ∧ signer.origin = url.origin := by
  have pick := (MutationConsent.key_iff.mp uses).1.2.1
  exact (selected.mp ((MutationConsent.route _ _ _).mpr pick)).2

def Bound (r : Request) (target : String) : Prop :=
  r.accepted ∧ r.rootScheme = "https" ∧ r.requestScheme = "https" ∧
    target = r.target ∧ ∃ signer root, r.signer = some signer ∧
      Selected r.deployed r.signer root ∧ target = root.origin ∧ signer.origin = target

theorem sent : outgoing c r a = some (target, value) ↔
    Bound r target ∧ ∃ login pass, a = some (login, pass) ∧ value = header c login pass := by
  cases a with
  | none =>
    unfold outgoing
    cases catalog r.deployed r.signer none <;> simp [guard, failure, Alternative.failure] <;> split <;> simp
  | some pair =>
    obtain ⟨login, pass⟩ := pair
    unfold outgoing
    cases h : catalog r.deployed r.signer (some (login, pass)) with
    | none =>
      simp only [Option.bind_eq_bind, Option.bind_none, reduceCtorEq, false_iff]
      rintro ⟨⟨_, _, _, _, s, root, hs, hr, ht, he⟩, _⟩
      have ok := (selected (user := login) (password := pass)).mpr ⟨hr, s, hs, he.trans ht⟩
      rw [h] at ok
      contradiction
    | some root =>
      obtain ⟨hr, s, hs, he⟩ := selected.mp h
      have unique : ∀ y, Selected r.deployed r.signer y → y = root := by
        intro y hy
        exact Option.some.inj (((MutationConsent.route _ _ _).mpr hy).symm.trans
          ((MutationConsent.route _ _ _).mpr hr))
      simp [guard, failure, Alternative.failure, denyScheme, denyOrigin, Bound]
      split <;> grind

theorem destination_independent (c : Codecs) (r : Request) (x y : String × String) :
    (outgoing c r (some x)).map Prod.fst = (outgoing c r (some y)).map Prod.fst := by
  simp only [outgoing, catalog, checked, Option.isSome_some]
  cases select (if true && r.signer.isNone then Deployment.invalid else r.deployed) r.signer <;>
    simp [guard, failure, Alternative.failure] <;> split <;> simp

/-- An accepted decoded reply cannot carry the sent header or any of its
    nonempty protected forms in its body or Content-Type. -/
theorem reply {hs : Headers} {tree : Privacy.Tree} {body : String} {mime : Option String}
    (wire : outgoing c r a = some (target, value))
    (ok : suppressedReply c a hs tree body mime = false) :
    Bound r target ∧ ∀ y ∈ forms c value, y ≠ "" →
      ¬ List.IsInfix y.toList body.toList ∧
      ¬ List.IsInfix y.toList (mime.getD "").toList := by
  obtain ⟨bound, login, pass, ha, hv⟩ := sent.mp wire
  exact ⟨bound, ResponseTokens.reply_iff _ _ _ _ _ _ |>.mp ok value
    (.inl ⟨login, pass, ha, .inr (.inr (.inr hv))⟩)⟩

/-- The same Basic header remains protected after decoding keys and values. -/
theorem decoded {hs : Headers} {tree : Privacy.Tree} {body : String} {mime : Option String}
    {json : DecodedReply.Json} (wire : outgoing c r a = some (target, value))
    (ok : DecodedReply.blocked c a hs tree body mime json = false) :
    Bound r target ∧ ∀ y ∈ forms c value, y ≠ "" → ∀ s,
      DecodedReply.VisibleText body mime json s → ¬ DecodedReply.Contains s y := by
  obtain ⟨bound, login, pass, ha, hv⟩ := sent.mp wire
  exact ⟨bound, (DecodedReply.released_iff ..).mp ok value
    (.inl ⟨login, pass, ha, .inr (.inr (.inr hv))⟩)⟩

/-- Includes overwritten occurrences in the credential scan. -/
theorem paired {hs : Headers} {tree : Privacy.Tree} {body : String} {mime : Option String}
    {json : DecodedReply.Json} {ts : List String}
    (wire : outgoing c r a = some (target, value))
    (same : ∀ t, t ∈ ts ↔ t ∈ ResponseTokens.tokens c a hs tree)
    (ok : DecodedReply.gate ts body mime (DecodedReply.pairTree json) = some false) :
    Bound r target ∧ ∀ y ∈ forms c value, y ≠ "" → ∀ s,
      DecodedReply.VisibleText body mime json s → ¬ DecodedReply.Contains s y := by
  rw [DecodedReply.pair_gate same, Option.some.injEq] at ok
  exact decoded wire ok

/-- The ordinary HTTP proxy also checks the sent Basic header after a
    single decode of the response bytes and the MIME header separately. -/
theorem wire_checked {hs : Headers} {tree : Privacy.Tree} {body : String} {mime : Option String}
    {json : DecodedReply.Json} {ts : List String}
    (wire : outgoing c r a = some (target, value))
    (same : ∀ t, t ∈ ts ↔ t ∈ ResponseTokens.tokens c a hs tree)
    (ok : DecodedReply.wireGate ts body mime (DecodedReply.pairTree json) = some false) :
    Bound r target ∧ ∀ y ∈ forms c value, y ≠ "" → DecodedReply.Protected body mime json y := by
  obtain ⟨bound, login, pass, ha, hv⟩ := sent.mp wire
  exact ⟨bound, (DecodedReply.wire_iff same).mp ok value
    (.inl ⟨login, pass, ha, .inr (.inr (.inr hv))⟩)⟩

/-- For both HTTP successes and HTTP errors with a readable response, the
    handed-off fields are exactly those that passed all three checks. -/
theorem handoff_iff {ts : List String} {parse : String → DecodedReply.Json}
    {status : Nat} {body : String} {mime : Option String} {input : Upstream} :
    handoff ts parse input = .ok (status,body,mime) ↔
      input = .ok (status,body,mime) ∧
      DecodedReply.wireGate ts body mime (DecodedReply.pairTree (parse body)) = some false := by
  cases input with
  | error => simp [handoff]
  | ok reply =>
    obtain ⟨s,b,m⟩ := reply
    simp only [handoff, Except.ok.injEq]
    split <;> simp_all <;> grind

theorem disclosure {hs : Headers} {tree : Privacy.Tree} {body : String} {mime : Option String}
    {parse : String → DecodedReply.Json} {ts : List String} {input : Upstream} {status : Nat}
    (wire : outgoing c r a = some (target, value))
    (same : ∀ t, t ∈ ts ↔ t ∈ ResponseTokens.tokens c a hs tree)
    (given : handoff ts parse input = .ok (status,body,mime)) :
    input = .ok (status,body,mime) ∧ Bound r target ∧
      ∀ y ∈ forms c value, y ≠ "" → DecodedReply.Protected body mime (parse body) y := by
  obtain ⟨original,ok⟩ := handoff_iff.mp given
  exact ⟨original,wire_checked wire same ok⟩

/-- All modeled connection errors and all credential denials have the
    same public text, independent of the cause and the selected credentials. -/
theorem constant_error {ts : List String} {parse : String → DecodedReply.Json}
    {input : Upstream} {detail : String}
    (failure : handoff ts parse input = .error detail) : detail = "Torii request failed." := by
  cases input with
  | error => exact (Except.error.inj failure).symm
  | ok triple =>
    obtain ⟨status,body,mime⟩ := triple
    rw [handoff] at failure
    split at failure
    · contradiction
    · exact (Except.error.inj failure).symm

theorem failure_message (ts : List String) (parse : String → DecodedReply.Json)
    (category : Failure) (detail : String) :
    handoff ts parse (.error (category,detail)) = .error "Torii request failed." := rfl

/-- Diagnostics for reads and preparation depend only on the classified
    connection failure. No arbitrary text or URL is interpolated. -/
theorem shell_independent (submit : Bool) (ts : List String) (parse : String → DecodedReply.Json)
    (cause : Failure) (first second : String) :
    shell submit ts parse (.error (cause,first)) =
      shell submit ts parse (.error (cause,second)) := rfl

theorem submit_handoff (ts : List String) (parse : String → DecodedReply.Json) (input : Upstream) :
    shell true ts parse input = handoff ts parse input := by
  cases input <;> rfl

/-- Dispatch here ends at the response handoff, before validation of a
    readable response. Its error covers both suppressed echoes and failed
    transports once transmission may have occurred. -/
theorem uncertain {ts : List String} {parse : String → DecodedReply.Json}
    {input : Upstream} {hash : String} {code : Nat} {saved message : String}
    (failed : dispatch hash ts parse input = .error (code,saved,message)) :
    handoff ts parse input = .error "Torii request failed." ∧
    code = 75 ∧ saved = hash ∧ message = "Torii request failed. Check transaction " ++ hash ++ "." ∧
    ∀ transient attempt limit, retry code transient attempt limit = false := by
  rw [dispatch, submit_handoff] at failed
  cases h : handoff ts parse input with
  | ok => simp [h] at failed
  | error detail =>
    have fixed := constant_error h
    simp [h] at failed
    rcases failed with ⟨rfl,rfl,rfl⟩
    simp [fixed,retry]

theorem protocol_failure (ts : List String) (parse : String → DecodedReply.Json)
    (hash detail : String) (cause : Failure) :
    dispatch hash ts parse (.error (cause,detail)) =
      .error (75,hash,"Torii request failed. Check transaction " ++ hash ++ ".") := rfl

theorem dispatch_iff {ts : List String} {parse : String → DecodedReply.Json}
    {input : Upstream} {hash : String} {status : Nat} {body : String} {mime : Option String} :
    dispatch hash ts parse input = .ok (status,body,mime) ↔
      input = .ok (status,body,mime) ∧
      DecodedReply.wireGate ts body mime (DecodedReply.pairTree (parse body)) = some false := by
  rw [dispatch,submit_handoff,← handoff_iff]
  cases handoff ts parse input <;> simp

end SoraSwap.CredentialRoute
