import SoraSwap.Privacy

/-!
Symbolic confidentiality and signature origin for the projections made by a
single selected signer. Assume perfect signatures and separation of public
atoms and secrets. An observer sees the public dictionaries and both types of
signatures, can retain and recombine any observation, and has no initial key or
password. Basic auth goes to its trusted HTTPS endpoint outside this channel.
Neither an OS-level compromise nor a key used by other protocols is modeled.
-/
namespace SoraSwap.Protocol
open Privacy Privacy.Source
abbrev Bytes := List UInt8

structure Request where
  network : Bytes
  networkSize : network.length = 32
  target : Bytes
  scope : Scope
  outbound : String
  reached : reachesHTTP scope outbound = true

structure Exchange (digest : Bytes → Bytes) where
  draft : Draft
  reached : reaches (passed digest draft) .sign stages = true
  localPayload : Bytes
  size : Nat
  selected : String
  nativeNetwork : String
  code : String
  artifact : String
  canonical : String
  arguments : String
  keyBound : Bool
  feeValid : Bool
  native : draft.localIntentVerified = true →
    intentChecks size draft.outbound selected nativeNetwork draft.scope.network code artifact canonical arguments
      localPayload draft.payload (digest localPayload) draft.signingMessage keyBound feeValid = true

/-- This comparison does not require any property of the digest. -/
theorem Exchange.checked {digest : Bytes → Bytes} (e : Exchange digest) :
    e.size ≤ 2097152 ∧ e.localPayload = e.draft.payload ∧
    0 < e.draft.payload.length ∧ e.draft.payload.length ≤ 16777216 := by
  obtain ⟨size, _, _, _, _, _, _, _, _, checked⟩ :=
    intent_before_signature digest e.draft e.size e.selected e.nativeNetwork e.code e.artifact
      e.canonical e.arguments (digest e.localPayload) e.keyBound e.feeValid e.native e.reached
  exact ⟨size, checked⟩

theorem Exchange.payload_eq {digest : Bytes → Bytes} (e : Exchange digest) :
    e.localPayload = e.draft.payload :=
  e.checked.2.1

/-- Requests and detached signing attempts can happen independently. -/
structure History (digest : Bytes → Bytes) where
  requests : List Request
  transactions : List (Exchange digest)

/-- An idealized signature is distinct from a guess at its raw byte string.
    Its message is allowed to be public. -/
inductive Term where
  | plain (b : Bytes)
  | key
  | password
  | signature (m : Bytes)
  | pair (left right : Term)

variable {digest : Bytes → Bytes} {history : History digest}

/-- Sources of projected fields, with no restrictions on public bytes. -/
inductive Release (h : History digest) : Input → Term → Prop
  | field (k : String) (b : Bytes) : Release h (.visible k) (.plain b)
  | callEnabled (b : Bytes) : Release h .callEnabled (.plain b)
  | authPresent (b : Bytes) : Release h .authPresent (.plain b)
  | request (r : Request) (seen : r ∈ h.requests) :
      Release h .requestSignature (.signature (message r.network r.target))
  | transaction (e : Exchange digest) (seen : e ∈ h.transactions) :
      Release h .transactionSignature (.signature e.draft.signingMessage)
  | privateKey : Release h .privateKey .key
  | credentials : Release h .credentials .password

inductive Known (h : History digest) : Term → Prop
  | data (b : Bytes) : Known h (.plain b)
  | observe (name : String) (input : Input) (value : Term)
      (listed : (name, input) ∈ publicFields ++ wireFields)
      (fromField : Release h input value) : Known h value
  | pair {x y} (l : Known h x) (r : Known h y) : Known h (.pair x y)
  | left {x y} (p : Known h (.pair x y)) : Known h x
  | right {x y} (p : Known h (.pair x y)) : Known h y
  | sign (m : Bytes) (sk : Known h .key) : Known h (.signature m)
  | readMessage {m} (sg : Known h (.signature m)) : Known h (.plain m)

def Permitted (h : History digest) : Term → Prop
  | .plain _ => True
  | .key | .password => False
  | .signature m => (∃ r ∈ h.requests, m = message r.network r.target) ∨
      (∃ e ∈ h.transactions, m = e.draft.signingMessage)
  | .pair x y => Permitted h x ∧ Permitted h y

theorem closure {term : Term} (proof : Known history term) : Permitted history term := by
  induction proof with
  | data => trivial
  | observe name input value listed fromField =>
    have safe : publicInput input = true ∨ wireInput input = true := by
      rcases List.mem_append.mp listed with h | h
      · exact .inl (List.all_eq_true.mp only_permitted_inputs.1 _ h)
      · exact .inr (List.all_eq_true.mp only_permitted_inputs.2.1 _ h)
    cases fromField with
    | field | callEnabled | authPresent => trivial
    | request r seen => exact .inl ⟨r, seen, rfl⟩
    | transaction e seen => exact .inr ⟨e, seen, rfl⟩
    | privateKey | credentials => simp [publicInput, wireInput] at safe
  | pair _ _ x y => exact ⟨x, y⟩
  | left _ p => exact p.1
  | right _ p => exact p.2
  | sign _ _ impossible => exact False.elim impossible
  | readMessage => trivial

theorem secrecy (h : History digest) :
    ¬ Known h .key ∧ ¬ Known h .password :=
  ⟨fun p => closure p, fun p => closure p⟩

theorem separate_domains (network target : Bytes) (size : network.length = 32) :
    32 < (message network target).length := by
  have nonempty : 0 < domain.length := by decide
  simp only [message, List.length_append, size]
  omega

/-- A request signature authenticates exactly the same network and encoded
    target as one of the recorded requests. It can be replayed. -/
theorem request_origin (network target : Bytes) (size : network.length = 32)
    (known : Known history (.signature (message network target))) :
    ∃ r ∈ history.requests, network = r.network ∧ target = r.target ∧
      r.scope.Bound ∧ r.scope.requestedEnv ≠ "" ∧ r.outbound = r.scope.account := by
  rcases closure known with ⟨r, seen, eq⟩ | ⟨e, _, eq⟩
  · obtain ⟨net, fields⟩ := (message_injective _ _ _ _ size r.networkSize).mp eq
    exact ⟨r, seen, net, fields, (http_binding _ _).mp r.reached⟩
  · have long := separate_domains network target size
    have short := ((reaches_signing digest e.draft).mp e.reached).2.1
    rw [eq, short] at long
    omega

/-- A signature over a transaction-sized message cannot originate from the
    canonical HTTP request domain. Reuse remains possible. For a different
    transaction payload to have the same signed digest requires a collision. -/
theorem transaction_origin (payload : Bytes) (size : (digest payload).length = 32)
    (known : Known history (.signature (digest payload))) :
    ∃ e ∈ history.transactions, e.draft.scope.Bound ∧ e.draft.scope.requestedEnv ≠ "" ∧
      e.draft.initialAccount = e.selected ∧ e.draft.outbound = e.selected ∧
      e.draft.scope.account = e.selected ∧ e.draft.scope.network = e.nativeNetwork ∧
      e.keyBound ∧ e.feeValid ∧
      e.code = e.artifact ∧ e.canonical = e.arguments ∧
      e.draft.beforeSign < e.draft.expires ∧
      digest payload = digest e.draft.payload ∧
      (payload = e.localPayload ∨
        (payload ≠ e.localPayload ∧ digest payload = digest e.localPayload)) := by
  rcases closure known with ⟨e, _, http⟩ | ⟨e, seen, tx⟩
  · have long := separate_domains e.network e.target e.networkSize
    rw [← http, size] at long
    omega
  · obtain ⟨_, account, network, key, fee, code, args, computed, draft, _⟩ :=
      intent_before_signature digest e.draft e.size e.selected e.nativeNetwork e.code e.artifact
        e.canonical e.arguments (digest e.localPayload) e.keyBound e.feeValid e.native e.reached
    obtain ⟨live, bound, env, initial, outbound⟩ :=
      ((reaches_signing digest e.draft).mp e.reached).2.2.2.2.2.2
    have eq := tx.trans computed.symm
    refine ⟨e, seen, bound, env, initial.trans account, outbound.trans account,
      account, network, key, fee, code, args, live, eq.trans draft, ?_⟩
    by_cases same : payload = e.localPayload
    · exact .inl same
    · exact .inr ⟨same, eq⟩

end SoraSwap.Protocol
