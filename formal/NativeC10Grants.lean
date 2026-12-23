/- SPDX-License-Identifier: Apache-2.0 -/
import Iroha.Core.Ledger

/-!
Ordered borrowed permission lookup. Decode results refer to the exact
typed payload requested by the permission name. A local JSON deferral
stops the search. An ordinary malformed payload is a non-match.
-/
namespace SoraSwap.NativeC10Grants
open Iroha (AccountId)

inductive Request where
  | instanceGrant (address name : String)
  | lifecycle (address selector : String)
  | chain (name : String)
  deriving DecidableEq

inductive Payload where
  | instanceGrant (address name : String)
  | lifecycle (address selector : String)
  | literal (raw : String)
  | malformed
  | deferred
  deriving DecidableEq

structure Token where
  name : String
  payload : Payload
  deriving DecidableEq

def Request.token : Request → Token
  | .instanceGrant address name =>
      ⟨"CanUseContractPermission",.instanceGrant address name⟩
  | .lifecycle address selector =>
      ⟨"CanInvokeContractEntrypoint",.lifecycle address selector⟩
  | .chain name => ⟨name,.literal "null"⟩

def blocked (r : Request) (t : Token) : Bool :=
  match r with
  | .chain _ => false
  | _ => decide (t.name = r.token.name ∧ t.payload = .deferred)

def scan (r : Request) : List Token → Option Bool
  | [] => some false
  | t :: ts =>
    if blocked r t then none
    else if t = r.token then some true
    else scan r ts

structure Grants where
  direct : AccountId → Option (List Token)
  roles : AccountId → List Nat
  members : Nat → Option (List Token)

def inherited (g : Grants) (a : AccountId) :=
  (g.roles a).flatMap fun i => (g.members i).getD []

def lookup (g : Grants) (a : AccountId) (r : Request) :=
  (g.direct a).bind fun ts => scan r (ts ++ inherited g a)

def Granted (g : Grants) (a : AccountId) (r : Request) : Prop :=
  ∃ direct pre post, g.direct a = some direct ∧
    direct ++ inherited g a = pre ++ r.token :: post ∧
    ∀ x ∈ pre, blocked r x = false ∧ x ≠ r.token

variable {g : Grants} {a : AccountId} {r : Request} {ts : List Token}

theorem unblocked (r : Request) : blocked r r.token = false := by
  cases r <;> simp [blocked,Request.token]

theorem skip {pre : List Token}
    (h : ∀ x ∈ pre, blocked r x = false ∧ x ≠ r.token) (rest : List Token) :
    scan r (pre ++ rest) = scan r rest := by
  induction pre with
  | nil => rfl
  | cons x pre ih =>
    simp only [List.forall_mem_cons] at h
    simp [scan,h.1.1,h.1.2,ih h.2]

theorem found :
    scan r ts = some true ↔
      ∃ pre post, ts = pre ++ r.token :: post ∧
        ∀ x ∈ pre, blocked r x = false ∧ x ≠ r.token := by
  constructor
  · induction ts with
    | nil => simp [scan]
    | cons t ts ih =>
      intro hit
      rw [scan] at hit
      split at hit
      · contradiction
      rename_i notBlocked
      split at hit
      · subst t
        exact ⟨[],ts,rfl,by simp⟩
      rename_i different
      obtain ⟨pre,post,equal,first⟩ := ih hit
      exact ⟨t :: pre,post,by rw [equal]; rfl,by simp only [List.forall_mem_cons]; exact ⟨⟨by simpa using notBlocked,different⟩,first⟩⟩
  · rintro ⟨pre,post,rfl,first⟩
    rw [skip first]
    simp [scan,unblocked]

theorem exactGrant :
    lookup g a r = some true ↔ Granted g a r := by
  simp only [lookup,Option.bind_eq_some_iff,found,Granted]
  constructor
  · rintro ⟨direct,hit,pre,post,eq,first⟩
    exact ⟨direct,pre,post,hit,eq,first⟩
  · rintro ⟨direct,pre,post,hit,eq,first⟩
    exact ⟨direct,hit,pre,post,eq,first⟩

theorem Granted.source (h : Granted g a r) :
    ∃ direct, g.direct a = some direct ∧
      (r.token ∈ direct ∨ ∃ role ∈ g.roles a, ∃ ts, g.members role = some ts ∧ r.token ∈ ts) := by
  obtain ⟨direct,pre,post,read,order,_⟩ := h
  refine ⟨direct,read,?_⟩
  have here : r.token ∈ direct ++ inherited g a := by rw [order]; simp
  rcases List.mem_append.mp here with left | right
  · exact .inl left
  obtain ⟨role,yes,inside⟩ := List.mem_flatMap.mp right
  cases hit : g.members role with
  | none => simp [hit] at inside
  | some ts => exact .inr ⟨role,yes,ts,hit,by simpa [hit] using inside⟩

theorem deferred {pre post : List Token} {t : Token}
    (earlier : ∀ x ∈ pre, blocked r x = false ∧ x ≠ r.token)
    (stop : blocked r t = true) :
    scan r (pre ++ t :: post) = none := by rw [skip earlier]; simp [scan,stop]

end SoraSwap.NativeC10Grants
