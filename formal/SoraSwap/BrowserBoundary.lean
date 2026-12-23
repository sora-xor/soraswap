/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.MutationConsent

/-!
Which HTTP requests the two local servers dispatch. The servers hold the
signing key and do not authenticate users, so the page that sent a call has
to be the one served by this listener.

`Listener` is the local address of the accepted connection, as reported by
the socket. The model takes header parsing and the browser rules for `Host`
and `Origin` as inputs: a browser names the authority in the URL, and every
POST carries the serialized origin of the page. A process that is not a
browser can choose both headers, see `direct`.
-/
namespace SoraSwap.BrowserBoundary
open MutationConsent (Deployment Endpoint Flags Allowed)
open MutationConsent.Projection (dispatch)
open Privacy Privacy.Source

structure Listener where
  address : String
  port : Nat
  deriving DecidableEq

structure Request where
  path : String
  hosts : List String
  origins : List String
  deriving DecidableEq

namespace Projection

def loopback (l : Listener) : Bool := l.address.startsWith "127."

def suffix (l : Listener) : String := if l.port = 80 then "" else ":" ++ toString l.port

def authorities (l : Listener) : List String :=
  if loopback l then [l.address ++ suffix l, "localhost" ++ suffix l] else [l.address ++ suffix l]

def accepts (l : Listener) (r : Request) : Bool :=
  match r.hosts with
  | [host] => (authorities l).contains host &&
      (r.origins.isEmpty || r.origins == ["http://" ++ host]) &&
      (loopback l || r.path != "/api/call")
  | _ => false

/-- The reply to a refused request is fixed before any profile is read. -/
def serve {α : Type} (l : Listener) (r : Request) (handler : Request → α) (refused : α) : α :=
  if accepts l r then handler r else refused

end Projection
open Projection

/-- The names under which a browser can load pages from this listener. -/
def Own (l : Listener) (host : String) := host ∈ authorities l

theorem accepted {l : Listener} {r : Request} :
    accepts l r ↔ ∃ host, r.hosts = [host] ∧ Own l host ∧
      (r.origins = [] ∨ r.origins = ["http://" ++ host]) ∧
      (loopback l ∨ r.path ≠ "/api/call") := by
  rcases r with ⟨path, hosts, origins⟩
  rcases hosts with _ | ⟨host, _ | _⟩ <;>
    simp [accepts, Own, and_assoc, List.isEmpty_iff]

/-! ## Pages -/

structure Page where
  secure : Bool
  authority : String
  deriving DecidableEq

def Page.origin (p : Page) : String := (if p.secure then "https://" else "http://") ++ p.authority

theorem origin_iff {p : Page} {host : String} :
    p.origin = "http://" ++ host ↔ p.secure = false ∧ p.authority = host := by
  rcases p with ⟨_ | _, a⟩
  · simp [Page.origin, String.ext_iff]
  · simp [Page.origin, String.ext_iff]

/-- A POST from a page to `http://target`, whichever fetch mode it uses. -/
def Page.post (p : Page) (target path : String) : Request := ⟨path, [target], [p.origin]⟩

/-- A POST is dispatched exactly for a page served by this listener that
    calls the authority it was loaded from. -/
theorem page_iff {l : Listener} {p : Page} {target path : String} :
    accepts l (p.post target path) ↔
      p.secure = false ∧ p.authority = target ∧ Own l target ∧
      (loopback l ∨ path ≠ "/api/call") := by
  simp [accepted, Page.post, origin_iff, and_assoc, and_comm, and_left_comm]

/-- DNS rebinding. The attacker's name resolves to this socket, so the
    browser treats the call as same-origin and sends no preflight. -/
theorem rebound {l : Listener} {p : Page} (foreign : ¬ Own l p.authority) (target path : String) :
    accepts l (p.post target path) = false := by
  rw [Bool.eq_false_iff]
  intro ok
  obtain ⟨-, same, own, -⟩ := page_iff.mp ok
  exact foreign (same ▸ own)

/-- Reads are bound to the listener as well. A same-origin GET has no Origin. -/
theorem rebound_read {l : Listener} {name : String} (foreign : ¬ Own l name)
    (path : String) (origins : List String) : accepts l ⟨path, [name], origins⟩ = false := by
  rw [Bool.eq_false_iff]
  intro ok
  obtain ⟨host, eq, own, -⟩ := accepted.mp ok
  exact foreign (List.cons.inj eq |>.1 ▸ own)

/-! ## Signed calls -/

variable {norm : String → String} {flags : Flags} {dep : Deployment}
  {signer : Option Endpoint} {url : Endpoint} {scope : Scope}

/-- The signed route composed with the public consent gate. -/
def signed (l : Listener) (r : Request) (norm : String → String) (flags : Flags)
    (dep : Deployment) (signer : Option Endpoint) (scope : Scope) : Option Endpoint :=
  serve l r (fun _ => dispatch norm flags dep signer scope) none

/-- Every browser call that reaches the signer came from this listener's own
    page over loopback, and satisfies the complete consent condition. -/
theorem signed_page {l : Listener} {p : Page} {target : String}
    (ok : signed l (p.post target "/api/call") norm flags dep signer scope = some url) :
    p.secure = false ∧ p.authority = target ∧ Own l target ∧ loopback l ∧
      Allowed norm flags dep signer scope url := by
  unfold signed serve at ok
  split at ok
  · rename_i pass
    obtain ⟨plain, same, own, near⟩ := page_iff.mp pass
    exact ⟨plain, same, own, near.resolve_right (by simp), MutationConsent.dispatched.mp ok⟩
  · cases ok

/-- No request can use the key through a listener on another interface. -/
theorem remote {l : Listener} (far : loopback l = false) (hosts origins : List String) :
    signed l ⟨"/api/call", hosts, origins⟩ norm flags dep signer scope = none := by
  have : accepts l ⟨"/api/call", hosts, origins⟩ = false := by
    rw [Bool.eq_false_iff]
    intro ok
    obtain ⟨-, -, -, -, near⟩ := accepted.mp ok
    simp [far] at near
  simp [signed, serve, this]

/-- The reply to a refused request carries nothing about accounts or keys. -/
theorem private_refusal {α : Type} {l : Listener} {r : Request} (no : accepts l r = false)
    (left right : Request → α) (refused : α) :
    serve l r left refused = serve l r right refused := by simp [serve, no]

/-- The limit of this check. A local process that is not a browser can omit
    Origin and name the listener, and is then dispatched. -/
theorem direct (l : Listener) (near : loopback l) (path : String) :
    accepts l ⟨path, [l.address ++ suffix l], []⟩ := by
  refine accepted.mpr ⟨_, rfl, ?_, .inl rfl, .inl near⟩
  simp [Own, authorities, near]

/-! ## Witnesses for both decisions -/

private def desk : Listener := ⟨"127.0.0.1", 4274⟩

example : accepts desk ((⟨false, "127.0.0.1:4274"⟩ : Page).post "127.0.0.1:4274" "/api/call") := by decide +kernel
example : accepts desk ((⟨false, "localhost:4274"⟩ : Page).post "localhost:4274" "/api/call") := by decide +kernel
example : ¬ accepts desk ((⟨false, "attacker.example:4274"⟩ : Page).post "attacker.example:4274" "/api/call") := by decide +kernel
example : ¬ accepts desk ((⟨false, "localhost:9000"⟩ : Page).post "localhost:4274" "/api/call") := by decide +kernel
example : ¬ accepts ⟨"192.168.1.5", 4274⟩ ⟨"/api/call", ["192.168.1.5:4274"], []⟩ := by decide +kernel

end SoraSwap.BrowserBoundary
