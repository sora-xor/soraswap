/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBridgePrivacy

/-!
Two runs over the same public requests. A scope bounds the rows that
may be queried, including adaptive calls. Even inside the scope only
occupancy of old listings and outgoing messages matters. The ledger
and admission policy may vary independently between the runs.
-/
namespace SoraSwap.CodeBridgeSession
open CodeBridgeSelect (Encoding)
open CodeBridgeApproval (registration)
open CodeBridgePrivacy (mask)
open CodeBridgeReceipt (Receipt report success observe)
open CodePolicy (Loaded)
open BridgePosted (Manager State Action)
open Ledger (Admit)

variable {n : Nat}

structure Scope where
  listing : Nat → Prop
  reserve : Nat → Prop
  nonce : Nat → Prop
  outbound : Nat → Prop
  consumed : Nat → Prop

structure Same (b : Scope) (s t : State n) : Prop where
  listed : ∀ k, b.listing k → (s.entries k).isSome = (t.entries k).isSome
  held : ∀ k, b.reserve k → s.cash.locked k = t.cash.locked k
  nonce : ∀ r, b.nonce r → s.cash.nextNonce r = t.cash.nextNonce r
  sent : ∀ i, b.outbound i → (s.cash.outbound i).isSome = (t.cash.outbound i).isSome
  used : ∀ i, b.consumed i → s.cash.consumed i = t.cash.consumed i

def within (b : Scope) (c : Manager n) : Action n → Prop
  | .register k .. => b.listing k
  | .relay e =>
    b.reserve (c.registry.key e.route) ∧
    match e.direction with
    | .send .. => b.nonce e.route ∧ b.outbound e.id
    | .receive .. => b.consumed e.id

def update (file : CodeImage.File) (z : Encoding) (c : Manager n) (auth : Admit n)
    (s : State n) (a : Fin n) : Action n → State n
  | .register k coin h d =>
    let book := (CodeBridgeListing.execute file auth s.book (registration c a k coin h d)).getD s.book
    ⟨{s.cash with ledger := book.ledger},book.entries⟩
  | .relay e =>
    {s with cash := CodeBridgeCommit.commit file z c.registry c.controls auth s.cash e}

variable {x : Loaded} {b : Scope} {c : Manager n} {z : Encoding} {s t : State n}
  {a : Fin n} {op : Action n} {grant other : Admit n}

private theorem occupancy {α β : Type} {u v : Option α} (value : β)
    (same : u.isSome = v.isSome) :
    u.map (fun _ => value) = v.map (fun _ => value) := by
  cases u <;> cases v <;> first | rfl | contradiction

theorem masked (same : Same b s t) (access : within b c op) :
    mask c s a op = mask c t a op := by
  cases op with
  | register k coin h d =>
    simp only [mask,occupancy (BridgeCustody.Listing.mk 0 a 0 0 0) (same.listed k access)]
  | relay e =>
    obtain ⟨r,i,q,dir⟩ := e
    cases dir with
    | send =>
      change b.reserve (c.registry.key r) ∧ b.nonce r ∧ b.outbound i at access
      simp only [mask,same.held _ access.1,same.nonce _ access.2.1,
        occupancy (Settlement.Outbound.mk 0 a 0 0 0) (same.sent _ access.2.2)]
    | receive =>
      change b.reserve (c.registry.key r) ∧ b.consumed i at access
      simp only [mask,same.held _ access.1,same.used _ access.2]

private theorem listing {u : BridgeCustody.Book n} {k coin : Nat} {h d : Int}
    (ok : CodeBridgeImage.Checked x)
    (paid : CodeBridgeListing.execute x.file grant s.book (registration c a k coin h d) = some u)
    (i : Nat) : (u.entries i).isSome = if i = k then true else (s.entries i).isSome := by
  rw [CodeBridgeListing.execute,CodeBridgeListing.proposed ok] at paid
  split at paid
  · simp only [Option.bind_some,CodeBridgeDecode.post,CodeBridgePost.listed,Option.map_map,
      Option.map_eq_some_iff,Function.comp_apply] at paid
    obtain ⟨_,_,rfl⟩ := paid
    by_cases eq : i = k <;> simp [registration,eq,BridgePosted.State.book]
  · contradiction

theorem preserve (ok : CodeBridgeImage.Checked x) (same : Same b s t)
    (bit : success x.file z c grant s a op = success x.file z c other t a op) :
    Same b (update x.file z c grant s a op) (update x.file z c other t a op) := by
  cases op with
  | register k coin h d =>
    cases l : CodeBridgeListing.execute x.file grant s.book (registration c a k coin h d) <;>
      cases r : CodeBridgeListing.execute x.file other t.book (registration c a k coin h d) <;>
      simp only [success,update,l,r] at bit ⊢
    · exact same
    · cases bit
    · cases bit
    · refine ⟨?_,same.held,same.nonce,same.sent,same.used⟩
      intro i hi
      simp only [Option.getD_some,listing ok l,listing ok r,same.listed i hi]
  | relay e =>
    cases l : CodeBridgeCommit.execute x.file z c.registry c.controls grant s.cash e <;>
      cases r : CodeBridgeCommit.execute x.file z c.registry c.controls other t.cash e <;>
      simp only [success,update,CodeBridgeCommit.commit,l,r,Option.getD_some,Option.getD_none] at bit ⊢
    · exact same
    · cases bit
    · cases bit
    · obtain ⟨_,_,_,left,_⟩ := CodeBridgeCommit.applied ok l
      obtain ⟨_,_,_,right,_⟩ := CodeBridgeCommit.applied ok r
      rw [left,right]
      cases dir : e.direction <;> refine ⟨same.listed,?_,?_,?_,?_⟩ <;>
        intro i hi <;> simp only [Settlement.record,dir] <;>
        first | exact same.used i hi | exact same.sent i hi | exact same.nonce i hi |
          simp only [same.held i hi] | simp only [same.nonce i hi] |
          (split <;> first | rfl | exact same.used i hi | exact same.sent i hi)

end SoraSwap.CodeBridgeSession
