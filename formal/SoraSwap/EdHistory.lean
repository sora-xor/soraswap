/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EdObserver
import SoraSwap.PrivateCount

/-!
A posted call belongs to a signer with a verified key pair. Prohibit
request and message reuse across the whole equivalence class for the
signing scalar, including distinct profiles in later intervals.
-/
namespace SoraSwap.EdHistory
open EdPublic (derive)
open EdBinding (Alias Key)
open EdObserver (Before Release)
open CredentialBinding (Uses Bound)
open SharedSeries (Protected)
open SignerTimeline (Population Event)
open PostedHistory (Batch batch posted)
open CanonicalRequest (Accepted Request signed)
open MultiSigner (Step ledger events)
open Ledger (State)

variable {n : Nat} {p : Population} {s : State n}
  {xs l r : List (Step p n)} {b : Batch n} {j k : Nat} {q : Request}

theorem occurrence (hit : b ∈ posted s xs) :
    ∃ l x r t, xs = l ++ .invoke x :: r ∧ b = batch x ∧
      Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t ∧ x.inv.ops ≠ [] := by
  induction xs generalizing s with
  | nil => contradiction
  | cons y ys ih =>
    rw [show y::ys = [y] ++ ys from rfl, PostedHistory.append,List.mem_append] at hit
    rcases hit with first|later
    · rcases PrivateCount.single s y with empty|⟨x,t,rfl,ran,active,eq⟩
      · rw [empty] at first; contradiction
      rw [eq,List.mem_singleton] at first
      exact ⟨[],x,ys,t,rfl,first,ran,active⟩
    · obtain ⟨l,x,r,t,split,eq,ran,active⟩ := ih later
      refine ⟨[y] ++ l,x,r,t,by simp [split],eq,?_,active⟩
      rw [SharedSeries.ledger_append]; exact ran

theorem seen {x : MultiSigner.Call n} (loc : xs = l ++ .invoke x :: r)
    {req : Accepted} (direct : SharedSeries.Direct l k req) : Uses (events xs) k := by
  obtain ⟨d,hit,_⟩ := direct
  refine .inl ⟨.browser d,?_⟩
  rw [loc,show events (l ++ .invoke x :: r) = events l ++ events r by simp [events]]
  exact List.mem_append_left _ hit

theorem signer (safe : Protected s xs) (hit : b ∈ posted s xs) (tag : b.tag = some (j,q)) :
    Uses (events xs) j := by
  obtain ⟨l,x,r,t,loc,rfl,ran,active⟩ := occurrence hit
  obtain ⟨k,req,source,direct,_⟩ := safe _ _ _ _ loc ran active
  simp only [batch,source,Option.map_some,Option.some.injEq,Prod.mk.injEq] at tag
  rw [← tag.1]
  exact seen loc direct

def NoReuse (t : State n) (r : List (Step p n)) (k : Nat) (req : Accepted) :=
  ∀ b ∈ posted t r, ∀ j q, b.tag = some (j,q) → Alias p j k →
    q ≠ req.val ∧ signed (p.sha j) q ≠ signed (p.sha k) req.val

structure Report (s : State n) (xs : List (Step p n)) : Prop where
  protectedAll : EdObserver.Protected (events xs)
  keys : ∀ k, Uses (events xs) k → Key (p.secret k) (p.verification k)
  aliases : ∀ k j, Uses (events xs) k → Uses (events xs) j →
    (p.verification k = p.verification j ↔ Alias p k j)
  postedCalls : ∀ l x r t, xs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t → x.inv.ops ≠ [] →
    ∃ k req, x.tag = some (k,req) ∧ SharedSeries.Direct l k req ∧ NoReuse t r k req ∧
      ∀ i, Before (events xs) i (.signature k (signed (p.sha k) req.val)) ↔
        ∃ j d, Event.send j (.browser d) ∈ (events xs).take i ∧ Release p k req j d

theorem report (safe : Protected s xs) (ok : CredentialBinding.accept derive (events xs) = true) :
    Report s xs := by
  have bound := (CredentialBinding.accept_iff.mp ok).2
  refine ⟨EdObserver.secure.mp (CredentialBinding.accept_iff.mp ok).1,
    fun _ active => EdBinding.used bound active,fun _ _ => EdBinding.aliases bound,?_⟩
  intro l x r t loc ran active
  obtain ⟨k,req,tag,direct,previous⟩ := safe l x r t loc ran active
  have used := seen loc direct
  refine ⟨k,req,tag,direct,?_,EdObserver.available ok used previous.clear⟩
  intro b later j q label same
  have present : b ∈ posted s xs := by
    rw [PostedHistory.occurrence loc ran active]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ later)
  have other := signer safe present label
  exact previous.unused _ later j q label ((EdBinding.aliases bound other used).mpr same)

end SoraSwap.EdHistory
