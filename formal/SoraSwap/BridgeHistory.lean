/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeRegistry

/-!
Resolve earlier settlements using the registry at the *end* of a trace.
Route enablement, proof authority and guardian pauses still come from the
opening snapshot of the individual call. These can change independently.
-/
namespace SoraSwap.BridgePublic
open Settlement (Call Registry Controls)

variable {n : Nat} {s t u : View n} {e : Event n} {es : List (Event n)}
  {r k i j : Nat} {a b x : Fin n} {q d z : Int} {c : Ledger.Asset}

def View.catalog (s : View n) : Registry n where
  key := s.key
  asset := s.asset
  vault := s.vault
  homeDomain k := (s.home k).toNat

def View.controls (s : View n) : Controls n where
  registered := s.existsRoute
  enabled r := decide (s.enabled r = 1)
  paused coin := decide (s.paused coin ≠ 0)
  proofAuthority := s.proof

def View.ticket (s : View n) (i : Nat) : Option (Settlement.Outbound n) :=
  if s.sent i then some ⟨s.path i,s.sender i,s.destination i,(s.amount i).toNat,(s.nonce i).toNat⟩
  else none

/-- Project actual settlement records. Queued global balances may be signed
    and may omit other partitions. The host ledger is supplied separately. -/
def View.book (s : View n) (l : Ledger.State n) : Settlement.State n where
  ledger := l
  locked k := (s.locked k).toNat
  nextNonce r := (s.nextNonce r).toNat
  outbound := s.ticket
  consumed i := decide (s.consumed i = 1)

def Event.call : Event n → Option (Call n)
  | .send a r i j q _ => some ⟨r,i,q.toNat,.send a j⟩
  | .receive a r i x q => some ⟨r,i,q.toNat,.receive a x⟩
  | _ => none

structure Resolved (s u : View n) (r : Nat) : Prop where
  present : u.existsRoute r = true
  key : u.key r = s.key r
  asset : u.asset (u.key r) = s.coin r
  vault : u.vault (u.key r) = s.custody r
  domain : u.home (u.key r) = s.home (s.key r)
  localKey : u.catalog.homeDomain (u.key r) = 0 ↔ s.home (s.key r) = 0

theorem Ready.resolve (ready : Ready s) (present : s.existsRoute r = true)
    (keep : Permanent s u) : Resolved s u r := by
  have row := ready.linked r present
  obtain ⟨⟨⟨⟨⟨⟨⟨existsAt,key⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := keep.routes r present
  obtain ⟨⟨⟨_,asset⟩,domain⟩,_⟩ := keep.listed _ row.listed
  have bound := (keep.bound _ row.bound).2
  refine ⟨existsAt,key,?_,?_,?_,?_⟩
  · rw [key,asset,row.coin]
  · rw [key,bound,row.custody]
  · rw [key,domain]
  · have nonnegative := ready.domains _ row.listed
    simp only [View.catalog,key,domain]
    omega

theorem Permanent.ticket (keep : Permanent s t) (same : (t.sent i = true) = (s.sent i = true)) :
    t.ticket i = s.ticket i := by
  unfold View.ticket
  by_cases hit : s.sent i = true
  · obtain ⟨⟨⟨⟨⟨⟨yes,path⟩,sender⟩,dst⟩,amount⟩,nonce⟩,_⟩ := keep.sent i hit
    simp [hit,yes,path,sender,dst,amount,nonce]
  simp [hit,show ¬ t.sent i = true from fun h => hit (same.mp h)]

theorem Init.empty {g : Fin n} (h : Init s t a c b q x g) (l : Ledger.State n) :
    t.book l = Settlement.initial l := by
  have locked : (fun k => (t.locked k).toNat) = (fun _ => 0) := by
    funext k
    simp [(h.reserve k).1]
  have next : (fun r => (t.nextNonce r).toNat) = (fun _ => 1) := by
    funext r
    simp [(h.reserve r).2]
  have tickets : t.ticket = (fun _ => none) := by
    funext i
    simp [View.ticket,(h.history i).1]
  have consumed : (fun i => decide (t.consumed i = 1)) = (fun _ => false) := by
    funext i
    simp [(h.history i).2]
  simp only [View.book,Settlement.initial,locked,next,tickets,consumed]

theorem Send.permitted (h : Send s t a r i j q z) (ready : Ready s) (keep : Permanent t u)
    (l : Ledger.State n) :
    Settlement.permitted u.catalog s.controls (s.book l) ⟨r,i,q.toNat,.send a j⟩ = true := by
  have close := ready.resolve h.active.1 (h.toPermanent.trans keep)
  have now := ready.resolve h.active.1 h.toPermanent
  have different : u.catalog.homeDomain (u.catalog.key r) ≠ 0 ∨ a ≠ s.custody r := by
    by_cases home : u.catalog.homeDomain (u.key r) = 0
    · have eq := close.localKey.mp home
      rw [← now.domain] at eq
      have same := (h.routes _ h.active.1).1.1.1.1.2
      exact .inr (by simpa only [same] using h.different eq)
    exact .inl home
  have pos : 0 < q.toNat := by have := h.safe.2; omega
  simpa [Settlement.permitted,View.controls,View.book,View.ticket,h.active.1,h.active.2,
    h.fresh,show u.catalog.asset (u.catalog.key r) = _ from close.asset,
    show u.catalog.vault (u.catalog.key r) = _ from close.vault,h.safe.1,pos] using different

theorem Receive.permitted (h : Receive s t a r i x q) (ready : Ready s) (keep : Permanent t u)
    (l : Ledger.State n) :
    Settlement.permitted u.catalog s.controls (s.book l) ⟨r,i,q.toNat,.receive a x⟩ = true := by
  have close := ready.resolve h.active.1 (h.toPermanent.trans keep)
  have now := ready.resolve h.active.1 h.toPermanent
  have cap : u.catalog.homeDomain (u.key r) ≠ 0 ∨ q.toNat ≤ (s.locked (s.key r)).toNat := by
    by_cases home : u.catalog.homeDomain (u.key r) = 0
    · have eq := close.localKey.mp home
      rw [← now.domain] at eq
      have bound := h.cap eq
      exact .inr (by omega)
    exact .inl home
  have pos : 0 < q.toNat := by have := h.safe.2; omega
  have asset : u.asset (s.key r) = s.coin r := close.key ▸ close.asset
  simpa [Settlement.permitted,View.controls,View.book,h.active.1,h.active.2,h.authorized,
    h.fresh,View.catalog,close.key,asset,h.safe.1,pos] using cap

theorem Trace.nextNonce (h : Trace s es t) (r : Nat) : s.nextNonce r ≤ t.nextNonce r := by
  induction h with
  | nil => exact Int.le_refl _
  | cons step _ ih => exact Int.le_trans (step.nonce r) ih

theorem Send.receipt (h : Send s t a r i j q z) (ready : Ready s) (after : Trace t es u) :
    u.sent i = true ∧ u.path i = r ∧ u.sender i = a ∧ u.destination i = j ∧
    u.amount i = q ∧ u.nonce i = z ∧ u.status i = 1 ∧ 1 ≤ z ∧ z < u.nextNonce r := by
  obtain ⟨⟨⟨⟨⟨⟨hit,path⟩,sender⟩,dst⟩,amount⟩,nonce⟩,status⟩ := after.permanent.sent i h.saved.1
  have next := after.nextNonce r
  rw [h.nextNonce] at next
  exact ⟨hit,path.trans h.saved.2,sender.trans h.issuer.1,dst.trans h.issuer.2,
    amount.trans h.amountSent,nonce.trans h.posted.1,status.trans h.posted.2,
    h.nonce.symm ▸ ready.nonce r,by omega⟩

theorem Send.no_replay (h : Send s t a r i j q z) (after : Trace t es u)
    {v : View n} {r' j' : Nat} {z' : Int} : ¬ Send u v b r' i j' d z' := by
  intro other
  exact other.fresh (after.permanent.sent i h.saved.1).1.1.1.1.1.1

theorem Receive.no_replay (h : Receive s t a r i x q) (after : Trace t es u)
    {v : View n} {r' : Nat} {y : Fin n} : ¬ Receive u v b r' i y d := by
  intro other
  have consumed := after.permanent.used i h.consumed
  have fresh := other.fresh
  omega

theorem Bind.no_replacement (h : Bind s t a k x) (after : Trace t es u) :
    u.bound k = true ∧ u.vault k = x := by
  obtain ⟨bound,vault⟩ := after.permanent.bound k h.binding.1
  exact ⟨bound,vault.trans h.binding.2⟩

theorem Govern.reactivation {m : Nat} (h : Govern s t a m r k d) (after : Trace t es u)
    {v : View n} {m' k' : Nat} (again : Govern u v b m' r k' z) :
    m' = m ∧ k' = k ∧ z = d ∧ v.custody r = t.custody r ∧
    v.coin r = t.coin r ∧ v.routeOwner r = t.routeOwner r ∧ b = u.proof := by
  obtain ⟨⟨⟨⟨⟨⟨⟨_,key⟩,coin⟩,vault⟩,domain⟩,owner⟩,_⟩,message⟩ :=
    (after.permanent.trans again.toPermanent).routes r h.created.1
  exact ⟨again.policy.2.symm.trans (message.trans h.policy.2),
    again.created.2.symm.trans (key.trans h.created.2),
    again.domain.2.symm.trans (domain.trans h.domain.2),vault,coin,owner,
    again.operator.trans again.authority⟩

end SoraSwap.BridgePublic
