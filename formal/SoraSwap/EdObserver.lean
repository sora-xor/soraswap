/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EdBinding

/-!
Let the symbolic observer pool all signing capabilities under the
same Ed25519 scalar. This includes equal seeds and also permits equal
scalars from different seeds. A key atom denotes the ability to sign.
-/
namespace SoraSwap.EdObserver
open EdBinding (Alias)
open EdPublic (derive)
open SignerIsolation (Bytes Item)
open SignerTimeline (Population Event)
open SharedObserver (Pooled)
open CredentialBinding (Uses Bound)
open CredentialGuard (allUsers)
open CanonicalRequest (Accepted signed)
open MultiSigner (Step events)

variable {n : Nat} {p : Population} {xs : List (Event p)} {k j i : Nat}
  {steps : List (Step p n)} {m : Bytes} {item : Item} {req : Accepted}

inductive Learns (xs : List (Event p)) : Item → Prop where
  | pool {a : Item} (h : Pooled xs a) : Learns xs a
  | key {k j : Nat} (same : Alias p k j) (h : Learns xs (.key j)) : Learns xs (.key k)
  | sig {k j : Nat} {m : Bytes} (same : Alias p k j) (h : Learns xs (.signature j m)) :
      Learns xs (.signature k m)
  | pair {a b : Item} (l : Learns xs a) (r : Learns xs b) : Learns xs (.pair a b)
  | left {a b : Item} (h : Learns xs (.pair a b)) : Learns xs a
  | right {a b : Item} (h : Learns xs (.pair a b)) : Learns xs b
  | sign {k : Nat} (m : Bytes) (h : Learns xs (.key k)) : Learns xs (.signature k m)
  | message {k : Nat} {m : Bytes} (h : Learns xs (.signature k m)) : Learns xs (.data m)

def Before (xs : List (Event p)) (i : Nat) (a : Item) := Learns (xs.take i) a

def Origin (xs : List (Event p)) : Item → Prop
  | .key k => ∃ j, Alias p k j ∧ Pooled xs (.key j)
  | .signature k m => ∃ j, Alias p k j ∧ Pooled xs (.signature j m)
  | .pair a b => Origin xs a ∧ Origin xs b
  | other => Pooled xs other

theorem pool (h : Pooled xs item) : Origin xs item := by
  induction item with
  | pair _ _ l r => exact ⟨l (.left h),r (.right h)⟩
  | key k | signature k _ => exact ⟨k,rfl,h⟩
  | data | password => exact h

theorem origin : Learns xs item ↔ Origin xs item := by
  constructor
  · intro h
    induction h with
    | pool h => exact pool h
    | key eq _ ih | sig eq _ ih =>
      obtain ⟨j,same,seen⟩ := ih
      exact ⟨j,Eq.trans eq same,seen⟩
    | pair _ _ l r => exact ⟨l,r⟩
    | left _ ih => exact ih.1
    | right _ ih => exact ih.2
    | sign m _ ih =>
      obtain ⟨j,same,seen⟩ := ih
      exact ⟨j,same,.sign m seen⟩
    | message _ ih =>
      obtain ⟨j,_,seen⟩ := ih
      exact Pooled.readMessage seen
  · induction item with
    | data | password => exact fun h => .pool h
    | pair _ _ l r => exact fun h => .pair (l h.1) (r h.2)
    | key => rintro ⟨j,eq,h⟩; exact .key eq (.pool h)
    | signature => rintro ⟨j,eq,h⟩; exact .sig eq (.pool h)

theorem arbitrary (xs : List (Event p)) (i k : Nat) :
    (∀ msg, Before xs i (.signature k msg)) ↔ Before xs i (.key k) := by
  refine ⟨fun all => ?_,fun h msg => .sign msg h⟩
  obtain ⟨j,same,h⟩ := origin.mp (all [])
  have observed : SharedObserver.Before xs i (.signature j []) := h
  obtain ⟨u,eq,empty⟩ := SharedObserver.signature.mp observed
  refine .key same (.pool (.useKey eq ?_))
  rcases SignerIsolation.signature_iff [] |>.mp empty with leak | ⟨r,_,bad⟩ | ⟨x,_,bad⟩
  · exact .base (.leakKey u leak)
  · have impossible := Protocol.separate_domains r.network r.target r.networkSize
    rw [← bad] at impossible
    contradiction
  · have impossible := ((Privacy.reaches_signing ..).mp x.reached).2.1
    rw [← bad] at impossible
    contradiction

def Protected (xs : List (Event p)) :=
  (∀ i k, ¬ Before xs i (.key k) ∧ ¬ ∀ msg, Before xs i (.signature k msg)) ∧
  ∀ i id, ¬ Before xs i (.password id)

theorem secure : CredentialGuard.Secure allUsers xs ↔ Protected xs := by
  constructor
  · intro clean
    constructor
    · intro i k
      rw [arbitrary,and_self]
      intro found
      obtain ⟨j,_,seen⟩ := origin.mp found
      exact (clean.1 i j rfl).1 seen
    · exact fun i id found => clean.2 i id rfl (origin.mp found)
  · rintro ⟨keys,pws⟩
    exact ⟨fun i k _ => ⟨fun h => (keys i k).1 (.pool h),fun all => (keys i k).2 (fun msg => .pool (all msg))⟩,
      fun i id _ h => pws i id (.pool h)⟩

structure Release (p : Population) (k : Nat) (req : Accepted) (j : Nat)
    (d : BrowserSubmission.Delivery (p.context j)) : Prop where
  aliasKey : Alias p k j
  publicKey : p.verification j = p.verification k
  pair : EdBinding.Key (p.secret j) (p.verification k)
  request : req.val = d.sent.req
  bytes : signed (p.sha k) req.val = signed (p.sha j) d.sent.req
  signatures : ∃ sig, BrowserSubmission.Bound d sig ∧ CredentialBinding.Confirmed derive d.sent sig

theorem available (ok : CredentialBinding.accept derive (events steps) = true)
    (used : Uses (events steps) k) (clear : SharedCheck.Clear steps k req) (i : Nat) :
    Before (events steps) i (.signature k (signed (p.sha k) req.val)) ↔
    ∃ j d, Event.send j (.browser d) ∈ (events steps).take i ∧ Release p k req j d := by
  have safe := secure.mp (CredentialBinding.accept_iff.mp ok).1
  have bound := (CredentialBinding.accept_iff.mp ok).2
  constructor
  · intro observed
    obtain ⟨v,eq,h⟩ := origin.mp observed
    rcases (SharedObserver.shared_request (xs := events steps) (i := i) (k := v)
      (p.sha k) req).mp h with leak|⟨j,same,e,hit,msg⟩
    · exact ((safe.1 i v).1 (.pool leak)).elim
    have aliasKey : Alias p k j :=
      Eq.trans eq (congrArg EdBytes.scalar (show p.secret v = p.secret j from same))
    have member := List.mem_of_mem_take hit
    have ready : Uses (events steps) j := .inl ⟨e,member⟩
    have keys := ((EdBinding.aliases bound used ready).mpr aliasKey).symm
    obtain ⟨d,rfl,signedReq⟩ := clear.browser j e member keys msg.symm
    obtain ⟨sig,bind⟩ := BrowserSubmission.submitted d
    exact ⟨j,d,hit,aliasKey,keys,EdBinding.key.mpr (keys.symm.trans (bound j ready)),signedReq,msg,
      sig,bind,CredentialBinding.confirmed (bound j ready) bind.evidence⟩
  · rintro ⟨j,d,hit,r⟩
    exact .sig r.aliasKey (.pool ((SharedObserver.shared_request (xs := events steps)
      (i := i) (k := j) (p.sha k) req).mpr (.inr ⟨j,rfl,.browser d,hit,r.bytes⟩)))

end SoraSwap.EdObserver
