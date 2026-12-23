/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Series

/-!
Check all batches together. Compare the native account in addition to
the verification key, so account equality alone suffices for refusing
both forms of reuse. The evidence covers the supplied chronological
history, including its cross-receipt boundaries.
-/
namespace SoraSwap.NativeC10Fresh
open Iroha (AccountId AssetKey)
open NativeC10Consent (Users)
open NativeScale (Layout)
open NativeProgram (Store)
open NativeOwnerRules (Encoding)
open NativeC10Batch (Paid)
open NativeOwnerRules (owner)
open MultiSigner (Step events)
open SignerTimeline (Population)
open PostedHistory (Batch posted)
open CanonicalRequest (signed)
open NativePosting (Tagged)
open NativeWallet (paid)

variable {n : Nat} {chain : UInt16} {p : Population} {enc : Encoding}
  {m : Layout n} {users : Users} {s : Ledger.State n} {w u v : Store}
  {steps head tail : List (Step p n)} {ts left right : List Tagged}
  {b : Batch n} {bs first rest : List (Batch n)}
open NativeC10Series (Series replayed)
open CanonicalRequest (Request)
open SigningBoundary (Seed)
open SigningFiles (Bytes)

abbrev Accounts := Nat → AccountId
abbrev Hashes := Nat → Bytes → Bytes

def accounts (enc : Encoding) (keys : Nat → Seed) : Accounts := fun id => owner enc (keys id)

def request (who : Accounts) (b : Batch n) :=
  b.tag.map fun (id,q) => (who id,q)

def message (who : Accounts) (sha : Hashes) (b : Batch n) :=
  b.tag.map fun (id,q) => (who id,signed (sha id) q)

def fresh (who : Accounts) (sha : Hashes) (bs : List (Batch n)) :=
  decide (bs.map (request who)).Nodup && decide (bs.map (message who sha)).Nodup

def verify (enc : Encoding) (s : Ledger.State n) (steps : List (Step p n)) :=
  SharedCheck.accepted s steps &&
  fresh (accounts enc p.verification) p.sha (posted s steps)

variable {who : Accounts} {sha : Hashes} {c : Batch n} {middle : List (Batch n)}
  {j k : Nat} {q y : Request}

theorem distinct {α : Type} {f : Batch n → α} (unique : (bs.map f).Nodup)
    (order : bs = first ++ b :: (middle ++ c :: rest)) : f b ≠ f c := by
  subst bs
  rw [List.map_append,List.map_cons] at unique
  have no := (List.nodup_cons.mp ((List.sublist_append_right _ _).nodup unique)).1
  intro eq
  exact no (List.mem_map.mpr ⟨c,by simp,eq.symm⟩)

theorem different (ok : fresh who sha bs = true)
    (order : bs = first ++ b :: (middle ++ c :: rest))
    (one : b.tag = some (j,q)) (two : c.tag = some (k,y)) (same : who j = who k) :
    q ≠ y ∧ signed (sha j) q ≠ signed (sha k) y := by
  simp only [fresh,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨fun eq => distinct ok.1 order (by simp [request,one,two,same,eq]),
    fun eq => distinct ok.2 order (by simp [message,one,two,same,eq])⟩

theorem join : fresh who sha (first ++ rest) = true ↔
    fresh who sha first = true ∧ fresh who sha rest = true ∧
    ∀ x ∈ first, ∀ y ∈ rest, request who x ≠ request who y ∧ message who sha x ≠ message who sha y := by
  simp only [fresh,Bool.and_eq_true,decide_eq_true_eq,List.map_append,List.pairwise_append,
    List.Nodup,List.mem_map]
  constructor
  · rintro ⟨⟨a,b,r⟩,⟨c,d,m⟩⟩
    exact ⟨⟨a,c⟩,⟨b,d⟩,fun x hx y hy =>
      ⟨r _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩,m _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩⟩⟩
  · rintro ⟨⟨a,c⟩,⟨b,d⟩,test⟩
    refine ⟨⟨a,b,?_⟩,⟨c,d,?_⟩⟩
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact (test x hx y hy).1
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact (test x hx y hy).2

theorem secured (runs : Series chain p enc m users s w v steps ts bs)
    (pass : verify enc s steps = true) :
    EdHistory.Report s steps ∧
    (∀ j item, CredentialGuard.Contains p CredentialGuard.allUsers item →
      ¬ SharedObserver.Before (events steps) j item) ∧
    fresh (accounts enc p.verification) p.sha bs = true := by
  have h := replayed runs
  obtain ⟨shared,noReuse⟩ := Bool.and_eq_true_iff.mp pass
  rw [h.order] at noReuse
  have bound := CredentialBinding.coherent h.credentials
  exact ⟨EdHistory.report (SharedSeries.protected_history bound shared h.signedBy) h.credentials,
    (NativeC10User.security h.credentials).2,noReuse⟩

/-- Even when a single call legitimately pays twice, two different
posted batches charging the same protected account must carry distinct
requests and distinct signed HTTP messages. They may use different keys. -/
theorem noDoubleCharge (runs : Series chain p enc m users s w v steps ts bs)
    (pass : verify enc s steps = true)
    (order : bs = first ++ b :: (middle ++ c :: rest))
    {x y : Ledger.Op n} (inB : x ∈ b.ops) (inC : y ∈ c.ops)
    {key other : AssetKey} (positive : 0 < paid key (m.event x))
    (again : 0 < paid other (m.event y))
    (guard : users key.account = true) (same : key.account = other.account) :
    ∃ j k a z, Paid chain p steps b j a ∧ Paid chain p steps c k z ∧
      key.account = owner enc (p.verification j) ∧ other.account = owner enc (p.verification k) ∧
      a.val ≠ z.val ∧ signed (p.sha j) a.val ≠ signed (p.sha k) z.val := by
  have all := (replayed runs).witness
  obtain ⟨j,a,one,left⟩ := all b (by rw [order]; simp)
  obtain ⟨k,z,two,right⟩ := all c (by rw [order]; simp)
  have first := left x inB key positive guard
  have second := right y inC other again (by rwa [← same])
  have matchAccount : accounts enc p.verification j = accounts enc p.verification k :=
    first.symm.trans (same.trans second)
  exact ⟨j,k,a,z,one,two,first,second,different (secured runs pass).2.2 order
    one.tag two.tag matchAccount⟩

end SoraSwap.NativeC10Fresh
