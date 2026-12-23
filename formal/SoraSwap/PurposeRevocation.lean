/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PurposePrivacy
import SoraSwap.PurposeTickets

/-! Invalidate outstanding grants before rotation, loss of scope, or
wallet reassignment. Supply every outstanding book with its original
wallet registry. Persist the resulting nonce store atomically across
future books. A read already released cannot be retracted. -/
namespace SoraSwap.PurposeRevocation
open StateRoot (Bytes Word)
open SignerTimeline (Population)
open StatementAuthority (Attempt)
open StatementCommit (Store commit)
open PurposeReader (Ticket)
open PurposeContract (Data)
open PurposeRelease (Server atomic describe)
open KeyedAssets (Registry)

inductive Target where
  | account (id : Nat)
  | key (publicKey : SigningBoundary.Seed)
  | wallet (physical : Bytes)

variable {n m : Nat} {pop : Population}

def affected (keys : Registry n) (x : Ticket n) : Target → Bool
  | .account a => decide (x.reader.account = a)
  | .key k => decide (x.reader.key = k)
  | .wallet id => decide (keys.wallet x.asset x.wallet = id)

def revoke (keys : Registry n) (book : List (Ticket n)) (target : Target) (s : Store) : Store :=
  fun w => s w || book.any fun x => decide (x.nonce = w) && affected keys x target

variable {keys : Registry n} {book : List (Ticket n)} {target : Target} {x : Ticket n}
  {s t : Store} {w : Word} {c : Data pop m} {server : Server m} {r : Attempt}

theorem exact (keys : Registry n) (book : List (Ticket n)) (target : Target) (s : Store) (w : Word) :
    revoke keys book target s w = true ↔
      s w = true ∨ ∃ x ∈ book, x.nonce = w ∧ affected keys x target = true := by
  simp only [revoke,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]

def Extends (s t : Store) := ∀ w, s w = true → t w = true

theorem compose {u : Store} (first : Extends s t) (second : Extends t u) : Extends s u :=
  fun w h => second w (first w h)

theorem reads (c : Data pop m) (server : Server m) (s : Store) (r : Attempt) :
    Extends s (atomic c server s r).1 :=
  fun _ h => StatementCommit.retained h

theorem rotations (keys : Registry n) (book : List (Ticket n)) (target : Target) (s : Store) :
    Extends s (revoke keys book target s) :=
  fun w h => (exact keys book target s w).mpr (.inl h)

/-- This includes a later server using a new book or a restored old
controller. The signature need not have been submitted before retirement. -/
theorem denied (present : x ∈ book) (matchTarget : affected keys x target = true)
    (later : Extends (revoke keys book target s) t)
    (nonce : r.request.nonce = x.nonce) : atomic c server t r = (t,none) := by
  have spent : t r.request.nonce = true := later _ ((exact _ _ _ _ _).mpr
    (.inr ⟨x,present,nonce.symm,matchTarget⟩))
  unfold atomic
  rw [StatementCommit.blocked spent]
  rfl

theorem once {q : EventPrivacy.Amounts} {p : Population} {d : Data p n} {alt : Server n}
    {req : Attempt} (win : (atomic c server s r).2 = some q)
    (later : Extends (atomic c server s r).1 t)
    (same : req.request.nonce = r.request.nonce) : atomic d alt t req = (t,none) := by
  obtain ⟨_,issued,_⟩ := Option.bind_eq_some_iff.mp win
  have spent : t req.request.nonce = true := by
    rw [same]
    apply later
    simp only [atomic,(StatementCommit.installed issued).2.1]
    simp [StatementCommit.insert]
  unfold atomic
  rw [StatementCommit.blocked spent]
  rfl

/-- A different book may contain the same nonce. Preserve a legitimate
reader's result when its nonce is outside the target set. -/
theorem unaffected
    (separate : ∀ y ∈ book, y.nonce = r.request.nonce → affected keys y target = false) :
    (atomic c server (revoke keys book target s) r).2 = (atomic c server s r).2 := by
  have unchanged : revoke keys book target s r.request.nonce = s r.request.nonce := by
    apply Bool.eq_iff_iff.mpr
    rw [exact]
    constructor
    · rintro (hit | ⟨y,mem,same,yes⟩)
      · exact hit
      rw [separate y mem same] at yes
      contradiction
    exact Or.inl
  simp only [atomic,commit,unchanged]
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

theorem registered {used : List Word} {y : Ticket m}
    (grant : StatementPermit.Grant (describe c server) server.book used r y)
    (other : affected c.r.keys y target = false) :
    (atomic c server (revoke c.r.keys server.book target s) r).2 = (atomic c server s r).2 := by
  apply unaffected
  intro z mem same
  rw [grant.only mem same]
  exact other

open PurposeTickets (ticket word publicKey wallet)

theorem fixtures :
    let block := revoke PurposeTickets.keys [ticket]
    let empty := StatementCommit.restore []
    block (.account 513) empty (word 4) = true ∧
    block (.key publicKey) empty (word 4) = true ∧
    block (.wallet wallet) empty (word 4) = true ∧
    block (.account 514) empty (word 4) = false ∧
    block (.key publicKey) empty (word 5) = false := by decide +kernel

end SoraSwap.PurposeRevocation
