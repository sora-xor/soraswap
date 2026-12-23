/- SPDX-License-Identifier: Apache-2.0 -/
import NativeWalletSelection
import SoraSwap.StatementOutput

/-!
An issued ticket names a protected balance, including the scope. The
snapshot identifier is an opaque local handle assigned to one immutable
audit. It permits a reader to name that audit without signing secret
input, an amount, or a digest of a low-entropy statement.
-/
namespace SoraSwap.NativeStatementTicket
open NativeWalletSelection (Target)
open StatementMessage (Claim encode)
open StatementAuthority (Attempt Authorized)
open StatementPermit (Grant run)
open StateRoot (Word Bytes)
open Iroha (Scope AssetKey)

structure Base where
  network : Bytes
  chain : UInt16
  opening : Word
  audience : Word
  snapshot : Word
  deriving DecidableEq

structure Ticket where
  target : Target
  channel : Word
  nonce : Word
  issued : Nat
  expires : Nat

def scope : Scope → Option Nat
  | .global => none
  | .dataspace d => some d.id

def describe (b : Base) (t : Ticket) : Claim where
  network := b.network
  chain := b.chain.toNat
  opening := b.opening
  audience := b.audience
  channel := t.channel
  nonce := t.nonce
  issued := t.issued
  expires := t.expires
  account := t.target.balance.account.id
  definition := t.target.balance.definition.id
  scope := scope t.target.balance.scope
  publicKey := t.target.publicKey
  snapshot := b.snapshot

def balance (c : Claim) : AssetKey :=
  ⟨⟨c.account⟩,⟨c.definition⟩,match c.scope with
    | none => .global
    | some id => .dataspace ⟨id⟩⟩

def target (c : Claim) : Target := ⟨balance c,c.publicKey⟩

theorem recover (b : Base) (t : Ticket) : target (describe b t) = t.target := by
  rcases t with ⟨⟨⟨a,d,s⟩,pk⟩,rest⟩
  cases s <;> rfl

variable {b c : Base} {t u : Ticket} {book : List Ticket} {used : List Word}
  {l tail rs : List Attempt} {r q : Attempt}

theorem same (eq : describe b t = describe c u) : b = c ∧ t = u := by
  have who : t.target = u.target := by rw [← recover b t,eq,recover]
  cases b
  cases c
  cases t
  cases u
  simp only [describe,Claim.mk.injEq,UInt16.toNat_inj] at eq
  simp only [Base.mk.injEq,Ticket.mk.injEq]
  obtain ⟨net,chain,root,audience,channel,nonce,issued,expires,_,_,_,_,snapshot⟩ := eq
  exact ⟨⟨net,chain,root,audience,snapshot⟩,who,channel,nonce,issued,expires⟩

theorem injective (eq : encode (describe b t) = encode (describe c u)) : b = c ∧ t = u :=
  same (StatementMessage.encode_inj eq)

def spent (b : Base) (book : List Ticket) (used : List Word) (rs : List Attempt) :=
  (run (describe b) book used rs).used

def Approved (b : Base) (book : List Ticket) (used : List Word)
    (l : List Attempt) (r : Attempt) (t : Ticket) :=
  Grant (describe b) book (spent b book used l) r t

theorem consumed (split : rs = l ++ r :: tail) (ok : Approved b book used l r t) :
    t.nonce ∈ spent b book used rs := by
  have eq : t.nonce = r.request.nonce := ok.authorized.nonce
  rw [eq]
  exact StatementPermit.consumed split ((StatementPermit.granted split).mpr ok)

theorem uniqueness (one : Approved b book used l r t) (two : Approved b book used l r u) :
    t = u :=
  two.only one.member one.authorized.nonce

/-- Every field of the challenge is covered. As in the transaction
    proofs, acceptance of one signature on distinct messages under a
    derived key would require a reduced-challenge collision. -/
theorem reuse {sk : SigningBoundary.Seed} (one : Authorized (describe b t) r)
    (two : Authorized (describe c u) q) (binding : EdPublic.Conforms sk t.target.publicKey)
    (key : u.target.publicKey = t.target.publicKey) (sig : q.request.signature = r.request.signature) :
    (b = c ∧ t = u) ∨ SignatureReuse.Collision t.target.publicKey
      (encode (describe b t)) (encode (describe c u)) r.request.signature :=
  (StatementAuthority.substitution one two binding key sig).imp_left same

end SoraSwap.NativeStatementTicket
