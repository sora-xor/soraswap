/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PurposeRelease

/-! Value observations only. Relate servers with different private
evidence and books via their release decisions and authorized totals.
Replay exclusion survives arbitrary intervening atomic updates. -/
namespace SoraSwap.PurposePrivacy
open StateRoot (Word Bytes)
open KeyedWorld (World)
open SignerTimeline (Population)
open PurposeContract (Data Verified review)
open PurposeReader (Ticket current)
open PurposeRelease (Server select describe serve atomic journal)
open StatementAuthority (Attempt)
open StatementCommit (Store commit)
open QuantityCoverage (Authority)
open SignerAudit (inputs)
open MultiSigner (events Step)
open CredentialGuard (Secure allUsers)
open EventPrivacy (Amounts amounts)

variable {n m : Nat} {pop p : Population}

def decision (c : Data pop n) (server : Server n) (used : List Word) (r : Attempt) :=
  (select c server used r).filter fun x => current server.directory c.r.keys c.d x && review c

def total (c : Data pop n) (x : Ticket n) := amounts x.asset x.wallet (journal c)

variable {c : Data pop n} {server : Server n} {r : Attempt} {used : List Word}
  {auth : Authority} {entries : List AssetAccess.Entry} {u v : World} {actual : List Bytes}

theorem observe (ok : review c = true → Verified c auth entries u v actual) :
    (serve c server used r).2 = (decision c server used r).map (total c) := by
  simp only [serve,PurposeRelease.output,decision]
  cases select c server used r with
  | none => rfl
  | some x =>
    simp only [Option.bind_some,Option.filter]
    split
    · rename_i yes
      have pass := ok (Bool.and_eq_true_iff.mp yes).2
      exact EventPrivacy.exact pass.original.quantities.events
    · rfl

theorem privateView {other : Data p m} {alt : Server m} {spent : List Word} {req : Attempt}
    {a : Authority} {es : List AssetAccess.Entry} {s t : World} {raw : List Bytes}
    (left : review c = true → Verified c auth entries u v actual)
    (right : review other = true → Verified other a es s t raw)
    (same : (decision c server used r).isSome = (decision other alt spent req).isSome)
    (visible : ∀ x y, decision c server used r = some x → decision other alt spent req = some y →
      total c x = total other y) :
    (serve c server used r).2 = (serve other alt spent req).2 := by
  rw [observe left,observe right]
  cases h : decision c server used r <;> cases k : decision other alt spent req <;>
    rw [h,k] at same <;> try contradiction
  · rfl
  · exact congrArg some (visible _ _ h k)

/-- Changing only secrets and their derivation will not change either
the consumed set or the response if the public audit inputs and the
two security predicates agree. -/
def history (c : Data pop n) (d : CredentialBinding.Derive) (ys : List (Step p n)) : Data p n :=
  ⟨c.pin,c.users,c.r,c.d,d,c.s,ys,c.allow,c.rules,c.e,c.directory,c.hosts⟩

theorem independent {d : CredentialBinding.Derive} {ys : List (Step p n)}
    (hashes : pop.sha = p.sha) (fields : pop.fields = p.fields)
    (observed : inputs c.xs = inputs ys)
    (secure : Secure allUsers (events c.xs) ↔ Secure allUsers (events ys))
    (pairs : CredentialBinding.Bound c.derive (events c.xs) ↔ CredentialBinding.Bound d (events ys)) :
    serve c server used r = serve (history c d ys) server used r := by
  simp only [serve,select,describe,history,PurposeRelease.output,review,PurposeCoverage.review,
    QuantityCoverage.review,EventPrivacy.independent hashes fields observed secure pairs,observed]
  rfl

/-- Any number of other reservations, under changing server policies
and wallet sets. -/
inductive Later : Store → Store → Prop
  | start (s) : Later s s
  | next {s t} {size : Nat} {population : Population} (data : Data population size)
      (book : Server size) (req : Attempt) (past : Later s t) :
      Later s (atomic data book t req).1

theorem preserved {s t : Store} {w : Word} (later : Later s t) (spent : s w = true) :
    t w = true := by
  induction later with
  | start => exact spent
  | next _ _ _ _ ih => exact StatementCommit.retained ih

theorem once {s t : Store} {q : Amounts} (other : Data p m) (alt : Server m) (req : Attempt)
    (same : req.request.nonce = r.request.nonce)
    (win : (atomic c server s r).2 = some q)
    (later : Later (atomic c server s r).1 t) :
    atomic other alt t req = (t,none) := by
  obtain ⟨_,issued,_⟩ := Option.bind_eq_some_iff.mp win
  have spent : (atomic c server s r).1 r.request.nonce = true := by
    simp only [atomic,(StatementCommit.installed issued).2.1]
    simp [StatementCommit.insert]
  have blocked : t req.request.nonce = true := same.symm ▸ preserved later spent
  unfold atomic
  rw [StatementCommit.blocked blocked]
  rfl

end SoraSwap.PurposePrivacy
