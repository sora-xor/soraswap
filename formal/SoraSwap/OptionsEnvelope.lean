/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsOracle
import SoraSwap.OptionsClaims
import SoraSwap.NoticeWire

/-!
Include the oracle's original Entry calls in the signer and transaction
history. The factory sees their decoded values at exactly those points
in the user history. Only the asset calls draw on the spending book.
-/
namespace SoraSwap.OptionsEnvelope
open OptionsStream (Frame)
open OptionsPosted (Manager)
open OptionsOracle (Input)
open MultiSigner (Call events invocations)
open SignerTimeline (Population)
open NoticeTrace (steps notices)
open AssetIntent (Ticket)
open AssetPermit (Approval)
open WireList (Capture)
open PrincipalCheckpoint (Checkpoint)
open RequestSigning.Projection (Network)

inductive Event (pop : Population) (n m p : Nat) where
  | observe (e : SignerTimeline.Event pop)
  | reject (x : Call n)
  | commit (x : Call n) (v : Capture)
  | oracle (a : Input m p) (t : Ticket) (x : Call n) (v : Capture)

variable {n m p : Nat} {pop : Population} {env : SourceBatch.Inputs n}
  {book : List (Approval n)} {sc : Ledger.Asset → Nat}
  {s u z : Frame n m p} {chain : UInt16} {net : Network}
  {ins : PrincipalAudit.Inputs pop} {guard : SettlementPrivacy.Policy}
  {start last : Checkpoint n} {xs l r : List (Event pop n m p)}
  {t : Ticket} {x : Call n} {a : Input m p} {v : Capture} {grant : Ticket → Bool}

def raw (xs : List (Event pop n m p)) : List (NoticeTrace.Entry pop n) :=
  xs.map fun
    | .observe e => .observe e
    | .reject x => .invoke x false
    | .commit x _ | .oracle _ _ x _ => .invoke x true

def publish : Input m p → OptionsJourney.Event pop n m p
  | .mark a => .item (.mark a)
  | .publish a => .publish a

def product (xs : List (Event pop n m p)) : List (OptionsJourney.Event pop n m p) :=
  xs.map fun
    | .observe e => .item (.user (.observe e))
    | .reject x => .item (.user (.invoke x false))
    | .commit x _ => .item (.user (.invoke x true))
    | .oracle a _ _ _ => publish a

def captures (xs : List (Event pop n m p)) := xs.filterMap fun
  | .commit _ v | .oracle _ _ _ v => some v
  | _ => none

def payments (xs : List (Event pop n m p)) := xs.filterMap fun
  | .commit _ v => some v
  | _ => none

theorem length (xs : List (Event pop n m p)) : (notices (raw xs)).length = (captures xs).length := by
  induction xs with
  | nil => rfl
  | cons e rest ih =>
    cases e <;> simp [notices,raw,captures] at ih ⊢ <;> exact ih

theorem projected (xs : List (Event pop n m p)) :
    (OptionsJourney.trace (product xs)).Sublist (raw xs) ∧
    events (steps (OptionsJourney.trace (product xs))) = events (steps (raw xs)) ∧
    (payments xs).Sublist (captures xs) := by
  induction xs with
  | nil => exact ⟨.slnil,rfl,.slnil⟩
  | cons e rest ih =>
    obtain ⟨calls,obs,receipts⟩ := ih
    cases e with
    | observe => exact ⟨.cons_cons _ calls,congrArg (List.cons _) obs,receipts⟩
    | reject => exact ⟨.cons_cons _ calls,obs,receipts⟩
    | commit => exact ⟨.cons_cons _ calls,obs,.cons_cons _ receipts⟩
    | oracle a => cases a <;> exact ⟨.cons _ calls,obs,.cons _ receipts⟩

def authorized (env : SourceBatch.Inputs n) (mgr : Manager n m p) (grant : Ticket → Bool) :
    Event pop n m p → Bool
  | .oracle a t x _ =>
    grant t && OptionsOracle.check env.network env.users env.resolve mgr t a &&
    decide (x.inv.entry.role = .entry ∧ x.inv.entry.mutable = true ∧
      x.inv.entry.name = t.signature.root ∧ x.inv.ops = []) &&
    x.tag.any fun (k,q) => decide (k = t.key ∧ q.val = t.request)
  | _ => true

def review (chain : UInt16) (net : Network) (env : SourceBatch.Inputs n)
    (ins : PrincipalAudit.Inputs pop) (guard : SettlementPrivacy.Policy)
    (start : Checkpoint n) (xs : List (Event pop n m p))
    (sc : Ledger.Asset → Nat) (book : List (Approval n)) (s : Frame n m p) (grant : Ticket → Bool) := do
  if xs.all (authorized env s.manager grant) then
    let used ← NoticeWire.review chain net env ins guard start.native.balances start.native.used
      (raw xs) (captures xs)
    let (principal,final) ← OptionsRecorded.review chain net env ins guard start (product xs)
      (payments xs) sc book s
    return ((⟨⟨principal.native.balances,used⟩,principal.tickets⟩ : Checkpoint n),final)
  else none

theorem accepted :
    review chain net env ins guard start xs sc book s grant = some (last,z) ↔
    (∀ e ∈ xs, authorized env s.manager grant e = true) ∧
    NoticeWire.Passed chain net env ins guard start.native.balances start.native.used last.native.used
      (raw xs) (captures xs) ∧
    ∃ principal, OptionsRecorded.review chain net env ins guard start (product xs)
      (payments xs) sc book s = some (principal,z) ∧
      principal.native.balances = last.native.balances ∧ principal.tickets = last.tickets := by
  unfold review
  split
  · rename_i ok
    have allowed := List.all_eq_true.mp ok
    constructor
    · intro pass
      obtain ⟨used,wire,rest⟩ := Option.bind_eq_some_iff.mp pass
      obtain ⟨⟨principal,final⟩,asset,result⟩ := Option.bind_eq_some_iff.mp rest
      cases result
      exact ⟨allowed,NoticeWire.accepted.mp wire,principal,asset,rfl,rfl⟩
    · rintro ⟨_,wire,principal,asset,same,tickets⟩
      exact Option.bind_eq_some_iff.mpr ⟨_,NoticeWire.accepted.mpr wire,
        Option.bind_eq_some_iff.mpr ⟨_,asset,by simp [same,tickets]⟩⟩
  · rename_i no
    exact ⟨fun h => (nomatch h),fun h => (no (List.all_eq_true.mpr h.1)).elim⟩

theorem oracleSlot (loc : xs = l ++ .oracle a t x v :: r) :
    raw xs = raw l ++ .invoke x true :: raw r ∧
    (captures xs)[(notices (raw l)).length]? = some v ∧
    product xs = product l ++ publish a :: product r := by
  refine ⟨by simp [loc,raw],?_,by simp [loc,product]⟩
  rw [length,show captures xs = captures l ++ v :: captures r by simp [loc,captures],
    List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem caller (pass : review chain net env ins guard start xs sc book s grant = some (last,z))
    (codec : ∀ k, pop.fields k = BodyCodec.decode)
    (loc : xs = l ++ .oracle a t x v :: r) :
    grant t = true ∧ OptionsOracle.Valid env.network env.users env.resolve s.manager t a ∧
    x.inv.entry.role = .entry ∧ x.inv.entry.mutable = true ∧
    x.inv.entry.name = t.signature.root ∧ x.inv.ops = [] ∧
    ∃ q, x.tag = some (t.key,q) ∧ q.val = t.request ∧
      NoticeWire.Delivery pop ins guard start.native.used last.native.used (raw xs) (raw l) (raw r)
        (captures xs) (MultiSigner.ledger start.native.balances (steps (raw l))) t.key q v := by
  obtain ⟨all,wire,_⟩ := accepted.mp pass
  have one := all (.oracle a t x v) (by rw [loc]; simp)
  simp only [authorized,Bool.and_eq_true,OptionsOracle.checked,decide_eq_true_eq,
    Option.any_eq_true,Prod.exists] at one
  obtain ⟨⟨⟨permission,valid⟩,role,active,name,empty⟩,k,q,tag,key,req⟩ := one
  subst k
  obtain ⟨place,found,_⟩ := oracleSlot loc
  obtain ⟨out,run,delivered⟩ := NoticeWire.delivered wire codec place tag found
  rw [empty,Ledger.run,Option.some.injEq] at run
  subst out
  exact ⟨permission,valid,role,active,name,empty,q,tag,req,delivered⟩

theorem userSlot (loc : xs = l ++ .commit x v :: r) :
    raw xs = raw l ++ .invoke x true :: raw r ∧
    (captures xs)[(notices (raw l)).length]? = some v ∧
    (payments xs)[(payments l).length]? = some v := by
  refine ⟨by simp [loc,raw],?_,?_⟩
  · rw [length,show captures xs = captures l ++ v :: captures r by simp [loc,captures],
      List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  · rw [show payments xs = payments l ++ v :: payments r by simp [loc,payments],
      List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl

theorem mapped {entries : List AssetAccess.Entry}
    (all : AssetTrace.Mapped entries (invocations (steps (raw xs)))) :
    AssetTrace.Mapped entries (invocations (steps (OptionsJourney.trace (product xs)))) := by
  have sub := (projected xs).1
  intro i hit
  apply all i
  exact (List.Sublist.filterMap _ (List.Sublist.map _ sub)).subset hit

end SoraSwap.OptionsEnvelope
