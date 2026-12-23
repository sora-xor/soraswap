/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeStorageAudit
import SoraSwap.BridgeCheckpoint

/-! Compare the decoded opening, the two staged records and the book for
the selected occurrence. ConsumedInbound is keyed only by message. -/
namespace SoraSwap.BridgeStorageEffect
open BridgeStorageWire (Scope address reserve consumed reads source)
open BridgeStorageReads (data)
open BridgeStorageTerms (scope required localRoute zero)
open BridgeStorageDelta (Patch Verified)
open BridgeStorageAudit (Evidence)
open BridgeRetirement (Permit Item Book Trace Retired total)
open BridgePosted (Manager)
open AssetInstruction (Resolution)
open StatePoint (Store Proof read)
open CodeC10Cells (actual)
open CodeC10GuestCalls (Invocation)
open StateCell (Codec)
open BridgeClaims (units)

variable {n : Nat} {m : Manager n} {r : Resolution n} {p : Permit n} {x : Item n}
  {s u : Book n} {ps : List (Permit n)} {xs : List (Item n)} {xor : Ledger.Asset}
  {i : Nat} {c : Codec} {coin : String} {db : Store} {proofs : List Proof}
  {j : Invocation} {patch : Patch}

def balance (s : Book n) (ps : List (Permit n)) (i : Nat) (p : Permit n) :=
  s.cash.locked p.key - total (ps.take i) p.key

def Effect (g : Scope) (p : Permit n) (a b : Book n) (db : Store) (patch : Patch) :=
  let old := read db
  let next := patch.stage old
  address g reserve = some patch.lockPath ∧ address g consumed = some patch.messagePath ∧
  StateCell.decode g.codec reserve.slot (old patch.lockPath) =
    some (some (.quantity (a.cash.locked p.key))) ∧
  zero (StateCell.decode g.codec consumed.slot (old patch.messagePath)) ∧
  a.cash.consumed p.message = false ∧ b.cash.consumed p.message = true ∧
  b.cash.locked p.key + units p.payout = a.cash.locked p.key ∧
  StateCell.decode g.codec reserve.slot (next patch.lockPath) =
    some (some (.quantity (b.cash.locked p.key))) ∧
  StateCell.decode g.codec consumed.slot (next patch.messagePath) = some (some (.integer 1)) ∧
  ∀ k, k ≠ patch.lockPath → k ≠ patch.messagePath → next k = old k

theorem atLock {g : Scope} {k} (h : address g reserve = some k) :
    data g (actual db) 1216 = StateCell.decode g.codec reserve.slot (read db k) := by
  simp only [data,show 1216 ∈ reads by decide,guard,ite_true,pure,bind,Option.bind_some,
    show source 1216 = some reserve from rfl,h,actual]

theorem atMessage {g : Scope} {k} {old : StateJournal.Image} (h : address g consumed = some k) :
    data g (fun x => some (old x)) 1710 = StateCell.decode g.codec consumed.slot (old k) := by
  simp only [data,show 1710 ∈ reads by decide,guard,ite_true,pure,bind,Option.bind_some,
    show source 1710 = some consumed from rfl,h]

theorem indexed {a b : Book n} (wherePaid : BridgeCheckpoint.Position m.registry xor s ps xs i p x a b)
    (ok : Evidence c m r p coin (balance s ps i p) db proofs j patch) :
    Effect (scope c m p coin) p a b db patch := by
  have step := wherePaid.one
  obtain ⟨opened,debit⟩ := wherePaid.funds
  obtain ⟨_,_,typed,_,_,_,_,_,_,_,_,_,_,_,_,_,delta⟩ := ok
  obtain ⟨path,flag⟩ := delta.paths
  obtain ⟨_,_,_,fresh,qty⟩ := localRoute typed
  obtain ⟨next,used⟩ := BridgeStorageDelta.closing delta (read db)
  change a.cash.locked p.key = balance s ps i p at opened
  rw [← opened] at qty next
  rw [show a.cash.locked p.key - units p.payout = b.cash.locked p.key by omega] at next
  refine ⟨path,flag,?_,?_,step.messageFresh,(step.used _).mpr (.inl rfl),debit,
    next,used,(BridgeStorageDelta.overlay delta (read db)).2.2⟩
  · exact (atLock path).symm.trans qty
  · rw [← atMessage flag]
    exact fresh

theorem agrees (h : Trace m.registry xor s ps xs u) (atPair : (ps.zip xs)[i]? = some (p,x))
    (ok : Evidence c m r p coin (balance s ps i p) db proofs j patch) :
    ∃ a b, Retired m.registry xor a b p x ∧ Effect (scope c m p coin) p a b db patch := by
  obtain ⟨a,b,pos⟩ := BridgeCheckpoint.locate h atPair
  exact ⟨a,b,pos.one,indexed pos ok⟩

theorem sameKey {key} {other : Permit n} {asset : String} (same : other.message = p.message)
    (path : address (scope c m p coin) consumed = some key) : address (scope c m other asset) consumed = some key := by
  simp only [address,BridgeStorageWire.relative,consumed,BridgeStorageWire.Field.index,
      scope,same] at path ⊢
  exact path

/-- Even with another route, amount, or resolution, the same message at
the same contract cannot pass the opening check on this overlay. -/
theorem noReplay {a b : Book n} (effect : Effect (scope c m p coin) p a b db patch)
    (other : Permit n) (amount : Nat) (asset : String) (directory : Resolution n)
    (same : other.message = p.message) :
    ¬ required m directory other asset amount
      (data (scope c m other asset) (fun k => some (patch.stage (read db) k))) := by
  intro again
  obtain ⟨_,path,_,_,_,_,_,_,used,_⟩ := effect
  have fresh := (localRoute again).2.2.2.1
  rw [atMessage (sameKey (asset := asset) same path)] at fresh
  change StateCell.decode c consumed.slot (patch.stage (read db) patch.messagePath) =
    some (some (.integer 1)) at used
  change zero (StateCell.decode c consumed.slot (patch.stage (read db) patch.messagePath)) at fresh
  simp [zero,used] at fresh

/-- A later opening may have unrelated updates. Only the consumed
record must still agree with the first posting. -/
theorem later {a b : Book n} (effect : Effect (scope c m p coin) p a b db patch)
    {other : Permit n} {amount : Nat} {asset : String} {laterDb : Store} {next : Invocation}
    {laterProofs : List Proof} {posted : BridgeStorageDelta.Patch}
    (same : other.message = p.message)
    (retained : read laterDb patch.messagePath = patch.stage (read db) patch.messagePath)
    (trust : CodeC10Cells.Trust laterDb laterProofs)
    (schedule : ∃ ws, BridgeStorageTrace.capture next = some ws ∧
      ws.map BridgeStorageTrace.Window.site = BridgeStoragePlan.suffix 1616) :
    BridgeStorageAudit.review c m r other asset amount (StatePoint.commitment laterDb)
      laterProofs next ≠ some posted := by
  intro again
  have typed := (BridgeStorageAudit.checked trust schedule again).2.2.1
  have fresh := (localRoute typed).2.2.2.1
  obtain ⟨_,path,_,_,_,_,_,_,used,_⟩ := effect
  unfold actual at fresh
  rw [atMessage (sameKey (asset := asset) same path),retained] at fresh
  change zero (StateCell.decode c consumed.slot (patch.stage (read db) patch.messagePath)) at fresh
  change StateCell.decode c consumed.slot (patch.stage (read db) patch.messagePath) =
    some (some (.integer 1)) at used
  simp [zero,used] at fresh

end SoraSwap.BridgeStorageEffect
