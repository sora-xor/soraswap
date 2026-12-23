/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AuctionDispatch
import SoraSwap.AuctionPersist

/-! Apply the projected close to the projected store, recover the actual
    settlement record from its archive and account for every remaining order. -/
namespace SoraSwap.AuctionCommit
open AuctionSettlement (Epoch Slot)
open AuctionBook.Projection (Config Book slots)
open AuctionClose (Pool History held pending liveCount)
open AuctionClose.Projection (Action Grid compute)
open AuctionErrors.Projection (Cause)
open AuctionGrid (Image snapshot)
open AuctionScan (Table Indexed)
open AuctionPersist (Store commit commitAll Closure closedField readArchive)
open AuctionDispatch (Executes)

def apply (s : Store) (id : Int) : Except Cause Action → Option (Store × Bool)
  | .error _ => some (s,false)
  | .ok ⟨none,disable⟩ => some (s,disable)
  | .ok ⟨some (e,now),disable⟩ =>
    (AuctionPersist.run id e now).map fun ws =>
      (AuctionPersist.applyWrites s ws,disable)

theorem no_write (s : Store) (id : Int) (out : Except Cause Action)
    (h : ∀ a, out = .ok a → a.write = none) :
    (apply s id out).map Prod.fst = some s := by
  cases out with
  | error => rfl
  | ok a =>
    obtain ⟨w,d⟩ := a
    cases h ⟨w,d⟩ rfl
    rfl

variable {n : Nat} {p : Pool n} {c : Config} {b : Book n} {t : Table}
  {origin locked : Ledger.State n} {absent : Nat → Bool} {missing : AuctionCrossing.Missing}
  {native : Bool} {now : Nat} {out : Except Cause Action}

theorem positive (history : AuctionBook.Reachable p c origin b locked) : 0 < (c.epoch : Int) := by
  induction history with
  | openEpoch h =>
    unfold AuctionBook.Projection.configure at h
    split at h
    · rename_i ok
      have lt := ok.2.2.2.1
      omega
    contradiction
  | place _ _ ih | revoke _ _ ih => exact ih

theorem posts (history : AuctionBook.Reachable p c origin b locked)
    (indexed : Indexed t c b []) (due : c.deadline ≤ now)
    (run : Executes (snapshot t c b absent missing) c.grid b.active native 1 c.deadline now
      true true out) (s : Store) :
    apply s c.epoch out = some (commit s c.epoch (compute c.grid (slots b)) now,native) := by
  rw [(AuctionDispatch.written history indexed due _).mp run]
  simp only [apply, AuctionPersist.ordered, Option.map]
  rfl

theorem stored (history : AuctionBook.Reachable p c origin b locked)
    (indexed : Indexed t c b []) (due : c.deadline ≤ now)
    (run : Executes (snapshot t c b absent missing) c.grid b.active native 1 c.deadline now
      true true out) {s after : Store} {disable : Bool}
    (post : apply s c.epoch out = some (after,disable))
    (xs : List Closure) (fresh : ∀ x ∈ xs, x.id ≠ c.epoch) :
    let e := compute c.grid (slots b)
    disable = native ∧
    (∀ f, after (.current f) = some (closedField e now f)) ∧
    readArchive (commitAll after xs) c.epoch e.baseScale e.quoteScale = some e := by
  rw [posts history indexed due run] at post
  cases post
  refine ⟨rfl,fun f => AuctionPersist.current _ _ _ _ f,?_⟩
  rw [AuctionPersist.retained _ _ _ _ (positive history) xs fresh]
  have status := (AuctionClose.optimal (xs := slots b) (AuctionBook.safe history).grid).1
  rw [← status]

theorem settlement (history : AuctionBook.Reachable p c origin b locked)
    (indexed : Indexed t c b []) (due : c.deadline ≤ now)
    (run : Executes (snapshot t c b absent missing) c.grid b.active native 1 c.deadline now
      true true out) {s after : Store} {disable : Bool}
    (post : apply s c.epoch out = some (after,disable))
    {xs : List Closure} (fresh : ∀ x ∈ xs, x.id ≠ c.epoch) {e : Epoch}
    (read : readArchive (commitAll after xs) c.epoch (compute c.grid (slots b)).baseScale
      (compute c.grid (slots b)).quoteScale = some e)
    {final : Ledger.State n} {ys : List Slot} {k : Nat}
    (payments : History p e locked (slots b) final ys k) :
    held p e (origin.balance p.base p.vault) (origin.balance p.quote p.vault) final (pending e [] ys) ∧
    liveCount ys + k = b.active ∧ ys.length ≤ 64 ∧
    (k = b.active → final.balance p.base p.vault = origin.balance p.base p.vault ∧
      final.balance p.quote p.vault = origin.balance p.quote p.vault ∧ ∀ a ∈ ys, a.status ≠ 1) := by
  rw [(stored history indexed due run post xs fresh).2.2] at read
  cases read
  have closed : AuctionClose.Projection.close c.grid (slots b) native 1 c.deadline now =
      some ⟨some (compute c.grid (slots b),now),native⟩ := by
    simp [AuctionClose.Projection.close, Nat.not_lt.mpr due]
  obtain ⟨reserve,count,bound⟩ := AuctionBook.settled history closed payments
  refine ⟨reserve,count,bound,?_⟩
  rintro rfl
  exact AuctionBook.finished history closed payments

end SoraSwap.AuctionCommit
