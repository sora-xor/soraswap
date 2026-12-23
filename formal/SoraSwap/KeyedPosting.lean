/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.KeyedRows
import SoraSwap.KeyedBridge

/-! The smaller receipt lane asks for exactly the two posted originals.
It authenticates only their values, unlike a complete table replay. -/
namespace SoraSwap.KeyedPosting
open KeyedWorld (Position World rows)
open KeyedReceipt (Cut)
open KeyedRows (Bundle)
open KeyedImage (storage encode)
open BridgeStorageDelta (Patch record marker)
open StateRoot (Bytes)

def cell (k v : Bytes) : Position × Option Bytes :=
  ((encode storage (k,v)).pos,some (storage.value v))

def pair (q : Patch) :=
  let lock := cell q.lockPath (record q.remaining)
  let mark := cell q.messagePath marker
  if lock.1.before mark.1 then [lock,mark] else [mark,lock]

def check (cut : Cut) (allowed : Position → Bool) (q : Patch) (b : Bundle) :=
  storage.good q.lockPath && storage.good q.messagePath &&
  KeyedRows.check cut allowed ((pair q).map Prod.fst) b &&
  decide (KeyedRows.originals b = pair q)

variable {cut : Cut} {allowed : Position → Bool} {q : Patch} {b : Bundle} {t : World}

theorem checked (safe : KeyedRows.Safe cut t b)
    (ok : check cut allowed q b = true) :
    encode storage (q.lockPath,record q.remaining) ∈ rows t ∧
    encode storage (q.messagePath,marker) ∈ rows t ∧
    b.claims.length = 2 ∧ q.lockPath ≠ q.messagePath := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,_⟩,valid⟩,eq⟩ := ok
  have full := KeyedRows.checked safe valid
  have exactly := (KeyedRows.disclosure full).2
  rw [eq] at exactly
  have seen (k v : Bytes) (mem : cell k v ∈ pair q) : encode storage (k,v) ∈ rows t :=
    (exactly _ mem).2
  have length := congrArg List.length full.exactKeys
  refine ⟨seen _ _ (by simp only [pair]; split <;> simp),
    seen _ _ (by simp only [pair]; split <;> simp),?_,?_⟩
  · simp only [pair,List.length_map] at length
    split at length <;> exact length
  · intro same
    have ord := full.ordered
    simp [pair,cell,encode,same,Position.before,Std.lt_irrefl] at ord

theorem agreement {s : StateJournal.Image} (table : KeyedImage.Represents storage t s)
    (safe : KeyedRows.Safe cut t b) (ok : check cut allowed q b = true) :
    s q.lockPath = some (record q.remaining) ∧ s q.messagePath = some marker := by
  obtain ⟨lock,mark,_⟩ := checked safe ok
  simp only [check,Bool.and_eq_true] at ok
  exact ⟨(table.1 _ _).mpr ⟨ok.1.1.1,lock⟩,(table.1 _ _).mpr ⟨ok.1.1.2,mark⟩⟩

end SoraSwap.KeyedPosting
