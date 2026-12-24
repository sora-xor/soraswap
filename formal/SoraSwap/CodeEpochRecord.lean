/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochHelpers
import SoraSwap.CodeEpochFinal

/-! The decoded `close_current_epoch` and `persist_current_epoch_state` on
storage: the closed epoch and its archived copy. -/
namespace SoraSwap.CodeEpochRecord
open CodeEpochMachine CodeEpochExec CodeEpochHelpers CodeEpochFinal
open CodeEpochBlocks (known)
open CodeEpochNumeric (Value)
open CodeEpochReplay (query)

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

variable {now d key : Nat} {m : Memory}

/-- The archive of an epoch. Epoch zero was never opened. -/
def archived (m : Memory) (key : Nat) (status tick matched bids asks : Value) : Memory :=
  if 0 < key then ((((m.write (.row 63 key) status).write (.row 68 key) tick).write
    (.row 69 key) matched).write (.row 70 key) bids).write (.row 71 key) asks else m

theorem archive {status tick matched bids asks : Value} (here : m.read (.scalar 46) = some (.integer key))
    (a : m.read (.scalar 0) = some status) (b : m.read (.scalar 36) = some tick)
    (c : m.read (.scalar 37) = some matched) (e : m.read (.scalar 38) = some bids)
    (f : m.read (.scalar 39) = some asks)
    (valid : status ≠ .invalid ∧ tick ≠ .invalid ∧ matched ≠ .invalid ∧ bids ≠ .invalid ∧
      asks ≠ .invalid) :
    exec known now (d+1) .archive [] m =
      some (.ok ([.raw 0],archived m key status tick matched bids asks)) := by
  obtain ⟨v1,v2,v3,v4,v5⟩ := valid
  refine complete (archiveTrace (decide (0 < key))) rfl ?_
  by_cases some_ : 0 < key <;>
    evaluate [guard,archiveLog,reads,byEpoch,numbered,CodeEpochLoops.scalar,Memory.write,archived,
      CodeEpochNumeric.compare,literal6]

/-- The six fields of a closed epoch. -/
def closed (m : Memory) (status tick now : Nat) (matched bids asks : Value) : Memory :=
  (((((m.write (.scalar 36) (.integer tick)).write (.scalar 37) matched).write (.scalar 38) bids).write
    (.scalar 39) asks).write (.scalar 40) (.integer now)).write (.scalar 0) (.integer status)

theorem record {tick height x y z : Nat} (here : m.read (.scalar 46) = some (.integer key)) :
    exec known now (d+2) .record [.integer tick,.qty x,.qty y,.qty z,.integer height] m =
      some (.ok ([.raw 0],archived (closed m 2 tick height (.qty x) (.qty y) (.qty z)) key
        (.integer 2) (.integer tick) (.qty x) (.qty y) (.qty z))) := by
  have copied := archive (now := now) (d := d) (key := key)
    (m := closed m 2 tick height (.qty x) (.qty y) (.qty z)) (status := .integer 2)
    (tick := .integer tick) (matched := .qty x) (bids := .qty y) (asks := .qty z)
    (by simp [closed,Memory.write,here]) (by simp [closed,Memory.write]) (by simp [closed,Memory.write])
    (by simp [closed,Memory.write]) (by simp [closed,Memory.write]) (by simp [closed,Memory.write])
    (by simp)
  unfold closed at copied ⊢
  refine complete recordTrace rfl ?_
  evaluate [guard,recordLog,literal21]

end SoraSwap.CodeEpochRecord
