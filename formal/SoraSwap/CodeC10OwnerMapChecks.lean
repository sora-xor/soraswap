/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10OwnerMap

/-! Boundary checks for the ordinary owner predicate. These examples
intentionally leave frame checks and the OUTPUT cursor to their own layers. -/
namespace SoraSwap.CodeC10OwnerMapChecks
open CodeC10OwnerMap (Map Valid allow)

def full : Map := ⟨0x100000,0x100000,0x310000⟩
def short : Map := ⟨0x20,0x10,0x310000⟩

theorem maps : Valid full ∧ Valid short := by decide +kernel

theorem readOnly :
    allow short ⟨0,0x20⟩ false ∧ ¬ allow short ⟨0,0x20⟩ true ∧
    allow short ⟨0x200000,0x210000⟩ false ∧ ¬ allow short ⟨0x200000,0x200001⟩ true ∧
    ¬ allow short ⟨0x20,0x21⟩ false ∧ ¬ allow short ⟨0x100010,0x100011⟩ false := by
  decide +kernel

theorem writable :
    allow short ⟨0x100000,0x100010⟩ true ∧ ¬ allow short ⟨0x100008,0x100011⟩ true ∧
    allow full ⟨0x100000,0x200000⟩ true ∧ allow full ⟨0x210000,0x218000⟩ true ∧
    ¬ allow full ⟨0x218000,0x218001⟩ false ∧ ¬ allow full ⟨0x2fffff,0x300000⟩ true ∧
    allow full ⟨0x300000,0x310000⟩ true ∧ ¬ allow full ⟨0x310000,0x310001⟩ false := by
  decide +kernel

-- Reading every constituent byte alone cannot justify one bulk read.
theorem splitRead :
    allow full ⟨0x0fffff,0x100000⟩ false ∧ allow full ⟨0x100000,0x100001⟩ false ∧
    ¬ allow full ⟨0x0fffff,0x100001⟩ false ∧
    allow full ⟨0x1fffff,0x200000⟩ false ∧ allow full ⟨0x200000,0x200001⟩ false ∧
    ¬ allow full ⟨0x1fffff,0x200001⟩ false ∧
    allow full ⟨0x20ffff,0x210000⟩ false ∧ allow full ⟨0x210000,0x210001⟩ false ∧
    ¬ allow full ⟨0x20ffff,0x210001⟩ false := by
  decide +kernel

-- First match determines permission for a zero-byte request. A frame
-- may accept an empty interval even when the owner layer rejects it.
theorem empty :
    allow short ⟨0x20,0x20⟩ false ∧ ¬ allow short ⟨0x21,0x21⟩ false ∧
    ¬ allow full ⟨0x100000,0x100000⟩ true ∧ allow short ⟨0x100000,0x100000⟩ true ∧
    allow full ⟨0x200000,0x200000⟩ true ∧ ¬ allow short ⟨0x200000,0x200000⟩ true ∧
    ¬ allow full ⟨0x210000,0x210000⟩ true ∧ allow full ⟨0x210000,0x210001⟩ true ∧
    allow full ⟨0x218000,0x218000⟩ true ∧ allow full ⟨0x310000,0x310000⟩ true ∧
    ¬ allow full ⟨0x310001,0x310001⟩ false := by
  decide +kernel

-- Use the abstract model's maximum top to isolate the u32 size test.
-- The runtime separately bounds actual stack allocations.
def large : Map := ⟨0,0,2^64-1⟩

theorem arithmetic :
    Valid large ∧ ¬ allow short ⟨9,8⟩ false ∧
    allow large ⟨0x300000,0x300000 + 2^32-1⟩ true ∧
    ¬ allow large ⟨0x300000,0x300000 + 2^32⟩ true ∧
    allow large ⟨2^64-2,2^64-1⟩ false ∧ ¬ allow large ⟨2^64-1,2^64⟩ false ∧
    ¬ allow large ⟨2^64,2^64⟩ true := by
  decide +kernel

end SoraSwap.CodeC10OwnerMapChecks
