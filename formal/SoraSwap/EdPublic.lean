/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EdEncoding
import SoraSwap.DalekBytes

/-!
An executable specification for the public half of an Ed25519 key.
The declarative relation uses the SHA-512 schedule and round equations,
pruning on the first and last bytes, repeated affine addition and two
constraints on the serialized public key.
-/
namespace SoraSwap.EdPublic
open SigningBoundary (Seed)
open EdCurve (Point Valid neutral)
open EdBytes (scalar little)
open EdEncoding (pack)
open EdMultiple (times)

def point (sk : Seed) : Point := EdMultiple.multiply (scalar sk)
def derive (sk : Seed) : Seed := pack (point sk)

def Represents (a : Point) (pk : Seed) :=
  little pk.val % 2^255 = a.y.val ∧ little pk.val / 2^255 = a.x.val % 2

def Conforms (sk pk : Seed) :=
  ∃ digest first last middle, SeedHash.Conforms sk digest ∧ middle.length = 30 ∧
    digest.take 32 = first :: (middle ++ [last]) ∧
    Represents (times (little ((first &&& 248) :: (middle ++ [((last &&& 127) ||| 64)])))) pk

theorem standard (sk : Seed) : point sk = times (scalar sk) :=
  EdMultiple.correct _ (EdBytes.bounds sk).2.1

theorem valid (sk : Seed) : Valid (point sk) := by rw [standard]; exact EdMultiple.valid _

theorem pruned (sk : Seed) : EdOrder.Pruned (scalar sk) :=
  EdBytes.bounds sk

theorem nonzero (sk : Seed) : point sk ≠ neutral := by
  rw [standard]
  exact EdOrder.nontrivial (pruned sk)

theorem representation {a : Point} {pk : Seed} : Represents a pk ↔ pack a = pk := by
  constructor
  · rintro ⟨y,x⟩
    have eq := EdBytes.reencode pk
    rw [x,y] at eq
    simpa only [pack,EdBytes.encode,EdBytes.pack,Nat.mod_mod] using eq
  · rintro rfl
    exact EdBytes.split (EdEncoding.bound a.y)

theorem conforms {sk pk : Seed} : Conforms sk pk ↔ derive sk = pk := by
  rw [derive,standard,← representation]
  constructor
  · rintro ⟨h,f,l,m,trace,len,same,encoded⟩
    have eq := (SeedHash.conforms _ _).mp trace
    rw [EdBytes.scalar,EdBytes.raw,eq,same,EdBytes.prune_bytes _ _ _ len]
    rw [DalekBytes.high] at encoded
    exact encoded
  · intro encoded
    obtain ⟨f,l,m,len,parts,e⟩ := EdBytes.bytes sk
    refine ⟨_,f,l,m,(SeedHash.conforms _ _).mpr rfl,len,parts,?_⟩
    rw [DalekBytes.high,← e]
    exact encoded

theorem total (sk : Seed) : Conforms sk (derive sk) :=
  conforms.mpr rfl

theorem unique {sk pk pk' : Seed} (one : Conforms sk pk) (two : Conforms sk pk') :
    pk = pk' :=
  (conforms.mp one).symm.trans (conforms.mp two)

theorem same (a b : Seed) : derive a = derive b ↔ scalar a = scalar b := by
  rw [derive,derive,EdEncoding.injective (valid a) (valid b),standard,standard]
  exact EdOrder.injective (pruned a) (pruned b)

end SoraSwap.EdPublic
