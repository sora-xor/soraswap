/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EdPublic
import SoraSwap.CredentialBinding
import SoraSwap.PrivateSelection

/-!
Bind every selected credential to the concrete SHA-512, scalar and
point relation. The order claim is about the encoded point, independent
of whether a particular implementation performed the computation.
-/
namespace SoraSwap.EdBinding
open SigningBoundary (Seed)
open EdBytes (scalar)
open EdPublic (Conforms derive point)
open EdCurve (Point neutral add)
open EdOrder (order)
open CredentialBinding (Uses matchesPair Bound)
open SigningKeys.Projection (parse)
open SignerTimeline (Population Event)

def repeatPoint (a : Point) : Nat → Point
  | 0 => neutral
  | n+1 => add (repeatPoint a n) a

theorem scale (m n : Nat) :
    repeatPoint (EdMultiple.times m) n = EdMultiple.times (m*n) := by
  induction n with
  | zero => rw [Nat.mul_zero]; rfl
  | succ n ih =>
    rw [Nat.mul_succ,EdMultiple.split,repeatPoint,ih]

theorem coprime (sk : Seed) : Nat.Coprime order (scalar sk) := by
  apply Nat.gcd_eq_one_iff.mpr
  intro k ko ks
  rcases EdOrder.prime.2 k ko with eq|eq
  · exact eq
  · rw [eq] at ks
    exact (EdOrder.nontrivial (EdPublic.pruned sk) (EdOrder.exact_order.mpr ks)).elim

theorem exact_order (sk : Seed) (n : Nat) :
    repeatPoint (point sk) n = neutral ↔ order ∣ n := by
  rw [EdPublic.standard,scale,EdOrder.exact_order]
  exact ⟨(coprime sk).dvd_of_dvd_mul_left,fun h => Nat.dvd_mul_left_of_dvd h _⟩

structure Key (sk pk : Seed) : Prop where
  conforms : Conforms sk pk
  encoded : EdEncoding.pack (point sk) = pk
  valid : EdCurve.Valid (point sk)
  normal : point sk ≠ neutral
  exact : ∀ n, repeatPoint (point sk) n = neutral ↔ order ∣ n
  cofactor : repeatPoint (point sk) 8 ≠ neutral

theorem key {sk pk : Seed} : Key sk pk ↔ pk = derive sk := by
  constructor
  · exact fun h => h.encoded.symm
  rintro rfl
  exact ⟨EdPublic.total _,rfl,EdPublic.valid _,EdPublic.nonzero _,exact_order _,
    fun h => (show ¬ order ∣ 8 by decide +kernel) ((exact_order sk 8).mp h)⟩

theorem configured (secret verification : String) :
    matchesPair derive secret verification = true ↔
    ∃ sk pk, parse .secret secret = some sk ∧ parse .verification verification = some pk ∧
      Key sk pk := by
  rw [CredentialBinding.matches_iff]
  constructor
  · rintro ⟨sk,left,right⟩
    exact ⟨sk,_,left,right,key.mpr rfl⟩
  · rintro ⟨sk,pk,left,right,valid⟩
    exact ⟨sk,left,right.trans (congrArg some (key.mp valid))⟩

theorem native (a : PrivateSelection.Material) (k : SignerCommitment.Projection.Key) :
    CredentialReads.borrow derive (PrivateSelection.config a) = some k ↔
    ∃ seed, PrivateSelection.Chosen a seed ∧ Key seed a.publicKey ∧
      k = SignerCommitment.Projection.ed a.publicKey := by
  simp only [PrivateSelection.borrowed,key]

variable {p : Population} {xs : List (Event p)} {i j : Nat}

def Alias (p : Population) (i j : Nat) := scalar (p.secret i) = scalar (p.secret j)

theorem used (ok : Bound derive xs) (hit : Uses xs i) :
    Key (p.secret i) (p.verification i) :=
  key.mpr (ok i hit)

theorem aliases (ok : Bound derive xs) (one : Uses xs i) (two : Uses xs j) :
    p.verification i = p.verification j ↔ Alias p i j := by
  rw [ok i one,ok j two]
  exact EdPublic.same ..

theorem verdict :
    CredentialBinding.accept derive xs = true ↔
    CredentialGuard.Secure CredentialGuard.allUsers xs ∧ ∀ i, Uses xs i → Key (p.secret i) (p.verification i) := by
  simp only [CredentialBinding.accept_iff,Bound,key]

end SoraSwap.EdBinding
