/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EdResponse

/-!
For a signature accepted under a derived key, verification on a second
message is equivalent to equality of challenges modulo the base point
order and a valid SHA-512 input length. A collision here refers to the
reduced integers. The theorem makes no claim about full digest equality.
-/
namespace SoraSwap.EdReuse

open SigningBoundary (Seed)
open EdCurve (Point Valid add neutral)
open EdPublic (point)
open EdBinding (repeatPoint)
open EdOrder (order)
open EdBytes (little)
open EdVerify (Verified)

def input (pk : Seed) (msg raw : List UInt8) := raw.take 32 ++ pk.val ++ msg

def challenge (pk : Seed) (msg raw : List UInt8) :=
  little (MessageHash.digest (input pk msg raw))

def reduced (pk : Seed) (msg raw : List UInt8) := challenge pk msg raw % order

def Collides (pk : Seed) (msg other raw : List UInt8) :=
  input pk msg raw ≠ input pk other raw ∧ reduced pk msg raw = reduced pk other raw

theorem input_eq (pk : Seed) (msg other raw : List UInt8) :
    input pk msg raw = input pk other raw ↔ msg = other :=
  ⟨List.append_cancel_left,congrArg (fun m => input pk m raw)⟩

private theorem cancel {a b c : Point} (ha : Valid a) (hb : Valid b) (hc : Valid c) :
    add a b = add a c ↔ b = c := by
  refine ⟨fun same => ?_,congrArg (add a)⟩
  obtain ⟨valid,inverse⟩ := EdLaw.negative ha
  have zero : add (EdLaw.opp a) a = neutral := (EdLaw.comm _ _).trans inverse
  have eq := congrArg (add (EdLaw.opp a)) same
  rw [← EdLaw.assoc valid ha hb,← EdLaw.assoc valid ha hc,zero,
    EdLaw.left hb,EdLaw.left hc] at eq
  exact eq

private theorem forward (sk : Seed) {m n : Nat} (le : m ≤ n)
    (eq : repeatPoint (point sk) m = repeatPoint (point sk) n) :
    m % order = n % order := by
  have valid := EdPublic.valid sk
  have step := EdAction.split valid m (n-m)
  rw [Nat.add_sub_of_le le,← eq] at step
  have hit := (cancel (EdAction.valid valid m) (EdAction.valid valid (n-m))
    EdCurve.neutral_valid).mp (step.symm.trans (EdLaw.right (EdAction.valid valid m)).symm)
  obtain ⟨i,periods⟩ := (EdBinding.exact_order sk _).mp hit
  apply Nat.mod_eq_mod_iff.mpr
  exact ⟨i,0,by rw [Nat.zero_mul,Nat.add_zero,Nat.mul_comm i,← periods,Nat.add_sub_of_le le]⟩

private theorem periodic (sk : Seed) (m i : Nat) :
    repeatPoint (point sk) (m + i * order) = repeatPoint (point sk) m := by
  have valid := EdPublic.valid sk
  rw [EdAction.split valid,(EdBinding.exact_order sk _).mpr (Nat.dvd_mul_left _ _),
    EdLaw.right (EdAction.valid valid m)]

theorem action (sk : Seed) (m n : Nat) :
    repeatPoint (point sk) m = repeatPoint (point sk) n ↔ m % order = n % order := by
  constructor
  · intro eq
    rcases Nat.le_total m n with le | le
    · exact forward sk le eq
    · exact (forward sk le eq.symm).symm
  · intro same
    obtain ⟨i,j,h⟩ := Nat.mod_eq_mod_iff.mp same
    rw [← periodic sk m i,h,periodic sk n j]

variable {sk pk : Seed} {msg other raw : List UInt8}

/-- The public key and the commitment have unique decoded points.
    Only the challenge and the SHA-512 length restriction depend on the message. -/
private theorem equation (binding : EdPublic.Conforms sk pk) (size : raw.length = 64)
    (small : little (raw.drop 32) < order) {r : Point} (hr : Valid r)
    (encoding : (EdEncoding.pack r).val = raw.take 32) :
    Verified pk msg raw ↔ (input pk msg raw).length < 2^125 ∧
      EdMultiple.times (little (raw.drop 32)) =
        add r (repeatPoint (point sk) (challenge pk msg raw)) := by
  have pub := EdPublic.conforms.mp binding
  constructor
  · rintro ⟨_,_,a,b,h,ha,ea,hb,eb,trace,eq⟩
    have key := (EdEncoding.injective ha (EdPublic.valid sk)).mp
      ((EdPublic.representation.mp ea).trans pub.symm)
    have commitment := (EdEncoding.injective hb hr).mp (Subtype.ext (eb.trans encoding.symm))
    obtain ⟨bound,rfl⟩ := (MessageHash.exact _ _).mp trace
    rw [key,commitment] at eq
    exact ⟨bound,eq⟩
  · rintro ⟨bound,eq⟩
    exact ⟨size,small,point sk,r,_,EdPublic.valid sk,EdPublic.representation.mpr pub,
      hr,encoding,(MessageHash.exact _ _).mpr ⟨bound,rfl⟩,eq⟩

theorem reuse (binding : EdPublic.Conforms sk pk) (first : Verified pk msg raw) :
    Verified pk other raw ↔ (input pk other raw).length < 2^125 ∧
      reduced pk msg raw = reduced pk other raw := by
  obtain ⟨_,r,_,_,_,hr,encoding,_⟩ := first.2.2
  have fixed (m : List UInt8) := equation (msg := m) binding first.1 first.2.1 hr encoding
  have eq := ((fixed msg).mp first).2
  rw [fixed other,eq]
  have valid := EdPublic.valid sk
  exact and_congr_right fun _ =>
    (cancel hr (EdAction.valid valid _) (EdAction.valid valid _)).trans (action sk _ _)

theorem collision (binding : EdPublic.Conforms sk pk) (first : Verified pk msg raw)
    (second : Verified pk other raw) (diff : msg ≠ other) : Collides pk msg other raw :=
  ⟨fun eq => diff ((input_eq ..).mp eq),((reuse binding first).mp second).2⟩

end SoraSwap.EdReuse
