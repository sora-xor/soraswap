/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeImage
import SoraSwap.CallArtifact
import SoraSwap.NoritoChecksum

/-!
Hash the complete little-endian image with the artifact domain. The
projection reads one block at a time, so a proof can checkpoint any
number of complete nonfinal blocks without materializing a long list.
-/
namespace SoraSwap.CodeDigest

open CodeImage (File)
open NoritoChecksum (little read)
open BlakeBlock (State initial compress output)
open DetachedSigning.Projection (mark)

/-- Little-endian bytes with an exact width, including trailing zeros. -/
def low : Nat → Nat → List UInt8
  | 0, _ => []
  | n+1, v => v.toUInt8 :: low n (v >>> 8)

def full (f : File) := read CallArtifact.domain + (f.raw <<< 248)
def size (f : File) := 31 + f.size
def count (f : File) := PayloadHash.count (size f)

def block (f : File) (i bytes : Nat) :=
  low bytes ((full f >>> (1024 * i)) % (1 <<< 1024))

def step (f : File) (i : Nat) (s : State) :=
  compress s (block f i 128) (128 * (i + 1)) false

def progress (f : File) : Nat → State
  | 0 => initial
  | i+1 => step f i (progress f i)

def finish (f : File) (s : State) : Nat :=
  read (mark (output (compress s (block f (count f) (size f - 128 * count f)) (size f) true)))

def hash (f : File) : Nat := finish f (progress f (count f))

def advance (f : File) (i : Nat) (s : State) : Nat → State
  | 0 => s
  | n+1 => step f (i+n) (advance f i s n)

def agree (s t : State) :=
  s.a == t.a && s.b == t.b && s.c == t.c && s.d == t.d &&
  s.e == t.e && s.f == t.f && s.g == t.g && s.h == t.h

theorem agrees {s t : State} : agree s t = true ↔ s = t := by
  cases s; cases t
  simp [agree,and_assoc]

theorem start (f : File) : progress f 0 = initial := by rfl

/-- The generator supplies intermediate states. The proof checks every
    block against the same file and exact cumulative byte count. -/
theorem resume {f : File} {i : Nat} {s t : State} (n : Nat)
    (prior : progress f i = s) (ok : agree (advance f i s n) t = true) :
    progress f (i+n) = t := by
  have eq (k : Nat) : progress f (i+k) = advance f i s k := by
    induction k with
    | zero => exact prior
    | succ k ih => rw [Nat.add_succ,progress,advance,ih]
  exact (eq n).trans (agrees.mp ok)

theorem finalized {f : File} {i x : Nat} {s : State}
    (prior : progress f i = s) (last : count f = i) (value : finish f s = x) : hash f = x := by
  rw [hash,last,prior,value]

/-- The fast block reader is exactly the fixed-width little-endian projection. -/
theorem low_eq (n v : Nat) : low n v = little n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [low,ih,show v >>> 8 = v / 256 from Nat.shiftRight_eq_div_pow v 8]
    simp [little,SeedHash.encode]

theorem cut (a b v : Nat) : low (a+b) v = low a v ++ low b (v >>> (8*a)) := by
  induction a generalizing v with
  | zero => simp [low]
  | succ a ih =>
    rw [Nat.succ_add,low,low,ih,Nat.mul_succ,Nat.add_comm (8*a) 8,Nat.shiftRight_add]
    rfl

theorem clip (k v : Nat) : low k (v % (1 <<< (8*k))) = low k v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [low,low,Nat.mul_succ,Nat.one_shiftLeft,Nat.pow_add]
    have lowByte : (v % (2^(8*k)*2^8)).toUInt8 = v.toUInt8 := by
      apply UInt8.toNat_inj.mp
      exact Nat.mod_mul_left_mod v _ 256
    rw [lowByte,Nat.shiftRight_eq_div_pow,Nat.mod_mul_left_div_self,← Nat.one_shiftLeft (8*k),ih,
      Nat.shiftRight_eq_div_pow]

theorem bounded {k width : Nat} (h : 8*k ≤ width) (v : Nat) :
    low k (v % (1 <<< width)) = low k v := by
  rw [← clip k (v % _),Nat.mod_mod_of_dvd _ (by
    rw [Nat.one_shiftLeft,Nat.one_shiftLeft]
    exact Nat.pow_dvd_pow 2 h),clip]

theorem combine (d raw n : Nat) (bound : d < 2^248) :
    low (31+n) (d + (raw <<< 248)) = low 31 d ++ little n raw := by
  have h : (d + (raw <<< 248)) % (1 <<< 248) = d := by
    rw [Nat.shiftLeft_eq,Nat.one_shiftLeft,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt bound]
  have t : (d + (raw <<< 248)) >>> 248 = raw := by
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.add_mul_div_right _ _ (by decide),
      Nat.div_eq_of_lt bound,Nat.zero_add]
  rw [cut,show 8*31=248 from rfl,t,← clip 31 (d + (raw <<< 248)),show 8*31=248 from rfl,h,low_eq n]

theorem original (f : File) : low (size f) (full f) = CallArtifact.message (little f.size f.raw) := by
  have domain : low 31 (read CallArtifact.domain) = CallArtifact.domain := by decide +kernel
  have bound : read CallArtifact.domain < 2^248 := by decide +kernel
  exact (combine _ f.raw f.size bound).trans (congrArg (· ++ little f.size f.raw) domain)

def rest (f : File) (i : Nat) := low (size f - 128*i) (full f >>> (1024*i))

/-- Following the indexed blocks produces exactly the final state of the
    sequential payload hash, with the same final flag and cumulative count. -/
theorem chain (f : File) (n i : Nat) (remaining : i+n = count f) :
    PayloadHash.run n (progress f i) (128*i) (rest f i) =
    compress (progress f (count f)) (block f (count f) (size f - 128*count f)) (size f) true := by
  have pos : 128*count f < size f := by unfold count PayloadHash.count size; omega
  have endSize : size f - 128*count f ≤ 128 := by unfold count PayloadHash.count size; omega
  induction n generalizing i with
  | zero =>
    rw [Nat.add_zero] at remaining
    subst i
    have len : (rest f (count f)).length = size f - 128*count f := by
      rw [rest,low_eq,NoritoChecksum.length]
    rw [PayloadHash.run,len,Nat.add_sub_of_le (Nat.le_of_lt pos),block,bounded (by omega)]
    rfl
  | succ n ih =>
    have eq : rest f i = block f i 128 ++ rest f (i+1) := by
      have sizeEq : size f - 128*i = 128 + (size f - 128*(i+1)) := by omega
      rw [rest,block,bounded (by omega),rest,sizeEq,cut,Nat.mul_succ 1024,Nat.shiftRight_add]
    have len : (block f i 128).length = 128 := by rw [block,low_eq,NoritoChecksum.length]
    rw [PayloadHash.run,eq,List.take_append_of_le_length (Nat.le_of_eq len.symm),
      List.take_of_length_le (Nat.le_of_eq len),List.drop_append_of_le_length (Nat.le_of_eq len),
      List.drop_eq_nil_of_le (Nat.le_of_eq len),List.nil_append,← Nat.mul_succ 128]
    exact ih (i+1) (by omega)

/-- The computed natural is the complete marked artifact digest, in the
    same little-endian order as a nested call's binding literal. -/
theorem exact (f : File) : hash f = read (CallArtifact.code (little f.size f.raw)) := by
  have eq := chain f (count f) 0 (by omega)
  have startMsg : rest f 0 = CallArtifact.message (little f.size f.raw) := by
    rw [rest,Nat.mul_zero,Nat.sub_zero,Nat.shiftRight_zero,original]
  have len : (CallArtifact.message (little f.size f.raw)).length = size f := by
    rw [← original,low_eq,NoritoChecksum.length]
  rw [startMsg,progress,Nat.mul_zero] at eq
  rw [hash,finish,CallArtifact.code,PayloadHash.signing,PayloadHash.digest,len,← eq]
  rfl

/-- A 128-bit size bound and a matching artifact digest are equivalent to
    a complete sequence of BLAKE2b compression steps and the Iroha marker. -/
theorem conforms (f : File) (x : Nat) :
    size f < 2^128 ∧ hash f = x ↔
    ∃ out, PayloadHash.Conforms (CallArtifact.message (little f.size f.raw)) out ∧
      read (mark out) = x := by
  have len : (CallArtifact.message (little f.size f.raw)).length = size f := by
    rw [← original,low_eq,NoritoChecksum.length]
  rw [exact]
  constructor
  · rintro ⟨ok,rfl⟩
    exact ⟨_,(PayloadHash.exact ..).mpr ⟨len ▸ ok,rfl⟩,rfl⟩
  · rintro ⟨out,h,eq⟩
    obtain ⟨ok,rfl⟩ := (PayloadHash.exact ..).mp h
    exact ⟨len ▸ ok,eq⟩

end SoraSwap.CodeDigest
