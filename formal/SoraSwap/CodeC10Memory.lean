/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xABI

/-!
Word semantics of C10 frame instructions. Use 64-bit wrapping addition
and byte addresses for both pointer values and ordinary words. The
alignment flag records every load and store. Access permissions, gas,
privacy tags and traps are separate from this normal execution model.
-/
namespace SoraSwap.CodeC10Memory
open CodeC10N3xABI (Op window)
open CodeC10Image (File)

abbrev Word := BitVec 64
abbrev Memory := Word → Word

def ptr (base : Word) (offset : Nat) := base + BitVec.ofNat 64 offset

def aligned (a : Word) : Bool := a.toNat % 8 == 0

def put (m : Memory) (a v : Word) : Memory := fun b => if b = a then v else m b

structure State where
  reg : Nat → Word
  mem : Memory
  valid : Bool

def setReg (s : State) (dst : Nat) (v : Word) :=
  { s with reg := fun k => if k = dst then v else s.reg k }

def exec (s : State) : Op → State
  | .add d r n => setReg s d (s.reg r + BitVec.ofInt 64 n)
  | .imm d v => setReg s d (BitVec.ofNat 64 v)
  | .load d r n =>
    let a := ptr (s.reg r) n
    setReg {s with valid := s.valid && aligned a} d (s.mem a)
  | .store v r n =>
    let a := ptr (s.reg r) n
    {s with mem := put s.mem a (s.reg v), valid := s.valid && aligned a}

def run (s : State) (ops : List Op) := ops.foldl exec s

def execute (f : File) (lo hi : Nat) (s : State) :=
  (window f lo hi).map (run s)

variable {s : State} {b a v : Word} {i j : Nat} {m : Memory}

theorem shift (b : Word) (i j : Nat) : ptr (ptr b i) j = ptr b (i+j) := by
  simp only [ptr,BitVec.add_assoc,BitVec.ofNat_add]

theorem offset (b : Word) (i : Nat) (bound : b.toNat + i < 2^64) :
    (ptr b i).toNat = b.toNat + i := by
  rw [ptr,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt bound]

theorem alignedPtr (h : aligned b = true) (off : i % 8 = 0) :
    aligned (ptr b i) = true := by
  simp only [aligned,beq_iff_eq,ptr,BitVec.toNat_add,BitVec.toNat_ofNat] at *
  omega

theorem sameOffset (b : Word) (hi : i < 2^64) (hj : j < 2^64) :
    ptr b i = ptr b j ↔ i = j := by
  rw [ptr,ptr,BitVec.add_right_inj,← BitVec.toNat_inj,BitVec.toNat_ofNat,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]

theorem run_valid (ops : List Op) (ok : (run s ops).valid = true) : s.valid = true := by
  induction ops generalizing s with
  | nil => exact ok
  | cons op ops ih =>
    have valid := ih (s := exec s op) ok
    cases op <;> simp [exec,setReg] at valid <;> simp [valid]

abbrev Bytes := Nat → BitVec 8

def little (m : Bytes) (a : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (m a).toNat + 256 * little m (a+1) k

def store (m : Bytes) (a v : Nat) : Nat → Bytes
  | 0 => m
  | k+1 => fun i =>
    if i = a then BitVec.ofNat 8 v else store m (a+1) (v/256) k i

def load64 (m : Bytes) (a : Word) : Word := BitVec.ofNat 64 (little m a.toNat 8)
def store64 (m : Bytes) (a v : Word) := store m a.toNat v.toNat 8

theorem store_outside (m : Bytes) (addr value k i : Nat)
    (out : i < addr ∨ addr+k ≤ i) : store m addr value k i = m i := by
  induction k generalizing addr value with
  | zero => rfl
  | succ k ih =>
    simp only [store,ite_eq_right (show i ≠ addr by omega)]
    exact ih _ _ (by omega)

theorem unchanged {x y : Bytes} (addr k : Nat)
    (eq : ∀ i, addr ≤ i → i < addr + k → x i = y i) :
    little x addr k = little y addr k := by
  induction k generalizing addr with
  | zero => rfl
  | succ k ih =>
    rw [little,little,eq addr (by omega) (by omega),ih (addr+1) (fun i _ _ => eq i (by omega) (by omega))]

theorem written (m : Bytes) (addr value k : Nat) (fit : value < 256^k) :
    little (store m addr value k) addr k = value := by
  induction k generalizing addr value with
  | zero => simp only [Nat.pow_zero] at fit; exact (Nat.eq_zero_of_le_zero (by omega)).symm
  | succ k ih =>
    rw [Nat.pow_succ] at fit
    have lo := ih (addr+1) (value/256) ((Nat.div_lt_iff_lt_mul (by decide)).mpr fit)
    have same : little (store m addr value (k+1)) (addr+1) k =
        little (store m (addr+1) (value/256) k) (addr+1) k := by
      apply unchanged
      intro i ge _
      simp only [store,ite_eq_right (show i ≠ addr by omega)]
    rw [little,same,lo]
    simp only [store,ite_true]
    exact Nat.mod_add_div _ _

theorem write_read (m : Bytes) (a v : Word) :
    load64 (store64 m a v) a = v := by
  rw [load64,store64,written _ _ _ _ v.isLt,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem outside64 (m : Bytes) (a b v : Word) (sep : b.toNat < a.toNat ∨ a.toNat+8 ≤ b.toNat) :
    store64 m a v b.toNat = m b.toNat :=
  store_outside _ _ _ _ _ sep

def Represents (m : Memory) (bytes : Bytes) := ∀ a, aligned a = true → load64 bytes a = m a

theorem store_preserves {bytes : Bytes} (rep : Represents m bytes) (valid : aligned a = true) :
    Represents (put m a v) (store64 bytes a v) := by
  intro b good
  simp only [put]
  split
  · rename_i eq
    subst b
    exact write_read _ _ _
  · rename_i ne
    rw [← rep b good,load64,load64]
    apply congrArg (BitVec.ofNat 64)
    apply unchanged
    intro i low high
    have neq : b.toNat ≠ a.toNat := fun h => ne (BitVec.eq_of_toNat_eq h)
    simp only [aligned,beq_iff_eq] at valid good
    exact store_outside _ _ _ _ _ (by omega)

structure Image where
  reg : Nat → Word
  mem : Bytes

def move (s : Image) (d : Nat) (v : Word) :=
  {s with reg := fun r => if r = d then v else s.reg r}

def tick (s : Image) : Op → Image
  | .add d r n => move s d (s.reg r + BitVec.ofInt 64 n)
  | .imm d v => move s d (BitVec.ofNat 64 v)
  | .load d r n => move s d (load64 s.mem (ptr (s.reg r) n))
  | .store v r n => {s with mem := store64 s.mem (ptr (s.reg r) n) (s.reg v)}

def replay (s : Image) (ops : List Op) := ops.foldl tick s

def Models (s : State) (z : Image) := z.reg = s.reg ∧ Represents s.mem z.mem

def lift (z : Image) : State := ⟨z.reg,load64 z.mem,true⟩

variable {z : Image} {ops : List Op}

theorem lifted (z : Image) : Models (lift z) z :=
  ⟨rfl,fun _ _ => rfl⟩

theorem step (op : Op) (rep : Models s z) (ok : (exec s op).valid = true) :
    Models (exec s op) (tick z op) := by
  obtain ⟨eq,mem⟩ := rep
  cases op with
  | add | imm => exact ⟨by simp [tick,exec,setReg,move,eq],mem⟩
  | load d r k =>
    have good : aligned (ptr (s.reg r) k) = true := by simp [exec,setReg] at ok; exact ok.2
    refine ⟨?_,mem⟩
    simp only [tick,exec,setReg,move,eq,mem _ good]
  | store v r k =>
    have good : aligned (ptr (s.reg r) k) = true := by simp [exec] at ok; exact ok.2
    exact ⟨eq,by simp only [tick,exec,eq]; exact store_preserves mem good⟩

theorem simulation (rep : Models s z) (ok : (run s ops).valid = true) :
    Models (run s ops) (replay z ops) := by
  induction ops generalizing s z with
  | nil => exact rep
  | cons op ops ih => exact ih (step op rep (run_valid ops ok)) ok

theorem concrete {f : File} {lo hi : Nat} {t : State}
    (rep : Models s z) (done : execute f lo hi s = some t) (valid : t.valid = true) :
    ∃ u, (window f lo hi).map (replay z) = some u ∧ Models t u := by
  obtain ⟨block,eq,rfl⟩ := Option.map_eq_some_iff.mp done
  exact ⟨_,by rw [eq,Option.map_some],simulation rep valid⟩

end SoraSwap.CodeC10Memory
