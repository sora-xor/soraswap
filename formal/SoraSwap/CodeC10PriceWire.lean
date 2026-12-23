/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10PrincipalFrame

/-! The production quote inspects headers before paid decoding. On a
successful C10 instruction the typed reads justify those projections.
The only non-pointer probes are the registration flags and null scope.
A C10 pointer literal cannot start in the first 48 guest bytes. -/
namespace SoraSwap.CodeC10PriceWire
open CodeC10PrincipalValue (Context Meaning Recorded)
open CodeC10PrincipalFrame (Frame field)
open CodeC10CallOwner (Address Origin)
open CodeC10CallInspect (span Outside)
open CodeC10ArgumentBytes (slice subrange)
open CodeC10Region (EqualOn)
open CodeC10MemoryPort (Same)
open CodeC10HostFrame (Word Value Bank)
open NoritoChecksum (Bytes)

variable {n : Nat}

def tag : Value n → Nat
  | .account _ => 1
  | .asset _ => 2
  | .blob _ => 6
  | .domain _ => 8
  | .amount _ => 16
  | .dataspace _ => 10

def payload (a : Frame) (w : Word) :=
  if w.toNat < 48 then 0 else SeedHash.decode (slice a.space.mem (w.toNat+3) 4)

def Here (a : Frame) (w : Word) (m : Nat) :=
  Address a.file a.heap a.target.labels a.space.frames w.toNat m

structure Quoted (a : Frame) (w : Word) (t len : Nat) : Prop where
  nonzero : w ≠ 0
  length : len ≤ 297
  owned : Here a w (39+len)
  header : slice a.space.mem w.toNat 7 = PointerEnvelope.header t len
  count : payload a w = len

variable {a b : Frame} {w : Word} {m t len : Nat} {z : Value n} {c : Context n}
    {raw : Bytes} {r : Bank} {i : Nat}

theorem first (own : Here a w m) : 48 ≤ w.toNat := by
  rcases own.2 with ⟨lo,_⟩|⟨lo,_⟩|⟨_,j,_,_,early,addr,_⟩
  · omega
  · omega
  · unfold CodeC10Literals.first CodeC10Literals.base CodeC10Header.directory at early
    omega

theorem scalar (small : w.toNat < 48) : payload a w = 0 ∧ ∀ k, ¬ Here a w k :=
  ⟨ite_eq_left small,fun _ own => Nat.not_le_of_gt small (first own)⟩

theorem canonical (ok : Meaning c raw z) :
    ∃ bs, raw = PointerEnvelope.wrap (tag z) bs ∧ PointerEnvelope.Fits (tag z) bs := by
  cases ok with
  | display => exact ⟨_,rfl,by change PointerEnvelope.Fits 6 _; unfold PointerEnvelope.Fits; decide⟩
  | @amount x valid kind _ _ =>
    have fits := NumericFrame.fits valid
    rw [NumericFrame.envelope,kind]
    rw [kind] at fits
    exact ⟨_,rfl,fits⟩
  | account valid _ | asset valid _ | domain valid => exact ⟨_,rfl,IdentifierFrame.fits valid⟩

theorem quoted (ok : Recorded c a.file a.heap a.target.labels a.space w z) :
    Quoted a w (tag z) (payload a w) := by
  obtain ⟨nz,_,_,_,_,raw,placed,bound,mem,typed⟩ := ok
  obtain ⟨bs,rfl,fits⟩ := canonical typed
  have got := PointerEnvelope.exact.mpr ⟨fits,rfl⟩
  have size := PointerEnvelope.length (tag z) bs
  rw [size] at bound placed mem
  have own : Here a w (39+bs.length) := placed
  have bytes (start k : Nat) (fit : start+k ≤ 39+bs.length) :=
    subrange a.space.mem w.toNat (39+bs.length) start k fit
  have four := bytes 3 4 (by omega)
  have seven := bytes 0 7 (by omega)
  rw [mem] at four
  have p : payload a w = bs.length := by
    rw [payload,ite_eq_right (Nat.not_lt_of_le (first own)),← four,(PointerEnvelope.checked got).2.1]
  rw [p]
  refine ⟨nz,by omega,own,?_,p⟩
  rw [mem,List.drop_zero,Nat.add_zero,PointerEnvelope.wrap] at seven
  have cut (h more : Bytes) (len : h.length = 7) : (h ++ more).take 7 = h := by
    rw [← len,List.take_left]
  exact seven.symm.trans (cut _ _ (PointerEnvelope.width _ _))

def Match (a b : Frame) :=
  ∀ w len, Here a w (39+len) → EqualOn (span w.toNat 7) a.space.mem b.space.mem

theorem matchLength (same : Match a b) (seen : Quoted a w t len) :
    payload a w = payload b w := by
  have bytes := CodeC10CallInspect.extent_eq (same _ _ seen.owned)
  unfold CodeC10CallInspect.extent at bytes
  rw [payload,payload,Nat.add_left_cancel bytes]

theorem shorter (s : Nat) (eq : EqualOn (span w.toNat (39+s)) a.space.mem b.space.mem) :
    EqualOn (span w.toNat 7) a.space.mem b.space.mem := by
  intro i hit
  apply eq
  obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp hit
  have bound : i < w.toNat + 7 := of_decide_eq_true hi
  exact Bool.and_eq_true_iff.mpr ⟨lo,decide_eq_true (show i < w.toNat+(39+s) by omega)⟩

theorem privateMatch (same : Outside a.target.labels a.space b.space) : Match a b :=
  fun _ len own => shorter (a := a) (b := b) len (same.on own.1.2.2.2)

theorem staleMatch (same : Same a.space b.space) : Match a b := by
  intro w len own
  apply shorter (a := a) (b := b) len
  have mem := same.memory
  have permit := own.1.2.2.1
  cases spec : a.space.frames with
  | nil => rw [spec] at permit; contradiction
  | cons head tail =>
    rw [spec] at permit mem
    exact CodeC10MemoryView.allowed mem permit

end SoraSwap.CodeC10PriceWire
