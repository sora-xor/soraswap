/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10InputRecord

/-! DefaultHost retains bounded records before validating any content.
Only the record selected by the guest is interpreted at execution. -/
namespace SoraSwap.CodeC10InputTransport
open CodeC10InputRecord (kind tag encode decode)
open NoritoChecksum (Bytes)
open NumericScalar (Scalar Valid)

abbrev Packet := List Bytes

def scan : Packet → Nat → Bool
  | [],_ => true
  | r::rs,n => decide (r.length ≤ 512 ∧ n+r.length < 2^64 ∧ n+r.length ≤ 32768) &&
    scan rs (n+r.length)

def retain (rs : Packet) := decide (rs.length ≤ 64) && scan rs 0

def Bounded (rs : Packet) := rs.length ≤ 64 ∧ ∀ r ∈ rs, r.length ≤ 512

def read (rs : Packet) (index nominal : Nat) : Option Scalar := do
  let k ← kind nominal
  let b ← rs[index]?
  let x ← decode b
  if x.kind = k then some x else none

def width (x : Scalar) := (NumericFrame.envelope x).length

/-- Equal success and allocation sizes for each possible request.
Packets need not be identical and can contain malformed records. -/
def Alike (a b : Packet) := ∀ i t, (read a i t).map width = (read b i t).map width

variable {a b : Packet} {x y : Scalar} {i t n : Nat}

theorem scanned (cap : n + a.length * 512 ≤ 32768) :
    scan a n ↔ ∀ r ∈ a, r.length ≤ 512 := by
  induction a generalizing n with
  | nil => simp [scan]
  | cons r rs ih =>
    rw [List.length_cons] at cap
    simp only [scan,Bool.and_eq_true,decide_eq_true_eq,List.forall_mem_cons]
    constructor
    · rintro ⟨⟨lo,_,_⟩,tail⟩
      exact ⟨lo,(ih (by omega)).mp tail⟩
    · rintro ⟨lo,tail⟩
      exact ⟨⟨lo,by omega,by omega⟩,(ih (by omega)).mpr tail⟩

theorem retained : retain a ↔ Bounded a := by
  simp only [retain,Bounded,Bool.and_eq_true,decide_eq_true_eq]
  exact and_congr_right fun h => scanned (by omega)

theorem aggregate (h : Bounded a) : (a.map List.length).sum ≤ 32768 := by
  have small : (a.map List.length).sum ≤ a.length * 512 := by
    induction a with
    | nil => simp
    | cons r rs ih =>
      simp only [Bounded,List.length_cons,List.forall_mem_cons] at h
      have := ih ⟨by omega,h.2.2⟩
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have := h.1
  omega

theorem validPacket {xs : List Scalar} (len : xs.length ≤ 64) (ok : ∀ z ∈ xs, Valid z) :
    retain (xs.map encode) := by
  apply retained.mpr
  refine ⟨by simpa only [List.length_map] using len,?_⟩
  intro r mem
  obtain ⟨z,h,rfl⟩ := List.mem_map.mp mem
  exact Nat.le_trans (CodeC10InputRecord.bounds (ok z h)).2.2 (by decide)

theorem selected : read a i t = some x ↔
    a[i]? = some (encode x) ∧ t = tag x.kind ∧ Valid x := by
  simp only [read,bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨k,h,b,get,z,ok,endEq⟩
    split at endEq
    · rename_i eq
      cases Option.some.inj endEq
      obtain ⟨valid,rfl⟩ := CodeC10InputRecord.exact.mp ok
      exact ⟨get,eq.symm ▸ CodeC10InputRecord.requested.mp h,valid⟩
    · contradiction
  · rintro ⟨get,rfl,ok⟩
    exact ⟨x.kind,(CodeC10InputRecord.tagged _).1,_,get,x,
      CodeC10InputRecord.exact.mpr ⟨ok,rfl⟩,ite_eq_left rfl⟩

theorem indices (bound : Bounded a) (hit : read a i t = some x) : i < 64 ∧ t < 3 := by
  obtain ⟨get,rfl,_⟩ := selected.mp hit
  exact ⟨Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp get).choose bound.1,
    (CodeC10InputRecord.tagged _).2⟩

theorem independent (h : a[i]? = b[i]?) : read a i t = read b i t := by
  simp only [read,h]

theorem rel (h : Alike a b) (i t : Nat) :
    Option.Rel (fun x y => width x = width y) (read a i t) (read b i t) := by
  have eq := h i t
  cases l : read a i t <;> cases r : read b i t <;>
    simp only [l,r,Option.map_none,Option.map_some,Option.some.injEq] at eq
  · exact .none
  · contradiction
  · contradiction
  · exact .some eq

theorem substitute (ok : Valid x) (other : Valid y) (same : x.kind = y.kind)
    (len : width x = width y) (tail : Alike a b) : Alike (encode x :: a) (encode y :: b) := by
  intro i t
  cases i with
  | succ i => exact tail i t
  | zero =>
    have one := (CodeC10InputRecord.exact (x := x)).mpr ⟨ok,rfl⟩
    have two := (CodeC10InputRecord.exact (x := y)).mpr ⟨other,rfl⟩
    simp only [read,List.getElem?_cons_zero,bind,Option.bind_some,one,two,same]
    cases kind t <;> simp only [Option.bind_none,Option.bind_some]
    split <;> simp [len]

end SoraSwap.CodeC10InputTransport
