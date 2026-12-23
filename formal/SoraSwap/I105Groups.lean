/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.I105Radix

/-!
The grouped Horner update in AccountIdBytes. Each little-endian group
holds four base-105 digits. The input head and subsequent big-endian
words are processed from most significant to least significant.
-/
namespace SoraSwap.I105Groups

open I105Radix

namespace Projection

def radix : Nat := 105 ^ 4
def wordBase : Nat := 2 ^ 32

def chunks : List UInt8 → List Nat
  | a :: b :: c :: d :: rest => number [a,b,c,d] :: chunks rest
  | _ => []

def words (bs : List UInt8) := number (bs.take 2) :: chunks (bs.drop 2)

def join (group carry : Nat) := (group <<< 32) ||| carry

/-- A word-sized remaining carry takes at most two slots. -/
def finish (carry : Nat) : List Nat :=
  if carry = 0 then [] else if carry < radix then [carry] else [carry % radix,carry / radix]

def pushWord (carry : Nat) : List Nat → List Nat
  | [] => finish carry
  | group :: rest =>
    let v := join group carry
    v % radix :: pushWord (v / radix) rest

def consume (gs : List Nat) (ws : List Nat) :=
  ws.foldl (fun groups w => pushWord w groups) gs

end Projection

open Projection

def magnitude (gs : List Nat) := value radix gs.reverse

structure Represents (gs : List Nat) (x : Nat) : Prop where
  small : ∀ g ∈ gs, g < radix
  exactValue : magnitude gs = x
  minimal : ∀ n, x < radix ^ n → gs.length ≤ n

variable {gs ws : List Nat} {x y carry group : Nat} {bs : List UInt8}

theorem byte_join (b : UInt8) {hi : Nat} (small : hi < 256) :
    ((hi <<< 8) ||| b.toNat) = hi * 256 + b.toNat ∧ hi * 256 + b.toNat < wordBase := by
  have lo : b.toNat < 2 ^ 8 := b.toNat_lt
  rw [← Nat.shiftLeft_add_eq_or_of_lt lo,Nat.shiftLeft_eq]
  exact ⟨rfl,by unfold wordBase; omega⟩

theorem head_eq (a b : UInt8) :
    ((a.toNat <<< 8) ||| b.toNat) = number [a,b] ∧ number [a,b] < 2^32 := by
  have eq : number [a,b] = a.toNat * 256 + b.toNat := by simp [number,value]
  rw [eq]
  exact byte_join b a.toNat_lt

theorem chunks_eq {n : Nat} (size : bs.length = 4*n) :
    (chunks bs).length = n ∧ (∀ w ∈ chunks bs, w < wordBase) ∧
    value wordBase (chunks bs) = number bs := by
  induction n generalizing bs with
  | zero =>
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this,chunks,number,value]
  | succ n ih =>
    match bs with
    | [] | [_] | [_,_] | [_,_,_] => simp only [List.length_cons,List.length_nil] at size; omega
    | a :: b :: c :: d :: rest =>
      simp only [List.length_cons] at size
      have len : rest.length = 4*n := by omega
      obtain ⟨count,small,eq⟩ := ih len
      have packed : number [a,b,c,d] < wordBase := by
        have p := number_lt [a,b,c,d]
        rw [show wordBase = 256^4 by decide]
        exact p
      have append (l r : List UInt8) :
          number (l ++ r) = number l * 256 ^ r.length + number r := by
        simp [number,value_append]
      rw [chunks]
      refine ⟨by simp [count],List.forall_mem_cons.mpr ⟨packed,small⟩,?_⟩
      rw [value,count,eq,show a :: b :: c :: d :: rest = [a,b,c,d] ++ rest from rfl,
        append,len,Nat.pow_mul]
      rfl

theorem input (size : bs.length = 50) :
    (words bs).length = 13 ∧ (∀ w ∈ words bs, w < wordBase) ∧
    value wordBase (words bs) = number bs := by
  obtain ⟨len,small,eq⟩ := chunks_eq (bs := bs.drop 2) (n := 12) (by simp [size])
  have head := number_lt (bs.take 2)
  rw [List.length_take,size] at head
  refine ⟨by simp [words,len],List.forall_mem_cons.mpr ⟨Nat.lt_trans head (by decide),small⟩,?_⟩
  have suffix : (bs.drop 2).length = 48 := by simp [size]
  have split : number bs = number (bs.take 2) * 256^48 + number (bs.drop 2) := by
    have join (l r : List UInt8) :
        number (l ++ r) = number l * 256 ^ r.length + number r := by
      simp [number,value_append]
    have h := join (bs.take 2) (bs.drop 2)
    rw [List.take_append_drop,suffix] at h
    exact h
  rw [words,value,len,eq,split]
  rfl

theorem bounds (g : group < radix) (c : carry < wordBase) :
    join group carry = group * wordBase + carry ∧
    join group carry < 2 ^ 64 ∧ join group carry / radix < wordBase ∧
    join group carry % radix < 2 ^ 32 := by
  rw [join,← Nat.shiftLeft_add_eq_or_of_lt (show carry < 2^32 from c),Nat.shiftLeft_eq]
  unfold wordBase radix at *
  omega

theorem cons_value (g : Nat) (gs : List Nat) :
    magnitude (g :: gs) = g + radix * magnitude gs := by
  simp [magnitude,value_append,value,Nat.mul_comm,Nat.add_comm]

theorem empty : Represents [] 0 :=
  ⟨by simp,rfl,by simp⟩

theorem carry_loop (small : carry < wordBase) :
    (finish carry).length ≤ 2 ∧
    (carry ≠ 0 → finish carry = carry % radix :: finish (carry / radix)) ∧
    carry / radix / radix = 0 := by
  have last : carry / radix / radix = 0 := by unfold wordBase radix at *; omega
  refine ⟨?_,?_,last⟩
  · unfold finish
    split
    · simp
    · split <;> simp
  · intro ne
    by_cases fit : carry < radix
    · simp [finish,ne,fit,Nat.mod_eq_of_lt fit,Nat.div_eq_of_lt fit]
    · have hi : carry / radix ≠ 0 ∧ carry / radix < radix := by
        unfold wordBase radix at *
        omega
      rw [finish,ite_eq_right ne,ite_eq_right fit,finish,ite_eq_right hi.1,ite_eq_left hi.2]

theorem finish_ok (small : carry < wordBase) : Represents (finish carry) carry := by
  unfold finish
  split
  · subst carry; exact empty
  · rename_i nonzero
    split
    · rename_i fits
      refine ⟨by simpa using fits,by simp [magnitude,value],?_⟩
      intro n fit
      cases n with
      | zero => rw [Nat.pow_zero] at fit; omega
      | succ => simp
    · rename_i large
      have h : carry / radix < radix := by unfold wordBase radix at *; omega
      refine ⟨List.forall_mem_cons.mpr ⟨Nat.mod_lt _ (by decide),by simpa using h⟩,?_,?_⟩
      · rw [cons_value]
        have one (a : Nat) : magnitude [a] = a := by simp [magnitude,value]
        rw [one,Nat.mod_add_div]
      · intro n fit
        match n with
        | 0 => rw [Nat.pow_zero] at fit; omega
        | 1 => rw [Nat.pow_one] at fit; contradiction
        | n+2 => simp

theorem push_eq (rep : Represents gs x) (small : carry < wordBase) :
    Represents (pushWord carry gs) (x * wordBase + carry) := by
  induction gs generalizing x carry with
  | nil =>
    have zero : 0 = x := rep.exactValue
    subst x
    simpa [pushWord] using finish_ok small
  | cons g gs ih =>
    have eq := rep.exactValue
    rw [cons_value] at eq
    have tail : Represents gs (magnitude gs) := by
      refine ⟨fun a mem => rep.small a (.tail _ mem),rfl,?_⟩
      intro n fit
      have low := rep.small g (.head _)
      have step := rep.minimal (n+1) (by
        rw [Nat.pow_succ]
        unfold radix at *
        omega)
      simpa using step
    obtain ⟨joined,_,bounded,_⟩ := bounds (rep.small g (.head _)) small
    have next := ih tail bounded
    let t := magnitude gs * wordBase + join g carry / radix
    have result : x * wordBase + carry = join g carry % radix + radix * t := by
      unfold t
      unfold radix wordBase at *
      omega
    rw [pushWord]
    refine ⟨List.forall_mem_cons.mpr ⟨Nat.mod_lt _ (by decide),next.small⟩,?_,?_⟩
    · rw [cons_value,next.exactValue,result]
    · intro n fit
      cases n with
      | zero =>
        have positive := rep.minimal 0
        rw [Nat.pow_zero] at fit
        simp only [List.length_cons,Nat.pow_zero] at positive
        unfold wordBase at *
        omega
      | succ n =>
        have limit : t < radix ^ n := by
          rw [Nat.pow_succ] at fit
          unfold radix at *
          omega
        exact Nat.succ_le_succ (next.minimal n limit)

theorem consume_eq (rep : Represents gs x) (small : ∀ w ∈ ws, w < wordBase) :
    Represents (consume gs ws) (x * wordBase ^ ws.length + value wordBase ws) := by
  induction ws generalizing gs x with
  | nil => simpa [consume,value] using rep
  | cons w ws ih =>
    have next := ih (push_eq rep (small w (.head _))) (fun a mem => small a (.tail _ mem))
    simpa [consume,value,Nat.add_mul,Nat.mul_assoc,Nat.pow_succ',Nat.add_assoc] using next

theorem represented (small : ∀ w ∈ ws, w < wordBase) :
    Represents (consume [] ws) (value wordBase ws) := by
  simpa using consume_eq empty small

theorem capacity (size : bs.length = 50) {left right : List Nat} (atWord : words bs = left ++ right) :
    (consume [] left).length ≤ 15 := by
  obtain ⟨_,small,eq⟩ := input size
  rw [atWord] at small eq
  have rep := represented (ws := left) (fun w h => small w (List.mem_append_left _ h))
  apply rep.minimal
  have limit := number_lt bs
  rw [size] at limit
  rw [value_append] at eq
  have pos : 0 < wordBase ^ right.length := Nat.pow_pos (by decide)
  have le := Nat.mul_le_mul_left (value wordBase left) pos
  rw [Nat.mul_one] at le
  exact Nat.lt_trans (Nat.lt_of_le_of_lt (by omega : value wordBase left ≤ number bs) limit)
    (by decide)

end SoraSwap.I105Groups
