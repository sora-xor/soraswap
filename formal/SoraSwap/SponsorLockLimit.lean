/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SponsorVault

/-! A representable final total does not guarantee representable
intermediate totals. Characterize successful scans by the validity
of all reads and the mathematical sum at every storage prefix. -/
namespace SoraSwap.SponsorLockLimit

open SponsorLocks (Key Row Rows Usage Valid live spent remaining value total add scan locked)
open FeeDecimal (Fits fits_iff)
open SponsorMandate (Call Context)
open SponsorVault (release)

def Prefixes (k : Key) (u : Usage) (acc : Nat) (xs : Rows) :=
  ∀ before after, xs = before ++ after → Fits (acc + total k u before)

def Sound (k : Key) (u : Usage) (xs : Rows) :=
  (∀ r ∈ xs, Valid k u r) ∧ Prefixes k u 0 xs

variable {k : Key} {u : Usage} {acc v w : Nat} {r : Option Row} {xs : Rows}

theorem right (fit : Fits acc) :
    add k u acc r = some v ↔
      Valid k u r ∧ Fits v ∧ v = acc + remaining k u r := by
  cases r with
  | none => simp [add,Valid]
  | some x =>
    by_cases h : live k x
    · cases e : value (u.executed x.id) <;> cases s : value (u.settled x.id) <;>
        simp [add,h,e,s,Valid,spent,remaining,fits_iff] <;> grind
    · simp [add,h,Valid,remaining]; grind

theorem head : Prefixes k u acc (r :: xs) ↔
    Fits acc ∧ Prefixes k u (acc + remaining k u r) xs := by
  constructor
  · intro checks
    refine ⟨by simpa [total] using checks [] (r :: xs) rfl,?_⟩
    intro before after split
    simpa [total,Nat.add_assoc] using checks (r :: before) after (by simp [split])
  · rintro ⟨fit,rest⟩ before after eq
    cases before with
    | nil => simpa [total]
    | cons y ys =>
      obtain ⟨rfl,tail⟩ := List.cons.inj eq
      simpa [total,Nat.add_assoc] using rest ys after tail

theorem first (checks : Prefixes k u acc xs) : Fits acc := by
  simpa [total] using checks [] xs rfl

theorem iff_scan (fit : Fits acc) :
    scan k u acc xs = some v ↔
      (∀ r ∈ xs, Valid k u r) ∧ Prefixes k u acc xs ∧ v = acc + total k u xs := by
  induction xs generalizing acc with
  | nil => simp [scan,total,Prefixes,fit,eq_comm]
  | cons r rs ih =>
    change (add k u acc r).bind (fun n => scan k u n rs) = some v ↔ _
    rw [Option.bind_eq_some_iff,List.forall_mem_cons,head]
    constructor
    · rintro ⟨mid,step,tail⟩
      obtain ⟨valid,bound,rfl⟩ := (right fit).mp step
      obtain ⟨all,checks,eq⟩ := (ih bound).mp tail
      exact ⟨⟨valid,all⟩,⟨fit,checks⟩,by simpa [total,Nat.add_assoc] using eq⟩
    · rintro ⟨⟨valid,all⟩,⟨_,checks⟩,eq⟩
      have bound := first checks
      exact ⟨_,(right fit).mpr ⟨valid,bound,rfl⟩,
        (ih bound).mpr ⟨all,checks,by simpa [total,Nat.add_assoc] using eq⟩⟩

set_option exponentiation.threshold 512 in
theorem complete : locked k u xs = some v ↔ Sound k u xs ∧ v = total k u xs := by
  have zero : Fits 0 := ⟨0,by decide,0,Nat.pow_pos (by decide),by simp⟩
  simp [locked,iff_scan zero,Sound,and_assoc]

theorem withdrawal {n : Nat} {h : Context n} {c : Call} :
    release h c v = some w ↔
      0 < v ∧ w + c.amount = v ∧ Fits w ∧ Sound c.key h.usage h.leases ∧
        c.amount + total c.key h.usage h.leases ≤ v := by
  rw [SponsorVault.releases]
  simp only [complete]
  constructor
  · rintro ⟨pos,eq,fit,_,⟨safe,rfl⟩,room⟩
    exact ⟨pos,eq,fit,safe,by omega⟩
  · rintro ⟨pos,eq,fit,safe,room⟩
    exact ⟨pos,eq,fit,_,⟨safe,rfl⟩,by omega⟩

end SoraSwap.SponsorLockLimit
