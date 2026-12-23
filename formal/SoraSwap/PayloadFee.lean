/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PayloadCharge

/-! The authority-payer branch carries an ordered vector of charge limits and a present gas limit. Digit counts are deliberately erased. -/
namespace SoraSwap.PayloadFee

open CallBudget (Fee Charge SafeQuote)
open NoritoChecksum (Bytes little read)
open CompactField (pack split vector unpack)
open PayloadFields (encode readField Small)
open PayloadCharge (Terms terms Good)

def rows (f : Fee) := f.charges.map terms

def gas (limit : Nat) : Bytes := 1 :: pack (little 8 limit)

def body (limit : Nat) (items : List Bytes) := encode [vector items,gas limit]

def frame (limit : Nat) (items : List Bytes) := little 4 0 ++ pack (body limit items)

def build (limit : Nat) (cs : List Terms) :=
  (cs.mapM PayloadCharge.build).map (frame limit)

def recover (bs : Bytes) :=
  let pair := (split (bs.drop 4)).1
  (read (readField pair 1 |>.drop 2),(unpack (readField pair 0)).map PayloadCharge.restore)

variable {cs : List Terms} {ts : List Bytes} {f : Fee} {limit : Nat} {raw : Bytes}

theorem aligned (ok : ∀ c ∈ cs, Good c) (got : cs.mapM PayloadCharge.build = some ts) :
    ts.length = cs.length ∧ (∀ t ∈ ts, t.length ≤ 118) ∧ ts.map PayloadCharge.restore = cs := by
  induction cs generalizing ts with
  | nil =>
    have e : some [] = some ts := got
    cases e
    exact ⟨rfl,by simp,rfl⟩
  | cons c cs ih =>
    rw [List.mapM_cons] at got
    obtain ⟨t,h,rest⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨items,more,eq⟩ := Option.bind_eq_some_iff.mp rest
    change some (t :: items) = some ts at eq
    cases eq
    obtain ⟨back,small,_⟩ := PayloadCharge.recovered (ok _ List.mem_cons_self) h
    obtain ⟨count,bound,read⟩ := ih (fun _ h => ok _ (List.mem_cons_of_mem c h)) more
    simp only [List.length_cons,count,List.map_cons,back,read,List.forall_mem_cons]
    exact ⟨trivial,⟨small,bound⟩,trivial⟩

theorem size (n : ts.length ≤ 2) (bounds : ∀ t ∈ ts, t.length ≤ 118) :
    (vector ts).length ≤ 246 := by
  have aux (xs : List Bytes) (ok : ∀ t ∈ xs, t.length ≤ 118) :
      (encode xs).length ≤ 119 * xs.length := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons a xs ih =>
      have s := ok _ List.mem_cons_self
      have tail := ih (fun _ h => ok _ (List.mem_cons_of_mem a h))
      have len : (pack a).length = 1 + a.length := by
        rw [pack,List.length_append,CompactField.size,ite_eq_left (by omega)]
      change (pack a ++ encode xs).length ≤ _
      rw [List.length_append,List.length_cons,len]
      omega
  have len := aux ts bounds
  change (little 8 ts.length ++ encode ts).length ≤ _
  rw [List.length_append,NoritoChecksum.length]
  omega

theorem gas_size (n : Nat) : (gas n).length = 10 := by
  simp only [gas,List.length_cons,pack,List.length_append,CompactField.size,NoritoChecksum.length]
  decide

theorem gas_back (ok : limit < 256^8) : read ((gas limit).drop 2) = limit := by
  have h : CompactField.prefixBytes (little 8 limit).length = [8] := by
    rw [NoritoChecksum.length]; rfl
  rw [gas,pack,h]
  exact NoritoChecksum.roundtrip ok

theorem recovered (quote : SafeQuote limit f) (maximum : limit ≤ CallBudget.cap)
    (yes : build f.gas (rows f) = some raw) :
    recover raw = (limit,rows f) ∧ raw.length ≤ 266 := by
  have all : ∀ c ∈ rows f, Good c := by
    intro c mem
    obtain ⟨charge,hit,rfl⟩ := List.mem_map.mp mem
    exact PayloadCharge.good quote _ hit
  obtain ⟨ts,got,rfl⟩ := Option.map_eq_some_iff.mp yes
  obtain ⟨n,bounds,restored⟩ := aligned all got
  have count : ts.length ≤ 2 := by rw [n,rows,List.length_map]; exact quote.2.2.1
  have vec := size count bounds
  have fits : CompactField.Fits ts := ⟨by omega,fun x h => by have z := bounds x h; omega⟩
  have small : Small [vector ts,gas limit] := by simp [Small,gas_size]; omega
  have bound := PayloadFields.limit [vector ts,gas limit]
  simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    gas_size] at bound
  have room : (body limit ts).length ≤ 260 := by unfold body; omega
  have ok : limit < 256^8 := by unfold CallBudget.cap at maximum; omega
  rw [quote.2.1]
  constructor
  · have cut : (frame limit ts).drop 4 = pack (body limit ts) :=
      List.drop_left' (NoritoChecksum.length _ _)
    simp only [recover,cut,IdentifierBody.unpack (show (body limit ts).length < 16384 by omega)]
    simp only [body,PayloadFields.field small (n := 0) (bs := vector ts) rfl,
      PayloadFields.field small (n := 1) (bs := gas limit) rfl,gas_back ok,
      CompactField.restored fits,restored]
  · have h := CompactField.short (body limit ts)
    rw [frame,List.length_append,NoritoChecksum.length]
    omega

end SoraSwap.PayloadFee
