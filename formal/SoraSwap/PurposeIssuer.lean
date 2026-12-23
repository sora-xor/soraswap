/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PurposeLink

/-! The one-time issuance event identifies the actual minting subject.
This can differ from the owner who registered the definition. Count the
preceding monetary operations only, while replaying registration as well. -/
namespace SoraSwap.PurposeIssuer
open Ledger (Op State Admit step run)
open AssetEmission (Rules)
open PurposeFrames (Instruction)
open QuantityTape (count)
open QuantityFact (monetary)
open PurposeEffect (parts)
open PurposeGroup (rows expand)

variable {n : Nat}

def closes (s : State n) (o : Op n) :=
  match o.action with
  | .mint .. => decide (s.policy o.asset = Ledger.Policy.once)
  | _ => false

def check (r : Rules n) (auth : Admit n) (xs : List Instruction)
    (s : State n) (j : Nat) : List (Op n) → Bool
  | [] => true
  | o :: ops =>
    match step auth s o with
    | none => false
    | some t =>
      (!closes s o || xs[j]?.any (fun x => decide (x.subject = r.issuer o.asset))) &&
      check r auth xs t (if monetary o then j+1 else j) ops

variable {s t : State n} {r : Rules n} {auth : Admit n} {j : Nat}
  {left right : List (Op n)} {o : Op n} {x : Instruction} {xs : List Instruction}

theorem locate (ok : check r auth xs s j (left ++ o :: right) = true)
    (prior : run auth s left = some t) (closed : closes t o = true)
    (hit : xs[j + count left]? = some x) : x.subject = r.issuer o.asset := by
  induction left generalizing s j with
  | nil =>
    cases Option.some.inj prior
    simp only [count,List.filter_nil,List.length_nil,Nat.add_zero] at hit
    simp only [List.nil_append,check] at ok
    split at ok <;> try contradiction
    simpa [closed,hit] using (Bool.and_eq_true_iff.mp ok).1
  | cons a rest ih =>
    obtain ⟨u,ran,more⟩ := Option.bind_eq_some_iff.mp prior
    rw [List.cons_append,check,ran] at ok
    apply ih (Bool.and_eq_true_iff.mp ok).2 more
    cases yes : monetary a <;>
      simpa [count,yes,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hit

theorem position (ok : check r auth xs s 0 (left ++ o :: right) = true)
    (prior : run auth s left = some t) (closed : closes t o = true)
    (hit : xs[count left]? = some x) : x.subject = r.issuer o.asset :=
  locate ok prior closed (by simpa using hit)

theorem size (single : ∀ y ∈ xs, (parts y).length = 1) :
    (rows xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons y rest ih =>
    have one := single y List.mem_cons_self
    rw [PurposeGroup.cons,List.length_append,expand,List.length_map,one,
      ih (fun z h => single _ (List.mem_cons_of_mem _ h)),List.length_cons,Nat.add_comm]

theorem direct {fs : List (QuantityFact.Fact StateRoot.Bytes)} {raw : QuantityFact.Fact StateRoot.Bytes}
    (single : ∀ y ∈ xs, (parts y).length = 1) (ok : PurposeGroup.check xs fs = true)
    (hit : xs[j]? = some x) (effect : fs[j]? = some raw) :
    parts x = [PurposeEffect.extract raw] ∧
    raw.grant.authority = QuantityAuthority.digest x.subject ∧
    raw.grant.context = (PurposeFrames.purpose x).val := by
  obtain ⟨hi,atX⟩ := List.getElem?_eq_some_iff.mp hit
  have split : xs = xs.take j ++ x :: xs.drop (j+1) := by
    rw [← atX,← List.drop_eq_getElem_cons hi,List.take_append_drop]
  have length := single x (List.mem_of_getElem? hit)
  have count : (rows (xs.take j)).length = j := by
    rw [size (fun y h => single y (List.mem_of_mem_take h)),List.length_take_of_le (Nat.le_of_lt hi)]
  obtain ⟨part,one⟩ := List.length_eq_one_iff.mp length
  obtain ⟨_,y,found,matchPart,grant⟩ := PurposeGroup.approved ok split
    (show (parts x)[0]? = some part by simp [one])
  rw [count,Nat.add_zero] at found
  cases Option.some.inj (found.symm.trans effect)
  exact ⟨by rw [one,matchPart],congrArg QuantityFact.Grant.authority grant,
    congrArg QuantityFact.Grant.context grant⟩

end SoraSwap.PurposeIssuer
