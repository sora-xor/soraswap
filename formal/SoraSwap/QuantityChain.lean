/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QuantityTape

/-! Successes with nonempty principal batches occupy complete input and
output positions. Empty and failed local attempts advance neither index
nor ledger. Read each tape from that call's actual opening state. -/
namespace SoraSwap.QuantityChain
open StateRoot (Bytes)
open KeyedAssets (Registry)
open QuantityLifecycle (Tables)
open QuantitySource (Entry Directory approved)
open MultiSigner (Call Step ledger)
open SignerTimeline (Population)
open SignerAudit (inputs)
open EffectAudit (batches)
open Ledger (State run commit)

variable {n : Nat} {pop : Population}

def advance (s : State n) : List (Call n) → State n
  | [] => s
  | x :: xs => advance (commit x.inv.auth s x.inv.ops) xs

def check (network : Bytes) (r : Registry n) (b : Tables) (d : Directory) (s : State n) :
    List (Call n) → List Entry → Bool
  | [],[] => true
  | x :: xs,e :: es =>
    match approved d x with
    | none => false
    | some p =>
      QuantityTape.check network r b p e x.inv.auth s x.inv.ops &&
      check network r b d (commit x.inv.auth s x.inv.ops) xs es
  | _,_ => false

variable {network : Bytes} {r : Registry n} {b : Tables} {d : Directory}
  {s t : State n} {bs before after : List (Call n)} {x : Call n} {es : List Entry}
  {xs l tail : List (Step pop n)}

theorem state (s : State n) (xs : List (Step pop n)) :
    advance s (batches s (inputs xs)) = ledger s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | observe event =>
      cases event with
      | send _ a => cases a <;> exact ih s
      | _ => exact ih s
    | invoke x =>
      change advance s (batches s (.invoke x :: inputs ys)) =
        ledger (commit x.inv.auth s x.inv.ops) ys
      simp only [batches,commit]
      cases ran : run x.inv.auth s x.inv.ops with
      | none => exact ih s
      | some t =>
        by_cases empty : x.inv.ops = []
        · rw [empty,run] at ran
          cases ran
          simp [empty,ih]
        · simp [empty,advance,commit,ran,ih]

theorem size (ok : check network r b d s bs es = true) : bs.length = es.length := by
  induction bs generalizing s es with
  | nil => cases es <;> simp_all [check]
  | cons x rest ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      rw [check] at ok
      split at ok <;> try contradiction
      exact congrArg Nat.succ (ih (Bool.and_eq_true_iff.mp ok).2)

theorem locate (ok : check network r b d s (before ++ x :: after) es = true) :
    ∃ e p, es[before.length]? = some e ∧ approved d x = some p ∧
      QuantityTape.check network r b p e x.inv.auth (advance s before) x.inv.ops = true := by
  induction before generalizing s es with
  | nil =>
    cases es with
    | nil => contradiction
    | cons e es =>
      simp only [List.nil_append,check] at ok
      split at ok <;> try contradiction
      exact ⟨e,_,rfl,by assumption,(Bool.and_eq_true_iff.mp ok).1⟩
  | cons w rest ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      simp only [List.cons_append,check] at ok
      split at ok <;> try contradiction
      obtain ⟨y,p,hit,tag,body⟩ := ih (Bool.and_eq_true_iff.mp ok).2
      exact ⟨y,p,hit,tag,body⟩

theorem split (part : xs = l ++ .invoke x :: tail)
    (ran : run x.inv.auth (ledger s l) x.inv.ops = some t) (active : x.inv.ops ≠ []) :
    batches s (inputs xs) = batches s (inputs l) ++ x :: batches t (inputs tail) := by
  rw [part,EffectAudit.append]
  change _ ++ batches (ledger s l) (.invoke x :: inputs tail) = _
  simp [batches,ran,active]

theorem atCall (ok : check network r b d s (batches s (inputs xs)) es = true)
    (part : xs = l ++ .invoke x :: tail)
    (ran : run x.inv.auth (ledger s l) x.inv.ops = some t) (active : x.inv.ops ≠ []) :
    let i := (batches s (inputs l)).length
    (batches s (inputs xs))[i]? = some x ∧
    ∃ e p, es[i]? = some e ∧ approved d x = some p ∧
      QuantityTape.check network r b p e x.inv.auth (ledger s l) x.inv.ops = true := by
  rw [split part ran active] at ok ⊢
  exact ⟨by simp,by simpa only [state] using locate ok⟩

theorem all {e : Entry} {i : Nat} (ok : check network r b d s bs es = true)
    (hit : es[i]? = some e) :
    ∃ x p, bs[i]? = some x ∧ approved d x = some p ∧
      QuantityTape.check network r b p e x.inv.auth (advance s (bs.take i)) x.inv.ops = true := by
  have hi : i < bs.length := by rw [size ok]; exact (List.getElem?_eq_some_iff.mp hit).choose
  have part : bs.take i ++ bs[i] :: bs.drop (i+1) = bs := by
    rw [← List.drop_eq_getElem_cons hi,List.take_append_drop]
  have seen := locate (before := bs.take i) (x := bs[i]) (after := bs.drop (i+1))
    (show check network r b d s (bs.take i ++ bs[i] :: bs.drop (i+1)) es = true by rw [part]; exact ok)
  rw [List.length_take_of_le (Nat.le_of_lt hi),hit] at seen
  obtain ⟨y,p,eq,tag,body⟩ := seen
  cases Option.some.inj eq
  exact ⟨_,p,List.getElem?_eq_getElem hi,tag,body⟩

end SoraSwap.QuantityChain
