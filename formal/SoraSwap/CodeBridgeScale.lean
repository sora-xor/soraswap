/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBridgeReceipt
import SoraSwap.LedgerScale

/-! Amount alignment and supply capacity are checked on the actual
packet before committing its associated storage edits. A vault retirement
has no packet and therefore needs separate custody assumptions. -/
namespace SoraSwap.CodeBridgeScale
open CodePolicy (Loaded)
open CodeBridgeSelect (Registration Encoding)
open CodeBridgeHistory (Attempt packets)
open CodeBridgeBatch (run)
open LedgerScale (Safe AtScale checked amount)
open Ledger (Admit Op Asset)
open Settlement (Registry Controls State Call operation effect)

variable {n : Nat} {sc : Asset → Nat} {l u : Ledger.State n} {auth : Admit n}
  {o : Option (Op n)} {x : Loaded} {c : Registry n} {p : Controls n}
  {s t : State n} {e : Call n} {z : Encoding}

def Precise (sc : Asset → Nat) (o : Option (Op n)) :=
  ∀ a ∈ o.toList, AtScale (sc a.asset) (amount a.action)

theorem effect_iff (safe : Safe sc l) :
    effect (checked sc auth) l o = some u ↔
      effect auth l o = some u ∧ Precise sc o ∧ Safe sc u := by
  cases o with
  | none => simp [effect,Precise]; intro h; exact h ▸ safe
  | some a => simpa [effect,Precise] using
      (LedgerScale.checked_step (auth := auth) (o := a) (t := u) safe)

theorem relay (ok : CodeBridgeImage.Checked x) (safe : Safe sc s.ledger) :
    CodeBridgeCommit.execute x.file z c p (checked sc auth) s e = some t ↔
      CodeBridgeCommit.execute x.file z c p auth s e = some t ∧
        Precise sc (operation c e) ∧ Safe sc t.ledger := by
  constructor
  · intro paid
    obtain ⟨allow,_,moved,saved,_⟩ := CodeBridgeCommit.applied ok paid
    obtain ⟨ordinary,scale,last⟩ := (effect_iff safe).mp moved
    refine ⟨?_,scale,last⟩
    rw [CodeBridgeCommit.posted ok,Settlement.settle,ite_eq_left allow,ordinary,
      Option.map_some,← saved]
  · rintro ⟨paid,scale,last⟩
    obtain ⟨allow,_,moved,saved,_⟩ := CodeBridgeCommit.applied ok paid
    have check := (effect_iff safe).mpr ⟨moved,scale,last⟩
    rw [CodeBridgeCommit.posted ok,Settlement.settle,ite_eq_left allow,check,
      Option.map_some,← saved]

theorem listing (ok : CodeBridgeImage.Checked x) {b d : BridgeCustody.Book n} {r : Registration n}
    (safe : Safe sc b.ledger) :
    CodeBridgeListing.execute x.file (checked sc auth) b r = some d ↔
      CodeBridgeListing.execute x.file auth b r = some d ∧
      Precise sc (CodeBridgeListing.fee r) ∧ Safe sc d.ledger := by
  simp only [CodeBridgeListing.execute,CodeBridgeListing.proposed ok]
  split
  · simp only [Option.bind_some,CodeBridgeDecode.post,CodeBridgePost.listed,Option.map_map,
      Option.map_eq_some_iff,Function.comp_apply,effect_iff safe]
    constructor
    · rintro ⟨out,⟨paid,scale,last⟩,rfl⟩
      exact ⟨⟨out,paid,rfl⟩,scale,last⟩
    · rintro ⟨⟨out,paid,rfl⟩,scale,last⟩
      exact ⟨out,⟨paid,scale,last⟩,rfl⟩
  · simp

def enforce (sc : Asset → Nat) (a : Encoding × Attempt n) :=
  (a.1,{a.2 with auth := checked sc a.2.auth})

theorem batch (ok : CodeBridgeImage.Checked x) (safe : Safe sc s.ledger)
    (xs : List (Encoding × Attempt n)) :
    let out := run x.file c s (xs.map (enforce sc))
    Safe sc out.1.ledger ∧ ∀ a ∈ packets c out.2, AtScale (sc a.asset) (amount a.action) := by
  induction xs generalizing s with
  | nil => exact ⟨safe,by simp [run,packets]⟩
  | cons a xs ih =>
    rcases a with ⟨z,a⟩
    simp only [List.map_cons,enforce,run]
    cases hit : CodeBridgeCommit.execute x.file z c a.controls (checked sc a.auth) s a.call with
    | none => exact ih safe
    | some u =>
      obtain ⟨_,scaled,last⟩ := (relay ok safe).mp hit
      obtain ⟨closed,each⟩ := ih last
      refine ⟨closed,?_⟩
      simp only [packets,List.filterMap_cons]
      cases eq : operation c a.call with
      | none => exact each
      | some op =>
        intro b mem
        rcases List.mem_cons.mp mem with h | h
        · subst b
          exact scaled _ (by simp [eq])
        · exact each b h

end SoraSwap.CodeBridgeScale
