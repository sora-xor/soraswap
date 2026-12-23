/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StateHistory
import SoraSwap.StateOpening

/-! Sufficiency and minimality of opening disclosures. A valid journal
    replays from exactly the keys queried before a local write. -/
namespace SoraSwap.StateReplay
open StateJournal (Event Sparse Image Valid check holds run stage apply needed opening)
open StateOpening (prove openings)
open StatePoint (Store Proof)
open StateRoot (Bytes)

def Covers (s : Sparse) (t : Image) (es : List Event) :=
  ∀ k ∈ needed es, s k = some (t k)

variable {es : List Event} {e : Event} {s : Sparse} {t : Image} {db : Store}

theorem next (known : Covers s t (e :: es)) : Covers (stage s e) (apply t e) es := by
  intro k mem
  cases e with
  | set x _ | delete x =>
    by_cases same : k = x
    · simp [apply,stage,Event.write,StateJournal.update,same]
    · have ok := known k (by simp [needed,mem,same])
      simpa [apply,stage,Event.write,StateJournal.update,same] using ok
  | payment => exact known k mem
  | get x _ | has x _ | len x _ =>
    exact known k (by by_cases same : k = x <;> simp [needed,same,mem])

theorem first (known : Covers s t (e :: es)) (yes : holds t e) : check s e = true := by
  cases e with
  | get k _ | has k _ | len k _ =>
    have hit := known k (by simp [needed])
    simp only [holds] at yes
    simp [check,hit,yes]
  | _ => rfl

theorem replay (known : Covers s t es) (valid : Valid t es) :
    run s es = true := by
  induction es generalizing s t with
  | nil => rfl
  | cons e es ih =>
    have one : holds t e := valid [] e es rfl
    have more : Valid (apply t e) es := StateHistory.portion (before := [e]) valid
    exact Bool.and_eq_true_iff.mpr ⟨first known one,ih (next known) more⟩

theorem supplied (db : Store) (es : List Event) :
    Covers (opening (openings db es)) (StatePoint.read db) es := by
  intro k mem
  have member : k ∈ (openings db es).map Proof.path := by rw [StateOpening.names]; exact mem
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp member
  have yes : ((openings db es).find? fun x => decide (x.path = k)).isSome := by
    rw [List.find?_isSome]
    exact ⟨p,hp,decide_eq_true eq⟩
  obtain ⟨x,h⟩ := Option.isSome_iff_exists.mp yes
  have path := List.find?_some h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
  have hit : q = k := by
    have hy := of_decide_eq_true path
    cases db <;> exact hy
  subst q
  rw [opening,h,Option.map_some,StateOpening.correct]

theorem exact (fits : StatePoint.size db < 2^64)
    (ok : ∀ k ∈ needed es, (prove k db).answer.allowed k = true ∧ (prove k db).valid = true) :
    StateJournal.accepts (StatePoint.commitment db) (openings db es) es = true ↔
      Valid (StatePoint.read db) es := by
  constructor
  · intro pass
    have agreement : StateJournal.Extends (opening (openings db es)) (StatePoint.read db) := by
      intro k v found
      obtain ⟨x,hit,_⟩ := Option.map_eq_some_iff.mp found
      have yes := List.find?_some hit
      have mem : k ∈ (openings db es).map Proof.path :=
        List.mem_map.mpr ⟨x,List.mem_of_find?_eq_some hit,of_decide_eq_true yes⟩
      rw [StateOpening.names] at mem
      exact Option.some.inj ((supplied db es k mem).symm.trans found)
    exact StateJournal.replay agreement (Bool.and_eq_true_iff.mp pass).2
  · intro valid
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (StateOpening.names ..),?_⟩,replay (supplied db es) valid⟩
    apply List.all_eq_true.mpr
    intro p mem
    obtain ⟨k,h,rfl⟩ := List.mem_map.mp mem
    have name : (prove k db).path = k := by cases db <;> rfl
    rw [name]
    exact StateOpening.complete k db fits (ok k h).1 (ok k h).2

theorem discrepancy {ps : List Proof} (fits : StatePoint.size db < 2^64)
    (pass : StateJournal.accepts (StatePoint.commitment db) ps es = true)
    (invalid : ¬ Valid (StatePoint.read db) es) :
    ∃ p ∈ ps, ∃ x ∈ p.frames, ∃ y ∈ StatePoint.trace db p.path, x ≠ y ∧
      (PayloadHash.digest x = PayloadHash.digest y ∨
        DetachedSigning.LastBit (PayloadHash.digest x) (PayloadHash.digest y)) := by
  have conflict : StateJournal.ConflictAt db ps :=
    Classical.byContradiction fun safe => invalid (StateJournal.sound fits pass safe).1
  obtain ⟨p,mem,x,left,y,right,diff,same⟩ := conflict
  exact ⟨p,mem,x,left,y,right,diff,StateRoot.marked_collision same⟩

end SoraSwap.StateReplay
