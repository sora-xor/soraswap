/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaShared

/-!
Arbitrary interleavings of compiled calls across markets. Custody is
aggregated by asset, even for markets reporting the same share token.
No-repeat and frozen terms do not require the actor separation premise.
-/
namespace SoraSwap.CodeRwaFinality
open CodePolicy (Loaded)
open CodeRwaSelect (Encoding)
open CodeRwaShared (issue layout execute commit issued posted committed)
open CodeRwaDirectory (Directory Valid Protected config reserved)
open Redemption (Action)
open Redemption.Projection (quote)

variable {n m v : Nat}

inductive Run (x : Loaded) (protect : Bool) : Directory n m v → Directory n m v → Prop where
  | start (d) : Run x protect d d
  | add {d f t} {k a share nav tick price total} (prior : Run x protect d f)
      (outcome : (issue x.file f k a share nav tick price total).getD f = t) :
      Run x protect d t
  | attempt {d f} {z : Encoding} (prior : Run x protect d f)
      (auth : Ledger.Admit n) (k : Fin v) (a : Fin n) (slot : Nat) (op : Action m)
      (fits : layout z f k op) (safe : protect = true → Protected f k a op) :
      Run x protect d (commit x.file z auth f k a slot op)

variable {x : Loaded} {protect : Bool} {z y : Encoding}
  {d f t u : Directory n m v} {auth : Ledger.Admit n}
  {k j : Fin v} {a : Fin n} {slot : Nat} {op : Action m} {i : Fin m}

theorem Run.history (later : Run x protect d f) (ok : CodeRwaImage.Checked x) :
    CodeRwaHistory.History protect d f := by
  induction later with
  | start => exact .start _
  | @add f t k a share nav tick price total _ out prior =>
    rw [issued ok] at out
    cases added : CodeRwaDirectory.issue f k a share nav tick price total with
    | none =>
      rw [added] at out
      cases out
      exact prior
    | some w =>
      rw [added] at out
      cases out
      exact prior.register added
  | attempt _ auth k a slot op fits safe prior =>
    rw [committed ok fits]
    exact prior.call auth k a slot op safe

theorem backing (ok : CodeRwaImage.Checked x) (later : Run x true d f) (initial : Valid d) :
    Valid f ∧ ∀ coin, reserved f coin ≤ f.ledger.balance coin f.custody := by
  have valid := (later.history ok).valid initial
  exact ⟨valid,valid.held⟩

theorem original {q openedAt : Nat} {owner : Fin n} {grant : Ledger.Admit n}
    (ok : CodeRwaImage.Checked x) (first : layout z d j (.request i q 0))
    (opened : execute x.file z grant d j owner openedAt (.request i q 0) = some f)
    (later : Run x protect f t) (last : layout y t k (.settle i))
    (paid : execute x.file y auth t k a slot (.settle i) = some u) :
    ∃ w, d.markets j = some w ∧ a = w.controller ∧ slot ≤ openedAt + w.window ∧
      let amount := quote (config d w) q w.price
      0 < amount ∧ amount * 10^28 ≤ q * w.price ∧
      q * w.price < (amount + w.tick) * 10^28 ∧ w.tick ∣ amount ∧
      u.rows i = some (j,⟨owner,q,w.price,amount,openedAt + w.window,2⟩) ∧
      Ledger.run auth t.ledger [⟨w.nav,.transfer w.controller owner amount⟩,
        ⟨w.share,.transfer d.custody w.controller q⟩] = some u.ledger := by
  rw [posted ok first] at opened
  rw [posted ok last] at paid
  obtain ⟨w,hit,controller,deadline,positive,bounds,row,batch⟩ :=
    CodeRwaHistory.original opened (later.history ok) paid
  have precision : CodeRwaSelect.unit z = w.tick := (first.2 w hit).1
  obtain ⟨lo,hi,multiple⟩ := bounds (precision ▸ CodeRwaSelect.positive z)
  exact ⟨w,hit,controller,deadline,positive,lo,hi,multiple,row,batch⟩

theorem finality (ok : CodeRwaImage.Checked x)
    (closed : (layout z d k (.settle i) ∧ execute x.file z auth d k a slot (.settle i) = some f) ∨
      (layout z d k (.cancel i) ∧ execute x.file z auth d k a slot (.cancel i) = some f))
    (later : Run x protect f t) (grant : Ledger.Admit n) (next : Fin v) (who : Fin n) (now q : Nat)
    {p b r : Encoding} (request : layout p t next (.request i q 0))
    (settle : layout b t next (.settle i)) (cancel : layout r t next (.cancel i)) :
    execute x.file p grant t next who now (.request i q 0) = none ∧
    execute x.file b grant t next who now (.settle i) = none ∧
    execute x.file r grant t next who now (.cancel i) = none := by
  rw [posted ok request,posted ok settle,posted ok cancel]
  apply CodeRwaHistory.finality (auth := auth) (d := d) (k := k) (actor := a) (slot := slot)
    _ (later.history ok) grant next who now q
  exact closed.imp (fun ⟨h,ran⟩ => (posted ok h).symm.trans ran)
    (fun ⟨h,ran⟩ => (posted ok h).symm.trans ran)

end SoraSwap.CodeRwaFinality
