/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaDisclosure
import SoraSwap.CodeRwaFinality

/-! What the public views promise across arbitrary compiled calls,
and how a successful settlement realizes that promise on the ledger. -/
namespace SoraSwap.CodeRwaPublishedTerms
open CodeRwaRead (read answer publicData Accurate Windows)
open CodeRwaDirectory (Directory config)
open CodeRwaFinality (Run)
open CodeRwaShared (execute layout posted)
open CodeRwaSelect (Encoding)
open CodePolicy (Loaded)
open Redemption.Projection (quote)

variable {n m v : Nat} {x : Loaded} {protect : Bool} {d f t : Directory n m v}
  {z : Encoding} {k : Fin v} {a : Fin n} {slot q : Nat} {i : Fin m}
  {auth : Ledger.Admit n} {w y : Windows v}

theorem fixed (ok : CodeRwaViews.Checked x) (fits : layout z d k (.request i q 0))
    (opened : execute x.file z auth d k a slot (.request i q 0) = some f)
    (later : Run x protect f t) (stored : Accurate t w) :
    ∃ b h, d.markets k = some b ∧ (h = 1 ∨ h = 2 ∨ h = 3) ∧
      let payment := quote (config d b) q b.price
      0 < payment ∧ read x.file t w (.terms i) = some [b.price,payment,slot+b.window] ∧
      read x.file t w (.state i) = some [1,q,payment,h] := by
  rw [posted ok.writers fits] at opened
  obtain ⟨b,_,hit,_,_,_,_,positive,row,_⟩ := CodeRwaHistory.requested opened
  obtain ⟨h,kept,step⟩ := (later.history ok.writers).saved row
  refine ⟨b,h,hit,step.imp_right And.right,positive,?_,?_⟩ <;>
    simp [CodeRwaRead.exact ok stored,answer,publicData,kept,CodeRwaRead.summarize]

theorem paid (ok : CodeRwaViews.Checked x) (stored : Accurate d w)
    (fits : layout z d k (.settle i))
    (ran : execute x.file z auth d k a slot (.settle i) = some f)
    (later : Run x protect f t) (now : Accurate t y) :
    ∃ j b r, d.markets j = some b ∧ d.rows i = some (j,r) ∧ a = b.controller ∧
      read x.file d w (.terms i) = some [r.price,r.payout,r.deadline] ∧
      read x.file d w (.state i) = some [1,r.shares,r.payout,1] ∧
      slot ≤ r.deadline ∧
      Ledger.run auth d.ledger [⟨b.nav,.transfer a r.owner r.payout⟩,
        ⟨b.share,.transfer d.custody a r.shares⟩] = some f.ledger ∧
      read x.file t y (.terms i) = read x.file d w (.terms i) ∧
      read x.file t y (.state i) = some [1,r.shares,r.payout,2] := by
  rw [posted ok.writers fits] at ran
  obtain ⟨j,b,_,r,hit,_,row,actor,active,timely,settled,_,_,moved⟩ := CodeRwaHistory.settled ran
  obtain ⟨status,kept,step⟩ := (later.history ok.writers).saved settled
  have done : status = 2 := by simpa using step
  subst a
  refine ⟨j,b,r,hit,row,rfl,?_,?_,timely,moved,?_,?_⟩ <;>
    simp [CodeRwaRead.exact ok stored,CodeRwaRead.exact ok now,answer,publicData,
      row,kept,CodeRwaRead.summarize,active,done]

theorem refunded (ok : CodeRwaViews.Checked x) (fits : layout z d k (.cancel i))
    (ran : execute x.file z auth d k a slot (.cancel i) = some f)
    (later : Run x protect f t) (now : Accurate t y) :
    ∃ j b r, d.markets j = some b ∧ d.rows i = some (j,r) ∧ a = r.owner ∧
      Ledger.step auth d.ledger ⟨b.share,.transfer d.custody a r.shares⟩ = some f.ledger ∧
      read x.file t y (.terms i) = some [r.price,r.payout,r.deadline] ∧
      read x.file t y (.state i) = some [1,r.shares,r.payout,3] := by
  rw [posted ok.writers fits] at ran
  obtain ⟨j,b,_,r,hit,_,row,_,owner,closed,_,_,moved⟩ := CodeRwaHistory.cancelled ran
  obtain ⟨status,kept,step⟩ := (later.history ok.writers).saved closed
  have done : status = 3 := by simpa using step
  subst a
  refine ⟨j,b,r,hit,row,rfl,moved,?_,?_⟩ <;>
    simp [CodeRwaRead.exact ok now,answer,publicData,kept,CodeRwaRead.summarize,done]

end SoraSwap.CodeRwaPublishedTerms
