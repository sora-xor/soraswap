/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginStorage
import SoraSwap.CodeMarginMulti

/-! The typed write fold and the payment admission refer to the same
execution. A failed preview is never installed, even after staged edits. -/
namespace SoraSwap.CodeMarginPersist
open CodeMarginBook (Book)
open CodeMarginRouting (Directory Stable Request Registration opening frame target)
open CodeMarginStorage (Canonical store after)
open CodeMarginRuntime (inspect preview)
open CodeMarginDecode (parse writes decoded)
open CodeMarginExecution (Proposal resolve write)
open CodeMarginSelect (select input base)
open CodeMarginRegistry (save add)
open CodePolicy (Loaded)

variable {n m k : Nat} {x : Loaded} {f : CodeMarginSelect.Frame n}
  {b t : Book n m k} {d : Directory} {r : Request n m k}

def Recorded (file : CodeImage.File) (f : CodeMarginSelect.Frame n) (p : Proposal n) :=
  ∃ result raw, inspect file f = some result ∧ parse result = some raw ∧
    resolve f raw = some p ∧ store f (writes result.log) = some (after f raw.edit p.change)

theorem replay (ok : CodeMarginImage.Checked x) (canonical : Canonical f)
    {p : Proposal n} (hit : preview x.file f = some p) : Recorded x.file f p := by
  obtain ⟨raw,parsed,got⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨result,seen,read⟩ := Option.bind_eq_some_iff.mp parsed
  refine ⟨result,raw,seen,read,got,?_⟩
  rw [CodeMarginRuntime.actual ok] at seen
  cases seen
  exact CodeMarginStorage.staged canonical read got

theorem listed (stable : Stable d b) {c : MarginExecution.Config n}
    (hit : b.markets (target b r) = some c) : Canonical (frame d b r c) := by
  have unit := (stable _ _ hit).2
  have rate : (b.rates (target b r)).isSome = false → b.rate (target b r) = 500 * Markets.Margin.S := by
    simp [CodeMarginBook.Book.rate]
    intro h
    simp [h]
  have scale : (d.digits c.asset).isSome = false → c.tick = 1 := by
    intro h
    simp at h
    rw [unit,CodeMarginSelect.tick,h]
    rfl
  simp at rate scale
  cases meth : r.method with
  | penalty => simp [Canonical,frame,input,CodeMarginRouting.attempt,base,meth]
  | account call =>
    cases call <;> simp [Canonical,frame,input,CodeMarginRouting.attempt,base,meth,CodeMarginRouting.state]
    exact ⟨rate,scale⟩

theorem committed (ok : CodeMarginImage.Checked x) (stable : Stable d b)
    (hit : CodeMarginMulti.execute x.file d b (.call r) = some t) :
    ∃ c, ∃ s : MarginExecution.State n m, ∃ p : Proposal n,
      b.markets (target b r) = some c ∧ Recorded x.file (frame d b r c) p ∧
      Ledger.run r.auth b.ledger p.ops = some s.ledger ∧
      CodeMarginPosting.post (CodeMarginRouting.state b (target b r))
        (CodeMarginRouting.attempt d b r c) p = some s ∧ t = save b r s := by
  obtain ⟨c,s,p,found,_,seen,paid,post,eq⟩ := CodeMarginMulti.committed ok hit
  exact ⟨c,s,p,found,replay ok (listed stable found) seen,paid,post,eq⟩

theorem registered (ok : CodeMarginImage.Checked x) {o : Registration n k}
    (hit : CodeMarginMulti.execute x.file d b (.register o) = some t) :
    o.admin = true ∧ b.markets o.market = none ∧
    Recorded x.file (opening d b o) ⟨.register (CodeMarginRouting.config d o),[],none⟩ ∧
    t = add b o.market (CodeMarginRouting.config d o) := by
  rw [CodeMarginMulti.equivalent ok] at hit
  obtain ⟨admin,free,valid,eq⟩ := CodeMarginRegistry.registered.mp hit
  refine ⟨admin,free,replay ok (by simp [Canonical,opening]) ?_,eq⟩
  rw [CodeMarginRuntime.planned ok]
  exact (CodeMarginRouting.opened _ _ _).mpr ⟨free,valid⟩

end SoraSwap.CodeMarginPersist
