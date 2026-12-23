/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaRead
import SoraSwap.Privacy

/-!
Exact information available by querying all market and redemption IDs.
Use only the typed public results. No claim of owner anonymity on a
ledger where payments identify both parties.
-/
namespace SoraSwap.CodeRwaDisclosure
open CodeRwaDirectory (Directory)
open CodeRwaRead (Accurate Public Query Windows answer publicData read)
open CodePolicy (Loaded)

variable {n m v : Nat}

theorem recover {u t : Public n m v} (same : ∀ q, answer u q = answer t q) : u = t := by
  have account : u.custody = t.custody := by
    apply Fin.ext
    simpa [answer] using same .subject
  have markets : u.markets = t.markets := by
    funext k
    have market := same (.market k)
    have window := same (.window k)
    cases a : u.markets k with
    | none =>
      cases b : t.markets k
      · rfl
      simp [answer,a,b] at market
    | some s =>
      cases s
      cases b : t.markets k with
      | none => simp [answer,a,b] at market
      | some t' =>
        cases t'
        simp [answer,a,b] at market window
        simp [market,window]
  have tickets : u.tickets = t.tickets := by
    funext i
    have state := same (.state i)
    have terms := same (.terms i)
    cases a : u.tickets i with
    | none =>
      cases b : t.tickets i
      · rfl
      simp [answer,a,b] at state
    | some s =>
      cases s
      cases b : t.tickets i with
      | none => simp [answer,a,b] at state
      | some t' =>
        cases t'
        simp [answer,a,b] at state terms
        simp [state,terms]
  cases u
  cases t
  congr

variable {x : Loaded} {d f : Directory n m v} {w z : Windows v}

theorem boundary (ok : CodeRwaViews.Checked x) (left : Accurate d w) (right : Accurate f z) :
    (∀ q, read x.file d w q = read x.file f z q) ↔ publicData d = publicData f := by
  simp only [CodeRwaRead.exact ok left,CodeRwaRead.exact ok right,Option.some.injEq]
  exact ⟨recover,fun same _ => by rw [same]⟩

theorem independent (ok : CodeRwaViews.Checked x)
    (states : Privacy.Secrets → Directory n m v) (windows : Privacy.Secrets → Windows v)
    (fits : ∀ i, Accurate (states i) (windows i))
    (same : ∀ i j, publicData (states i) = publicData (states j)) :
    ∀ i j q, read x.file (states i) (windows i) q = read x.file (states j) (windows j) q :=
  fun i j => (boundary ok (fits i) (fits j)).mpr (same i j)

/-- Changing account identifiers, ledger contents, assets, ticks,
custody reserves or the stored market binding can preserve all results.
This describes observation only. A valid state may constrain the changes. -/
def change (d : Directory n m v) (l : Ledger.State n)
    (identity : Fin m → Fin n) (binding : Fin m → Fin v)
    (controller : Fin v → Fin n) (share nav tick held : Fin v → Nat) : Directory n m v :=
  {d with
    ledger := l
    markets := fun k => (d.markets k).map fun a =>
      {a with controller := controller k, share := share k, nav := nav k,
              tick := tick k, reserved := held k}
    rows := fun i => (d.rows i).map fun r => (binding i,{r.2 with owner := identity i})}

theorem hidden (ok : CodeRwaViews.Checked x) (fits : Accurate d w)
    (l : Ledger.State n) (identity : Fin m → Fin n) (binding : Fin m → Fin v)
    (controller : Fin v → Fin n) (share nav tick held : Fin v → Nat) (q : Query m v) :
    read x.file (change d l identity binding controller share nav tick held) w q =
      read x.file d w q := by
  have accurate : Accurate (change d l identity binding controller share nav tick held) w := by
    intro k
    rw [fits k]
    cases h : d.markets k <;> simp [change,h]
  apply (boundary ok accurate fits).mpr _ q
  simp [publicData,change,Function.comp_def,CodeRwaRead.summarize]

end SoraSwap.CodeRwaDisclosure
