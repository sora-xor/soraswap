/- SPDX-License-Identifier: Apache-2.0 -/
import NativeSeriesCursor
import NativeSeriesExample

/-!
The funding example resumed without reloading the first packet. The
second packet has no posted operations. Its observation alone can
invalidate a previously successful result.
-/
namespace SoraSwap.NativeSeriesReplay
open NativeSeries (Settings Packet packets audit)
open NativeSeriesCursor (Cursor run advance empty extend remember saved run_eq)
open NativeSeriesExample (settings fund later blank)
open NativePolicyExample (opening)
open NativeCompact (Record)
open SignedFunding (start unit root)
open PermitFunding (people)
open AssetAccess (Entry)
open AssetPath (Rule)

variable {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}

theorem pair {n : Nat} {d : Settings n} {a b c : Packet n} {x y : Record} {maximum : Nat}
    (first : audit table fs d maximum [a] = some [x])
    (both : audit table fs d maximum [a,b] = some [x,y])
    (bad : audit table fs d maximum [a,c] = none) :
    advance table fs d maximum empty a = some (remember [a],x) ∧
    advance table fs d maximum (remember [a]) b = some (remember [a,b],y) ∧
    advance table fs d maximum (remember [a]) c = none := by
  have step : run table fs d maximum [a] = some (remember [a],[x]) := by
    rw [run_eq,saved,first]; rfl
  have yes : extend table fs d maximum (run table fs d maximum [a]) b =
      some (remember [a,b],[x,y]) := by
    change run table fs d maximum [a,b] = _
    rw [run_eq,saved,both]; rfl
  have no : extend table fs d maximum (run table fs d maximum [a]) c = none := by
    change run table fs d maximum [a,c] = _
    rw [run_eq,saved,bad]; rfl
  rw [step] at yes no
  constructor
  · cases h : advance table fs d maximum empty a <;>
      simp [run,extend,h] at step
    exact congrArg some (Prod.ext step.1 step.2)
  constructor
  · cases h : advance table fs d maximum (remember [a]) b <;>
      simp [extend,h] at yes
    exact congrArg some (Prod.ext yes.1 yes.2)
  · cases h : advance table fs d maximum (remember [a]) c <;>
      simp [extend,h] at no ⊢

def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out,
    ∀ k v h, ∃ z, ∀ v' h' pad k',
      let d := settings v' h' pad
      let a := fund e k v h z
      let b := later k' v' h' z
      let first := a.packet table d start opening
      let next := fun leak => (b leak).packet table d (MultiSigner.ledger start a.steps) z
      advance table fs d unit empty first = some (remember [first],out) ∧
      advance table fs d unit (remember [first]) (next false) =
        some (remember [first,next false],blank) ∧
      advance table fs d unit (remember [first]) (next true) = none ∧
      NativeSeriesProof.Report entries table fs d start opening [a,b false] z [out,blank] unit

theorem verified (prior : NativeSeriesExample.Example entries table fs)
    (full : NativeSeriesProof.Checked entries table fs) : Example entries table fs := by
  obtain ⟨initial,safe,e,mem,name,out,_,each⟩ := prior
  refine ⟨e,mem,name,out,?_⟩
  intro k v h
  obtain ⟨z,test⟩ := each k v h
  refine ⟨z,?_⟩
  intro v' h' pad k'
  let d := settings v' h' pad
  let a := fund e k v h z
  let b := later k' v' h' z
  let next := fun leak => (b leak).packet table d (MultiSigner.ledger start a.steps) z
  obtain ⟨_,first,_,_,checks⟩ := test v' h' pad
  obtain ⟨localRuns,both,_,_,bad⟩ := checks k'
  obtain ⟨startOK,pass,refused⟩ := pair (a := a.packet table d start opening)
    (b := next false) (c := next true) first both (bad unit)
  exact ⟨startOK,pass,refused,full d start opening [a,b false] z [out,blank] unit
    (fun _ _ _ _ _ => rfl) (fun _ => rfl) initial safe (localRuns false).1 both⟩

end SoraSwap.NativeSeriesReplay
