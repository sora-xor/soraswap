/- SPDX-License-Identifier: Apache-2.0 -/
import NativeLabelTrace
import NativeSeriesExample

/-!
Exercise the concrete client and dictionary on the generated funding
example. A later exposure can invalidate an earlier payment even though
the second record carries no principal. Repeated requests cost once.
-/
namespace SoraSwap.NativeLabelExample

open NativeLabelIssuer (client run book view Checked)
open NativeLabels (reads)
open NativeSeries (Packet Settings packets audit)
open NativeSeriesExample (settings fund later blank)
open NativePolicyExample (opening)
open NativeCompact (Record)
open SignedFunding (start unit root)
open PermitFunding (people)
open AssetAccess (Entry)
open AssetPath (Rule)

variable {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}

theorem next {n : Nat} {d : Settings n} {ps : List (Packet n)} {x : Packet n}
    {os : List Record} {maximum : Nat}
    (ok : audit table fs d maximum ps = some os) :
    run table fs d maximum (ps ++ [x]) =
      (client table fs d maximum (view d ps) x (PrivateLabels.release (book ps) (reads x))).map
        fun (s,o) => (s,os ++ [o]) := by
  rw [run,NativeLabelIssuer.session,List.foldl_append,List.foldl_cons,List.foldl_nil]
  have prev := NativeLabelIssuer.session_eq (ps := ps) (table := table) (fs := fs)
    (d := d) (maximum := maximum)
  rw [NativeLabelIssuer.session,NativeLabelIssuer.saved,NativeSeriesCursor.saved,ok] at prev
  simp only [prev,NativeLabelIssuer.pairState,NativeLabelIssuer.extend,Option.map_some,
    Option.bind_some,Option.map_map,Function.comp_def]
  rfl

def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out,
    ∀ k v h, ∃ z, ∀ v' h' pad k',
      let d := settings v' h' pad
      let a := fund e k v h z
      let b := later k' v' h' z
      let first := a.packet table d start opening
      let last := fun leak => (b leak).packet table d (MultiSigner.ledger start a.steps) z
      let pair := fun leak => [first,last leak]
      let attempt := fun cap leak =>
        client table fs d cap (view d [first]) (last leak)
          (PrivateLabels.release (book [first]) (reads (last leak)))
      run table fs d unit [first] = some (view d [first],[out]) ∧
      attempt unit false = some (view d (pair false),blank) ∧
      (view d (pair false)).reserved = unit ∧
      run table fs d (unit - 1) (pair false) = none ∧
      (∀ cap, unit ≤ cap → attempt cap true = none) ∧
      (∀ more, NativeLabelTrace.result table fs d unit (pair true ++ more) =
        (NativeLabelPrivacy.replies [] (pair true),none)) ∧
      (NativeLabelPrivacy.replies [] (pair true)).length = 2 ∧
      NativeSeriesProof.Report entries table fs d start opening [a,b false] z [out,blank] unit

theorem total {n : Nat} (d : Settings n) (ps : List (Packet n)) :
    (view d ps).reserved = NativeSeries.capacity d ps :=
  rfl

theorem increase {n : Nat} {ps : List (Packet n)} {d : Settings n} {os : List Record} {u v : Nat}
    (ok : audit table fs d u ps = some os) (enough : u ≤ v) :
    audit table fs d v ps = some os := by
  rw [audit] at ok ⊢
  split at ok
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    rw [ite_eq_left (by simp only [Bool.and_eq_true,decide_eq_true_eq]; exact ⟨h.1,Nat.le_trans h.2 enough⟩)]
    exact ok
  · cases ok

theorem rejected {n : Nat} {d : Settings n} {maximum : Nat} {a b : Packet n}
    (yes : run table fs d maximum [a] ≠ none) (no : run table fs d maximum ([a] ++ [b]) = none)
    (more : List (Packet n)) :
    NativeLabelTrace.result table fs d maximum ([a,b] ++ more) =
        (NativeLabelPrivacy.replies [] [a,b],none) := by
  rw [NativeLabelTrace.result]
  exact Prod.ext (NativeLabelTrace.attempted (qs := more) yes no)
    (NativeLabelIssuer.refusal (qs := more) no)

theorem verified (prior : NativeSeriesExample.Example entries table fs)
    (full : Checked entries table fs) : Example entries table fs := by
  obtain ⟨initial,safe,e,mem,identity,out,_,each⟩ := prior
  refine ⟨e,mem,identity,out,?_⟩
  intro k v h
  obtain ⟨z,test⟩ := each k v h
  refine ⟨z,?_⟩
  intro v' h' pad k'
  let d := settings v' h' pad
  let a := fund e k v h z
  let b := later k' v' h' z
  let first := a.packet table d start opening
  let last := fun leak => (b leak).packet table d (MultiSigner.ledger start a.steps) z
  let pair := fun leak => [first,last leak]
  obtain ⟨_,one,_,_,checks⟩ := test v' h' pad
  obtain ⟨localRuns,both,low,_,bad⟩ := checks k'
  have startOK : audit table fs d unit [first] = some [out] := one
  have good : audit table fs d unit (pair false) = some [out,blank] := both
  have pass : run table fs d unit (pair false) = some (view d (pair false),[out,blank]) := by
    rw [NativeLabelIssuer.run_eq,good]; rfl
  have report := full d start opening [a,b false] z [out,blank] unit _
    (fun _ _ _ _ _ => rfl) (fun _ => rfl) initial safe (localRuns false).1 pass
  dsimp only
  refine ⟨?_,?_,(total d (pair false)).trans (localRuns false).2.2,?_,?_,?_,NativeLabelTrace.count (pair true),report.2.2.2⟩
  · rw [NativeLabelIssuer.run_eq,startOK]; rfl
  · have ok := (next (x := last false) startOK).symm.trans pass
    rw [Option.map_eq_some_iff] at ok
    obtain ⟨⟨s,r⟩,yes,eq⟩ := ok
    simp only [List.cons_append,List.nil_append,Prod.mk.injEq,List.cons.injEq,
      true_and,and_true] at eq
    rw [eq.1,eq.2] at yes
    exact yes
  · have lowCap : audit table fs d (unit - 1) (pair false) = none := low
    rw [NativeLabelIssuer.run_eq,lowCap]; rfl
  · intro cap enough
    have prev := increase startOK enough
    have failed : audit table fs d cap (pair true) = none := bad cap
    have fail : run table fs d cap (pair true) = none := by
      rw [NativeLabelIssuer.run_eq,failed]; rfl
    exact Option.map_eq_none_iff.mp ((next (x := last true) prev).symm.trans fail)
  · intro more
    have yes : run table fs d unit [first] ≠ none := by
      rw [NativeLabelIssuer.run_eq,startOK]; simp
    have failed : audit table fs d unit (pair true) = none := bad unit
    have no : run table fs d unit ([first] ++ [last true]) = none := by
      change run table fs d unit (pair true) = none
      rw [NativeLabelIssuer.run_eq,failed]; rfl
    exact rejected (a := first) (b := last true) yes no more

end SoraSwap.NativeLabelExample
