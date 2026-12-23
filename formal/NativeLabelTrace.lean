/- SPDX-License-Identifier: Apache-2.0 -/
import NativeLabelPrivacy

/-!
Observe the replies of the numeric checker as it actually consumes
packets. A refusal suppresses later requests to the issuer. It cannot
retract the replies through the packet that failed.
-/
namespace SoraSwap.NativeLabelTrace

open NativeLabelIssuer (run session extend book view)
open NativeLabelPrivacy (replies sizes)
open NativeLabels (reads domain State)
open NativeSeries (Settings Packet audit)
open NativeCompact (Record)
open AssetPath (Rule)
open LabelProjection (Atom)

abbrev Log := List (List Nat)
abbrev Pair := Option (List Atom × State × List Record) × Log

variable {n m : Nat} {table : List Rule} {fs : List AssetBinding.Function}
  {d : Settings n} {e : Settings m} {maximum : Nat} {ps qs : List (Packet n)}
  {x : Packet n}

def step (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (maximum : Nat) (history : Pair) (x : Packet n) : Pair :=
  (extend table fs d maximum history.1 x,
   match history.1 with
   | none => history.2
   | some (server,_,_) => history.2 ++ [PrivateLabels.release server (reads x)])

def trace (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (maximum : Nat) (ps : List (Packet n)) :=
  ps.foldl (step table fs d maximum) (some ([],NativeLabels.empty,[]),[])

def heard (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (maximum : Nat) (ps : List (Packet n)) := (trace table fs d maximum ps).2

theorem last :
    trace table fs d maximum (ps ++ [x]) =
      step table fs d maximum (trace table fs d maximum ps) x := by
  rw [trace,List.foldl_append]
  rfl

theorem backwards {α : Type} {motive : List α → Prop} (ps : List α)
    (nil : motive []) (snoc : ∀ ps x, motive ps → motive (ps ++ [x])) : motive ps := by
  have loop (xs : List α) : motive xs.reverse := by
    induction xs with
    | nil => exact nil
    | cons x xs ih => rw [List.reverse_cons]; exact snoc _ _ ih
  simpa using loop ps.reverse

theorem session_eq :
    (trace table fs d maximum ps).1 = session table fs d maximum ps := by
  induction ps using backwards with
  | nil => rfl
  | snoc ps x ih =>
    rw [last,step]
    simp only [ih,session,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem replies_append (bank : List Atom) (ps qs : List (Packet n)) :
    replies bank (ps ++ qs) =
      replies bank ps ++ replies (PrivateLabels.add bank (domain ps)) qs := by
  induction ps generalizing bank with
  | nil => rfl
  | cons p ps ih =>
    rw [List.cons_append,replies,replies,ih,List.cons_append]
    simp only [domain,List.flatMap_cons,PrivateLabels.add_append]

theorem live (ok : run table fs d maximum ps ≠ none) :
    heard table fs d maximum (ps ++ [x]) = heard table fs d maximum ps ++
      [PrivateLabels.release (book ps) (reads x)] := by
  rw [run,NativeLabelIssuer.session_eq,NativeLabelIssuer.saved,NativeSeriesCursor.saved] at ok
  rw [heard,last,step]
  simp only [session_eq,NativeLabelIssuer.session_eq,NativeLabelIssuer.saved,
    NativeSeriesCursor.saved]
  cases h : audit table fs d maximum ps with
  | none => rw [h] at ok; exact (ok rfl).elim
  | some os => rfl

theorem complete (ok : run table fs d maximum ps ≠ none) :
    heard table fs d maximum ps = replies [] ps := by
  induction ps using backwards with
  | nil => rfl
  | snoc ps x ih =>
    have prev : run table fs d maximum ps ≠ none := fun bad => ok (NativeLabelIssuer.refusal bad)
    rw [live prev,ih prev,replies_append]
    rfl

theorem stopped (bad : run table fs d maximum ps = none) :
    heard table fs d maximum (ps ++ qs) = heard table fs d maximum ps := by
  induction qs using backwards with
  | nil => rw [List.append_nil]
  | snoc qs x ih =>
    have prev : run table fs d maximum (ps ++ qs) = none := NativeLabelIssuer.refusal bad
    rw [run,Option.map_eq_none_iff] at prev
    rw [← List.append_assoc,← ih,heard,last,step]
    simp only [session_eq,prev]
    rfl

theorem attempted (ok : run table fs d maximum ps ≠ none)
    (bad : run table fs d maximum (ps ++ [x]) = none) :
    heard table fs d maximum (ps ++ x :: qs) = replies [] (ps ++ [x]) := by
  rw [← List.singleton_append,← List.append_assoc,stopped bad,live ok,complete ok,replies_append]
  rfl

theorem first (bad : run table fs d maximum ps = none) :
    ∃ before x after, ps = before ++ x :: after ∧ run table fs d maximum before ≠ none ∧
      run table fs d maximum (before ++ [x]) = none := by
  induction ps using backwards with
  | nil => cases bad
  | snoc ps x ih =>
    by_cases h : run table fs d maximum ps = none
    · obtain ⟨before,y,after,rfl,yes,no⟩ := ih h
      exact ⟨before,y,after ++ [x],by simp,yes,no⟩
    · exact ⟨ps,x,[],rfl,h,bad⟩

def tried (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (maximum : Nat) (ps : List (Packet n)) :=
  ps.take (heard table fs d maximum ps).length

theorem count (ps : List (Packet n)) : (replies [] ps).length = ps.length := by
  simpa only [NativeLabelPrivacy.sizes,List.length_map] using
    congrArg List.length (NativeLabelPrivacy.lengths ps [])

theorem exact_replies :
    heard table fs d maximum ps = replies [] (tried table fs d maximum ps) := by
  rw [tried]
  by_cases h : run table fs d maximum ps = none
  · obtain ⟨before,x,after,rfl,yes,no⟩ := first h
    have split : before ++ x :: after = (before ++ [x]) ++ after := by simp
    rw [attempted yes no,count,split,List.take_left]
  · rw [complete h,count,List.take_length]

theorem heard_iff {xs : List (Packet m)} {other : Nat} :
    let left := tried table fs d maximum ps
    let right := tried table fs e other xs
    heard table fs d maximum ps = heard table fs e other xs ↔
      sizes left = sizes right ∧ PrivateLabels.Pattern (domain left) (domain right) := by
  dsimp only
  rw [exact_replies,exact_replies (d := e) (ps := xs),NativeLabelPrivacy.frames,
    NativeLabelPrivacy.lengths,NativeLabelPrivacy.lengths,
    NativeLabelPrivacy.flattened,NativeLabelPrivacy.flattened,← PrivateLabels.labels_iff]
  rfl

def result (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (maximum : Nat) (ps : List (Packet n)) :=
  (heard table fs d maximum ps,run table fs d maximum ps)

theorem refused_iff {xs : List (Packet m)} {other : Nat}
    (bad : run table fs d maximum ps = none) (failed : run table fs e other xs = none) :
    let left := tried table fs d maximum ps
    let right := tried table fs e other xs
    result table fs d maximum ps = result table fs e other xs ↔
      sizes left = sizes right ∧ PrivateLabels.Pattern (domain left) (domain right) := by
  dsimp only
  simp only [result,bad,failed,Prod.mk.injEq,and_true]
  exact heard_iff

theorem success_iff {xs : List (Packet m)} {other : Nat} {left right : List Record}
    (a : audit table fs d maximum ps = some left) (b : audit table fs e other xs = some right) :
    result table fs d maximum ps = result table fs e other xs ↔
      left = right ∧ sizes ps = sizes xs ∧
      NativeLabelPrivacy.summaryShape ps = NativeLabelPrivacy.summaryShape xs ∧
      PrivateLabels.Pattern (domain ps ++ NativeLabelPrivacy.positions ps)
        (domain xs ++ NativeLabelPrivacy.positions xs) ∧
      NativeSeries.capacity d ps = NativeSeries.capacity e xs := by
  have one : run table fs d maximum ps ≠ none := by rw [NativeLabelIssuer.run_eq,a]; simp
  have two : run table fs e other xs ≠ none := by rw [NativeLabelIssuer.run_eq,b]; simp
  rw [← NativeLabelPrivacy.output_iff a b,result,result,complete one,complete two]
  simp only [NativeLabelPrivacy.output,NativeLabelIssuer.run_eq,a,b,Option.map_some,
    Prod.mk.injEq,Option.some.injEq,and_assoc]

end SoraSwap.NativeLabelTrace
