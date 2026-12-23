/- SPDX-License-Identifier: Apache-2.0 -/
import NativeLabelIssuer
import SoraSwap.LabelShape

/-!
Precisely characterize equality of numeric cursors, alone and paired
with the flattened label transcript. Neither observation includes the
private dictionary, incoming packets, emitted audit records or timings.
-/
namespace SoraSwap.NativeLabelPrivacy

open NativeLabelIssuer (name view run)
open NativeLabels (State reads held domain)
open NativeSeries (Settings Packet capacity)
open NativeSeriesCursor (remember)
open LabelProjection (Atom)
open LabelShape (shape)
open PrivateLabels (labels Pattern)
open AssetPath (Rule)

variable {n m : Nat} {d : Settings n} {e : Settings m}
  {ps : List (Packet n)} {qs : List (Packet m)}

def summaryShape (ps : List (Packet n)) := shape (remember ps).signatures
def positions (ps : List (Packet n)) := held (remember ps)
def ranks (ps : List (Packet n)) := (positions ps).map (name ps)

theorem view_iff :
    view d ps = view e qs ↔ summaryShape ps = summaryShape qs ∧
      ranks ps = ranks qs ∧ capacity d ps = capacity e qs := by
  have a := LabelShape.project_extra_iff (f := name ps) (g := name qs)
    (s := (remember ps).signatures) (t := (remember qs).signatures)
    (qs := (remember ps).requests.map Atom.request)
    (rs := (remember qs).requests.map Atom.request)
  rw [Prod.mk.injEq,List.map_map,List.map_map] at a
  rw [view,view,NativeLabels.encode,NativeLabels.encode,State.mk.injEq,← and_assoc]
  exact (and_congr_left' a).trans and_assoc

def observed (d : Settings n) (ps : List (Packet n)) :=
  (PrivateLabels.Oracle.transcript (ps.map reads),view d ps)

theorem transcript (ps : List (Packet n)) :
    PrivateLabels.Oracle.transcript (ps.map reads) = labels (domain ps) := by
  rw [PrivateLabels.Oracle.client]
  rfl

theorem observed_iff :
    observed d ps = observed e qs ↔
      summaryShape ps = summaryShape qs ∧ (domain ps).length = (domain qs).length ∧
      Pattern (domain ps ++ positions ps) (domain qs ++ positions qs) ∧
      capacity d ps = capacity e qs := by
  have a := LabelShape.history_iff (left := domain ps) (right := domain qs)
    (s := (remember ps).signatures) (t := (remember qs).signatures)
    (qs := (remember ps).requests.map Atom.request)
    (rs := (remember qs).requests.map Atom.request)
  rw [LabelShape.issued (NativeLabels.retained ps),LabelShape.issued (NativeLabels.retained qs),
    Prod.mk.injEq,LabelShape.project_extra_iff] at a
  change (labels (domain ps) = labels (domain qs) ∧
    summaryShape ps = summaryShape qs ∧ ranks ps = ranks qs) ↔ _ at a
  rw [observed,observed,Prod.mk.injEq,transcript,transcript,view_iff,
    ← and_assoc,← and_assoc,← and_assoc,← and_assoc]
  exact and_congr_left' (by simpa only [and_assoc,summaryShape,positions,held] using a)

/-- Per-packet replies, including empty ones. -/
def replies (server : List Atom) : List (Packet n) → List (List Nat)
  | [] => []
  | x :: xs => PrivateLabels.release server (reads x) ::
      replies (PrivateLabels.add server (reads x)) xs

def sizes (ps : List (Packet n)) := ps.map fun x => (reads x).length

theorem lengths (ps : List (Packet n)) (server : List Atom) :
    (replies server ps).map List.length = sizes ps := by
  induction ps generalizing server with
  | nil => rfl
  | cons x xs ih =>
    rw [replies,List.map_cons,PrivateLabels.length,ih]
    rfl

theorem flattened (ps : List (Packet n)) (server : List Atom) :
    (replies server ps).flatten = PrivateLabels.release server (domain ps) := by
  induction ps generalizing server with
  | nil => rfl
  | cons x xs ih =>
    rw [replies,List.flatten_cons,ih,domain,domain,List.flatMap_cons,PrivateLabels.release_append]

theorem frames {xs ys : List (List Nat)} :
    xs = ys ↔ xs.map List.length = ys.map List.length ∧ xs.flatten = ys.flatten := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq,List.flatten_cons]
      rintro ⟨⟨size,tail⟩,eq⟩
      have first := List.append_inj_left eq size
      rw [first,List.append_cancel_left_eq] at eq
      exact ⟨first,ih ⟨tail,eq⟩⟩

def framed (d : Settings n) (ps : List (Packet n)) := (replies [] ps,view d ps)

theorem framed_iff :
    framed d ps = framed e qs ↔ sizes ps = sizes qs ∧ summaryShape ps = summaryShape qs ∧
      Pattern (domain ps ++ positions ps) (domain qs ++ positions qs) ∧
      capacity d ps = capacity e qs := by
  have h : framed d ps = framed e qs ↔ sizes ps = sizes qs ∧ observed d ps = observed e qs := by
    rw [framed,framed,Prod.mk.injEq,frames,lengths,lengths,flattened,flattened,
      observed,observed,Prod.mk.injEq,transcript,transcript,and_assoc]
    rfl
  rw [h,observed_iff]
  apply and_congr_right
  intro same
  have size : (domain ps).length = (domain qs).length := by
    simpa only [domain,List.length_flatMap,sizes,Function.comp_def] using congrArg List.sum same
  simp only [size,true_and]

theorem renamed (f : Atom → Atom) (inj : ∀ a b, f a = f b → a = b)
    (sizesEq : sizes ps = sizes qs) (shapeEq : summaryShape ps = summaryShape qs)
    (inputs : domain qs = (domain ps).map f) (kept : positions qs = (positions ps).map f)
    (amounts : capacity d ps = capacity e qs) :
    framed d ps = framed e qs := by
  refine framed_iff.mpr ⟨sizesEq,shapeEq,?_,amounts⟩
  rw [inputs,kept,← List.map_append,← PrivateLabels.labels_iff]
  exact (PrivateLabels.labels_rename f inj _).symm

/-- On successful sessions records are an additional, separate disclosure.
    A refused session returns no cursor or records. The issuer may already
    have sent labels for the attempted prefix. -/
def output (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (maximum : Nat) (ps : List (Packet n)) :=
  (run table fs d maximum ps).map fun (s,os) => ((replies [] ps,s),os)

theorem output_iff {table : List Rule} {fs : List AssetBinding.Function}
    {u v : Nat} {left right : List NativeCompact.Record}
    (a : NativeSeries.audit table fs d u ps = some left)
    (b : NativeSeries.audit table fs e v qs = some right) :
    output table fs d u ps = output table fs e v qs ↔
      left = right ∧ sizes ps = sizes qs ∧ summaryShape ps = summaryShape qs ∧
      Pattern (domain ps ++ positions ps) (domain qs ++ positions qs) ∧
      capacity d ps = capacity e qs := by
  rw [output,output,NativeLabelIssuer.run_eq,NativeLabelIssuer.run_eq,a,b,
    Option.map_some,Option.map_some,Option.map_some,Option.map_some,Option.some.injEq,
    Prod.mk.injEq,and_comm,← framed_iff]
  rfl

end SoraSwap.NativeLabelPrivacy
