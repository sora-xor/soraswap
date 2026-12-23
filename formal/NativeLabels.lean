/- SPDX-License-Identifier: Apache-2.0 -/
import NativeSeriesCursor
import SoraSwap.LabelProjection

/-!
A local cursor containing numeric identifiers and one aggregate allowance.
A stable external label function can be used if exact on the values that
occur. The private dictionary implementation proves this premise separately.
-/
namespace SoraSwap.NativeLabels

open LabelProjection (Atom Code Image project atoms Exact Collision)
open NativeSeries (Settings Packet review audit)
open NativeSeriesCursor (Cursor remember)
open NativeCompact (Record)
open AssetAccess (Entry)
open AssetPath (Rule)
open CanonicalRequest (Request)

structure State where
  signatures : Image
  identifiers : List Nat
  reserved : Nat
  deriving DecidableEq, Repr

variable {n : Nat} {f g : Code} {old : Cursor} {d : Settings n}
  {x : Packet n} {ps qs : List (Packet n)} {table : List Rule}
  {fs : List AssetBinding.Function} {entries : List Entry} {maximum : Nat}

def ids (f : Code) (rs : List Request) :=
  rs.map fun q => f (.request q)

def encode (f : Code) (d : Settings n) (s : Cursor) : State :=
  ⟨project f s.signatures,ids f s.requests,(s.requests.map d.wallet.amount).sum⟩

def held (s : Cursor) : List Atom := atoms s.signatures ++ s.requests.map Atom.request
def reads (x : Packet n) : List Atom := atoms x.summary ++ x.requests.map Atom.request
def domain (ps : List (Packet n)) := ps.flatMap reads

theorem stable (same : ∀ a ∈ held old, f a = g a) :
    encode f d old = encode g d old := by
  have first : project f old.signatures = project g old.signatures :=
    LabelProjection.stable fun _ h => same _ (List.mem_append_left _ h)
  have last : ids f old.requests = ids g old.requests :=
    List.map_congr_left fun _ h => same _ (List.mem_append_right _ (List.mem_map_of_mem h))
  rw [encode,encode,first,last]

theorem retained (ps : List (Packet n)) : held (remember ps) ⊆ domain ps := by
  intro a mem
  have included {p : Packet n} (part : p ∈ ps) (hit : a ∈ atoms p.summary) : a ∈ domain ps :=
    List.mem_flatMap.mpr ⟨p,part,List.mem_append_left _ hit⟩
  rcases List.mem_append.mp mem with first | last
  · rcases List.mem_append.mp first with obs | pay
    · obtain ⟨y,h,seen⟩ := List.mem_flatMap.mp obs
      obtain ⟨part,hit,member⟩ := List.mem_flatMap.mp (SharedStream.observations.mp h)
      obtain ⟨p,listed,rfl⟩ := List.mem_map.mp hit
      exact included listed (LabelProjection.observe_mem member seen)
    · obtain ⟨y,h,seen⟩ := List.mem_flatMap.mp pay
      rw [remember,NativeSeries.collect,SharedStream.payments] at h
      obtain ⟨part,hit,member⟩ := List.mem_flatMap.mp h
      obtain ⟨p,listed,rfl⟩ := List.mem_map.mp hit
      exact included listed (LabelProjection.pay_mem member seen)
  · obtain ⟨r,h,rfl⟩ := List.mem_map.mp last
    obtain ⟨p,hit,member⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp h)
    exact List.mem_flatMap.mpr ⟨p,hit,List.mem_append_right _ (List.mem_map_of_mem member)⟩

def fresh (f : Code) (s : State) (rs : List Request) :=
  (rs.filter fun q => decide (f (.request q) ∉ s.identifiers)).eraseDups

def add (f : Code) (d : Settings n) (s : State) (x : Packet n) : State :=
  let more := fresh f s x.requests
  ⟨LabelProjection.merge s.signatures (project f x.summary),
    s.identifiers ++ ids f more,s.reserved + (more.map d.wallet.amount).sum⟩

def fits (maximum : Nat) (s : State) :=
  s.signatures.passed && decide (s.reserved ≤ maximum)

theorem fresh_eq (ok : Exact f (held old ++ reads x)) :
    fresh f (encode f d old) x.requests = (x.requests.removeAll old.requests).eraseDups := by
  unfold fresh List.removeAll
  apply congrArg List.eraseDups
  apply List.filter_congr
  intro r mem
  have hit : Atom.request r ∈ held old ++ reads x :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem mem))
  have eq : f (.request r) ∈ (encode f d old).identifiers ↔ r ∈ old.requests := by
    constructor
    · intro h
      obtain ⟨q,had,same⟩ := List.mem_map.mp h
      have prior : Atom.request q ∈ held old ++ reads x :=
        List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem had))
      exact Atom.request.inj (ok _ prior _ hit same) ▸ had
    · intro h
      exact List.mem_map.mpr ⟨r,h,rfl⟩
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq,eq]
  simp

theorem add_eq (ok : Exact f (held old ++ reads x)) :
    add f d (encode f d old) x = encode f d (NativeSeriesCursor.add old x) := by
  have good : Exact f (atoms old.signatures ++ atoms x.summary) := by
    apply ok.sub
    intro atom mem
    exact List.mem_append.mpr ((List.mem_append.mp mem).imp
      (fun h => List.mem_append_left _ h) (fun h => List.mem_append_left _ h))
  simp only [add,fresh_eq ok]
  simp only [encode,NativeSeriesCursor.add,LabelProjection.merge_eq good,ids,
    List.map_append,List.sum_append]

def advance (f : Code) (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (maximum : Nat) (s : State) (x : Packet n) : Option (State × Record) :=
  let next := add f d s x
  if fits maximum next then (review table fs d x).map fun o => (next,o)
  else none

def projectResult {α : Type} (f : Code) (d : Settings n) (r : Option (Cursor × α)) :=
  r.map fun (c,z) => (encode f d c,z)

theorem advance_eq (ok : Exact f (held old ++ reads x)) :
    advance f table fs d maximum (encode f d old) x =
      projectResult f d (NativeSeriesCursor.advance table fs d maximum old x) := by
  have eq (s : Cursor) : fits maximum (encode f d s) = NativeSeriesCursor.fits d maximum s := rfl
  simp only [advance,add_eq ok,eq,NativeSeriesCursor.advance,projectResult]
  split
  · cases review table fs d x <;> rfl
  · rfl

def extend (f : Code) (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (maximum : Nat) (prior : Option (State × List Record)) (x : Packet n) :=
  prior.bind fun (s,os) =>
    (advance f table fs d maximum s x).map fun (next,out) => (next,os ++ [out])

def empty : State := ⟨⟨[],[],true⟩,[],0⟩

def run (f : Code) (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (maximum : Nat) (ps : List (Packet n)) :=
  ps.foldl (extend f table fs d maximum) (some (empty,[]))

theorem step_exact (ok : Exact f (domain (ps ++ [x]))) :
    Exact f (held (remember ps) ++ reads x) := by
  rw [domain,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] at ok
  apply ok.sub
  intro a mem
  exact List.mem_append.mpr ((List.mem_append.mp mem).imp_left (fun mem => retained ps mem))

theorem push (ok : Exact f (domain (ps ++ [x]))) :
    extend f table fs d maximum (projectResult f d (NativeSeriesCursor.saved table fs d maximum ps)) x =
      projectResult f d (NativeSeriesCursor.saved table fs d maximum (ps ++ [x])) := by
  rw [← NativeSeriesCursor.push,NativeSeriesCursor.saved]
  cases audit table fs d maximum ps with
  | none => rfl
  | some os =>
    simp only [extend,projectResult,NativeSeriesCursor.extend,Option.map_some,
      Option.bind_some,advance_eq (step_exact ok)]
    cases NativeSeriesCursor.advance table fs d maximum (remember ps) x <;> rfl

theorem resume (ok : Exact f (domain (ps ++ qs))) :
    qs.foldl (extend f table fs d maximum) (projectResult f d (NativeSeriesCursor.saved table fs d maximum ps)) =
      projectResult f d (NativeSeriesCursor.saved table fs d maximum (ps ++ qs)) := by
  induction qs generalizing ps with
  | nil => rw [List.append_nil]; rfl
  | cons x xs ih =>
    have all : Exact f (domain ((ps ++ [x]) ++ xs)) := by
      rwa [List.append_assoc,List.singleton_append]
    have next : Exact f (domain (ps ++ [x])) := by
      rw [domain,List.flatMap_append] at all
      exact all.sub (List.subset_append_left ..)
    rw [List.foldl_cons,push next,ih all,List.append_assoc,List.singleton_append]

theorem run_eq (ok : Exact f (domain ps)) :
    run f table fs d maximum ps =
      projectResult f d (NativeSeriesCursor.run table fs d maximum ps) := by
  have same : Exact f (domain ([] ++ ps)) := ok
  have initial : NativeSeriesCursor.saved table fs d maximum [] = some (NativeSeriesCursor.empty,[]) :=
    (NativeSeriesCursor.run_eq ..).symm
  have eq := resume (d := d) (table := table) (fs := fs) (maximum := maximum) same
  rw [initial,List.nil_append,← NativeSeriesCursor.run_eq] at eq
  exact eq

theorem mismatch (changed : run f table fs d maximum ps ≠
    projectResult f d (NativeSeriesCursor.run table fs d maximum ps)) : Collision f (domain ps) := by
  apply Classical.byContradiction
  exact fun h => changed (run_eq (LabelProjection.exact_iff.mpr h))

end SoraSwap.NativeLabels
