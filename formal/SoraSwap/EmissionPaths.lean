/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EmissionEffects

/-! An unsupported consumer cannot become a pending transition.
A runtime lifecycle grant cannot become an open entrypoint. -/
namespace SoraSwap.EmissionPaths
open EmissionInput (Grant Seed Trace Checked supportedGrant supportedSeed)
open EmissionOps (render append tag number series series_map valid valid_append valid_series)
open EmissionEffects (field)
open EmissionProgram (grant seed trace)
open ExportList (many)

theorem seed_safe (s : Seed) (ok : valid (seed s) = true) : supportedSeed s = true := by
  obtain ⟨n,c⟩ := s
  cases c with
  | pending | registration => rfl
  | unsupported =>
    have bad := (valid_append _ _).mp ok
    exact absurd bad.2 (by decide : valid EmissionOps.reject ≠ true)

theorem grant_safe (g : Grant) (ok : valid (grant g) = true) : supportedGrant g = true := by
  obtain ⟨a,b,c,d,e,f,auth⟩ := g
  cases auth with
  | anyone | permission => rfl
  | runtimeLifecycle =>
    have bad := (valid_append _ _).mp ok
    exact absurd bad.2 (by decide : valid EmissionOps.reject ≠ true)

theorem seeds_safe (ts : List Trace) (ok : valid (series ts trace) = true) :
    ts.all (fun t => t.seeds.all supportedSeed) = true := by
  simp only [List.all_eq_true]
  intro t ht s hs
  have good := (valid_series _ _).mp ok |>.2 t ht
  exact seed_safe s ((valid_series _ _).mp ((valid_append _ _).mp good).2 |>.2 s hs)

theorem paths_safe (xs : List Checked)
    (ok : valid (series xs (fun x => series x.paths (fun path => series path grant))) = true) :
    xs.all (fun x => x.paths.all fun path => path.all supportedGrant) = true := by
  simp only [List.all_eq_true]
  intro x hx path hp g hg
  have col := (valid_series _ _).mp ok |>.2 x hx
  have trail := (valid_series _ _).mp col |>.2 path hp
  exact grant_safe g ((valid_series _ _).mp trail |>.2 g hg)

theorem seed_bytes (s : Seed) (ok : supportedSeed s = true) :
    render (seed s) = ExportFields.seed.put (EmissionInput.seed s) := by
  obtain ⟨n,c⟩ := s
  cases c with
  | unsupported => contradiction
  | pending | registration =>
    simp only [seed,EmissionProgram.consumer,append,number,tag,field,List.append_assoc]
    rfl

theorem grant_bytes (g : Grant) (ok : supportedGrant g = true) :
    render (grant g) = ExportFields.frame.put (EmissionInput.frame g) := by
  obtain ⟨a,b,c,d,e,f,auth⟩ := g
  cases auth with
  | runtimeLifecycle => contradiction
  | anyone | permission =>
    simp only [grant,EmissionProgram.authorization,append,number,tag,field,List.append_assoc]
    rfl

theorem trace_bytes (t : Trace) (ok : t.seeds.all supportedSeed = true) :
    render (trace t) = ExportFields.trace.put (EmissionInput.trace t) := by
  rw [trace,append,field,series_map ExportFields.seed seed EmissionInput.seed t.seeds
    (fun x h => seed_bytes x (List.all_eq_true.mp ok x h))]
  rfl

theorem clocks (ts : List Trace) (ok : ts.all (fun t => t.seeds.all supportedSeed) = true) :
    render (series ts trace) = (many ExportFields.trace).put (ts.map EmissionInput.trace) :=
  series_map _ _ _ _ fun t h => trace_bytes t (List.all_eq_true.mp ok t h)

theorem trail (path : List Grant) (ok : path.all supportedGrant = true) :
    render (series path grant) = (many ExportFields.frame).put (path.map EmissionInput.frame) :=
  series_map _ _ _ _ fun g h => grant_bytes g (List.all_eq_true.mp ok g h)

theorem column (x : Checked) (ok : x.paths.all (fun path => path.all supportedGrant) = true) :
    render (series x.paths (fun path => series path grant)) =
      (many (many ExportFields.frame)).put (EmissionInput.column x) :=
  series_map (many ExportFields.frame) _ (List.map EmissionInput.frame) x.paths
    fun path h => trail path (List.all_eq_true.mp ok path h)

theorem paths (xs : List Checked)
    (ok : xs.all (fun x => x.paths.all fun path => path.all supportedGrant) = true) :
    render (series xs (fun x => series x.paths (fun path => series path grant))) =
      ExportFields.paths.put (xs.map EmissionInput.column) :=
  series_map (many (many ExportFields.frame)) _ EmissionInput.column xs
    fun x h => column x (List.all_eq_true.mp ok x h)

end SoraSwap.EmissionPaths
