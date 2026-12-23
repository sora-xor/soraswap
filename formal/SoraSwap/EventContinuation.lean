/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EventRestarts

/-! The ordinary packed history uses 256 bytes. Additional continuations
need only 44 bytes and are redundant whenever the main history ends in
the same bytes. Lists represent sets up to membership. -/
namespace SoraSwap.EventContinuation
open Privacy (Bytes)
open SigningBoundary (Seed)
open SeedFraming (patterns)
open SeedCompact (compact)
open OutputEscapes (decode)
open EventStream.Projection (suffix)

open EventRestarts (Good Safe Covers Advance starts pack)
open SignerWire (credentials)
open ResponseTokens (Codecs)
open CurlRelease.Projection (codecs)

structure State where
  main : Bytes
  extra : List Bytes

def tails (st : State) := st.main :: st.extra

def update (st : State) (line : Bytes) : State :=
  let p := pack line
  let all := st.main ++ p
  let moved := if p.length < 44 then st.extra.map (fun t => t ++ p) else []
  let pool := (starts line ++ moved).map (suffix 44)
  ⟨suffix 256 all,pool.filter (fun t => !decide (List.IsSuffix t all))⟩

def scan (c : Codecs) (s : String) := FragmentGuard.check (codecs c) (credentials s)

def permit (c : Codecs) (s : String) (st : State) (raw line : Bytes) :=
  let p := pack line
  scan c s (suffix 256 raw ++ line) &&
  scan c s (suffix 256 (compact raw) ++ compact line) &&
  scan c s (st.main ++ p) &&
  (p.isEmpty || st.extra.all fun t => scan c s (t ++ p.take 44))

inductive Trace (c : Codecs) (s : String) : State → Bytes → Prop where
  | start : Trace c s ⟨[],[]⟩ []
  | write {st raw line} : Trace c s st raw →
      (raw = [] ∨ raw.getLast? = some 10) →
      permit c s st raw line = true →
      Trace c s (update st line) (raw ++ line)

variable {k : Seed} {st : State} {line raw x part view : Bytes} {c : Codecs} {s : String}

theorem main (h : List.IsSuffix x (st.main ++ pack line)) :
    Covers (tails (update st line)) x := by
  intro z sub len
  refine ⟨(update st line).main,List.mem_cons_self,?_⟩
  simp only [update]
  exact EventStream.retained (sub.trans h) (by omega)

theorem stored (h : x ∈ starts line ∨
    ((pack line).length < 44 ∧ ∃ t ∈ st.extra, x = t ++ pack line)) :
    Covers (tails (update st line)) x := by
  intro z sub len
  have pre := EventStream.retained sub len
  by_cases redundant : List.IsSuffix (suffix 44 x) (st.main ++ pack line)
  · exact main (st := st) (line := line) redundant z pre len
  refine ⟨suffix 44 x,List.mem_cons_of_mem _ ?_,pre⟩
  simp only [update,List.mem_filter,List.mem_map,List.mem_append,Bool.not_eq_true',
    decide_eq_false_iff_not]
  refine ⟨⟨x,?_,rfl⟩,redundant⟩
  rcases h with m|⟨small,t,m,rfl⟩
  · exact .inl m
  · right
    rw [ite_eq_left small]
    exact List.mem_map.mpr ⟨t,m,rfl⟩

theorem window (bound : SignerWire.Bound s k) (ok : scan c s x = true) :
    SeedWindow.Clean k x := by
  exact SeedWindow.screened (c := c) bound
    (Bool.or_eq_true_iff.mpr (.inr (FragmentGuard.original ok)))

theorem step (bound : SignerWire.Bound s k) (ok : permit c s st raw line = true) :
    Advance k (tails st) (tails (update st line)) (pack line) := by
  simp only [permit,Bool.and_eq_true,Bool.or_eq_true,List.isEmpty_iff,List.all_eq_true] at ok
  have first := main (st := st) (line := line) (List.suffix_append _ _)
  refine ⟨first,?_⟩
  intro t m
  rcases List.mem_cons.mp m with rfl|mem
  · refine ⟨?_,fun _ => main (List.suffix_refl _)⟩
    intro _ w wm hit
    have sub : List.IsPrefix (st.main ++ (pack line).take 44) (st.main ++ pack line) :=
      ⟨(pack line).drop 44,by rw [List.append_assoc,List.take_append_drop]⟩
    exact window bound ok.1.2 w (.embedded wm) (hit.trans sub.isInfix)
  · refine ⟨?_,fun h => stored (.inr ⟨h,t,mem,rfl⟩)⟩
    intro ne w wm
    exact window bound (ok.2.resolve_left ne t mem) w (.embedded wm)

theorem current (bound : SignerWire.Bound s k) (ok : permit c s st raw line = true) :
    Good k (tails (update st line)) line := by
  simp only [permit,Bool.and_eq_true] at ok
  have full := FragmentGuard.fragments.mp ok.1.1.1
  apply EventRestarts.checked (c := c) bound (FragmentGuard.fragments.mpr
    (fun _ sub => full _ (sub.trans (List.suffix_append _ _).isInfix)))
    (main (List.suffix_append ..)) (fun _ mem => stored (.inl mem))

theorem invariant (bound : SignerWire.Bound s k) (sent : Trace c s st raw) :
    Good k (tails st) raw ∧ SeedWindow.Clean k (compact raw) := by
  induction sent with
  | start =>
    refine ⟨?_,SeedWindow.empty k⟩
    intro y sub
    have empty : y = [] := by simpa using sub
    subst y
    exact ⟨fun w mem => SeedWindow.empty k w (.embedded mem),
      fun _ hit _ => ⟨[],List.mem_cons_self,hit⟩⟩
  | write previous boundary ok ih =>
    refine ⟨EventRestarts.together boundary ih.1 (current bound ok) (step bound ok),?_⟩
    simp only [permit,Bool.and_eq_true] at ok
    rw [SeedCompact.append]
    exact SeedWindow.join ih.2 (window bound ok.1.1.2)

theorem observed (bound : SignerWire.Bound s k) (sent : Trace c s st raw)
    (written : List.IsPrefix x raw) (inside : List.IsInfix part x)
    (how : CurlRelease.Reading part view) : SeedScreen.Hidden k view := by
  obtain ⟨all,clean⟩ := invariant bound sent
  have clear : SeedScreen.found k raw = false :=
    ReverseWindow.block.mpr fun w mem => clean w (.embedded mem)
  intro wire bytes sub spell
  exact EventRestarts.reading all clear (inside.trans written.isInfix) how sub spell

end SoraSwap.EventContinuation
