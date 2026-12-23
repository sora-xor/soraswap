/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10SeedTrace

/-! Changing replies outside the recorded log leaves the result unchanged.
Use this to replace path-specific host replies with the actual comparisons
computed from the executor's inputs. -/
namespace SoraSwap.CodeC10SeedReplay
open CodeSeedMachine (State Path Host Frame Result)
open CodeSeedReplay (Stable)
open CodeC10SeedMachine
open CodeC10SeedProgram (load check)
open CodeSeedGuards (Input select reply flag answers)
open CodeSeedSpec (spec)
open CodeSeedDecode (parse expected recognized)

variable {s t : State} {h k : Host}

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

theorem services (s : State) (id : Nat) : Stable s (fun h => service h s id) := by
  intro h k t ok
  unfold service at ok ⊢
  obtain ⟨v,first,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨keep,reuse⟩ := CodeSeedReplay.services (site s) _ (k := k) first
  exact ⟨keep,fun same => Option.map_eq_some_iff.mpr ⟨v,reuse same,rfl⟩⟩

theorem helper_keeps {dest : Nat} (ok : nested s dest = some t) :
    ∀ e ∈ s.events, e ∈ t.events := by
  unfold nested at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨a,_,b,called,rfl⟩ := ok
  unfold CodeSeedMachine.call at called
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at called
  obtain ⟨⟨e,i⟩,_,rfl⟩ := called
  exact fun v hit => List.mem_cons_of_mem _ hit

theorem local_keeps {word : CodeC10Word.Inst} (ok : localStep s word = some t) :
    ∀ e ∈ s.events, e ∈ t.events := by
  simp only [localStep] at ok
  split at ok <;> try contradiction
  all_goals
    simp only [CodeSeedMachine.store,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.some.injEq,Option.pure_def] at ok
    try obtain ⟨_,_,done⟩ := ok; exact helper_keeps done
  all_goals
    iterate 3 (all_goals try split at ok)
    all_goals try simp only [Option.bind_eq_some_iff,Option.some.injEq] at ok
    all_goals grind [State.put]

theorem next (s : State) (w : CodeC10Word.Inst) : Stable s (fun h => step h s w) := by
  unfold step
  split
  · exact services _ _
  · intro _ _ _ ok
    exact ⟨local_keeps ok,fun _ => ok⟩

theorem replay {body : List Nat} {a : Frame} {fuel : Nat} {r : Result}
    (ok : run body a h fuel s = some r) :
    (∀ v ∈ s.events, v ∈ r.log) ∧
    ((∀ v ∈ r.log, h v = k v) → run body a k fuel s = some r) := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ fuel ih =>
    rw [run] at ok ⊢
    cases found : body[s.pc]? with
    | none => simp [found] at ok
    | some raw =>
      simp only [found,Option.bind_eq_bind,Option.bind_some] at ok ⊢
      cases got : CodeC10Word.decode raw with
      | none => simp [got] at ok
      | some word =>
        simp only [got,Option.bind_some] at ok ⊢
        split
        · rename_i ret
          rw [ite_eq_left ret] at ok
          refine ⟨?_,fun _ => ok⟩
          simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
          obtain ⟨_,_,_,_,rfl⟩ := ok
          simp
        · rename_i cont
          rw [ite_eq_right cont] at ok
          split
          · rename_i trap
            rw [ite_eq_left trap] at ok
            refine ⟨?_,fun _ => ok⟩
            iterate 2 (all_goals try split at ok)
            all_goals simp [Option.bind_eq_some_iff] at ok
            all_goals obtain ⟨_,_,rfl⟩ := ok
            all_goals simp
          · rename_i go
            rw [ite_eq_right go] at ok
            simp only [Option.bind_eq_some_iff] at ok ⊢
            obtain ⟨u,first,last⟩ := ok
            obtain ⟨pre,change⟩ := next (k := k) s word first
            obtain ⟨post,tail⟩ := ih last
            exact ⟨fun v hit => post _ (pre v hit),fun same =>
              ⟨u,change (fun v hit => same v (post v hit)),tail same⟩⟩

def inspect (file : CodeImage.File) (i : Input) :=
  invoke (load file) i.method (flag i) (reply i)

theorem actual {f : CodeImage.File} (ok : check f = true) (i : Input) :
    inspect f i = some (spec (select i)) := by
  have ran := CodeC10SeedTrace.image ok (select i)
  unfold interpret execute at ran
  rw [(CodeSeedGuards.frame i).1,(CodeSeedGuards.frame i).2] at ran
  exact (replay ran).2 (answers i)

def decode (file : CodeImage.File) (i : Input) := (inspect file i).bind (parse i.method)

theorem decoded {f : CodeImage.File} (h : check f = true) (i : Input) :
    decode f i = expected (select i) := by
  rw [decode,actual h,Option.bind_some]
  conv => lhs; arg 1; rw [← (CodeSeedGuards.frame i).1]
  exact recognized _

end SoraSwap.CodeC10SeedReplay
