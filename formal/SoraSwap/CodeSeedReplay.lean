/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSeedStep

/-!
Changing replies outside the recorded queries cannot change execution.
This permits replay on the host computed from the actual call and book,
without giving the interpreter a path, branch choices or a final state.
-/
namespace SoraSwap.CodeSeedReplay
open CodeSeedMachine
open CodeSeedBlocks (Program)

variable {s t : State} {h k : Host} {w : Nat}

def Stable (s : State) (f : Host → Option State) : Prop :=
  ∀ {h k : Host} {t}, f h = some t →
    (∀ v ∈ s.events, v ∈ t.events) ∧
    ((∀ v ∈ t.events, h v = k v) → f k = some t)

set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

theorem nestedKeeps (s : State) (ok : nested s = some t) :
    ∀ v ∈ s.events, v ∈ t.events := by
  unfold nested at ok
  iterate 3 (all_goals split at ok <;> try contradiction)
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,ok⟩ := ok
  split at ok
  all_goals simp only [Option.bind_eq_some_iff,store] at ok
  all_goals try obtain ⟨_,_,ok⟩ := ok
  all_goals try split at ok
  all_goals simp [Option.bind_eq_some_iff] at ok
  all_goals grind [State.reply,State.put,State.record]

theorem services (s : State) (w : Nat) : Stable s (fun h => service h s w) := by
  intro h k t ok
  simp only [service] at ok ⊢
  split
  all_goals simp only [*,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq,
    Option.pure_def,guard] at ok ⊢
  all_goals try grind [State.reply,State.put,State.record]

  all_goals try exact ⟨by exact nestedKeeps _ ok,fun _ => ok⟩
  all_goals
    refine ⟨?_,fun _ => ok⟩
    try obtain ⟨_,_,ok⟩ := ok
    repeat' first | contradiction | split at ok
    all_goals simp only [Option.bind_eq_some_iff,Option.some.injEq] at ok
    all_goals grind [State.reply,State.put,State.record]

theorem next (s : State) (w : Nat) : Stable s (fun h => step h s w) := by
  intro h k t ok
  simp only [step] at ok ⊢
  split
  all_goals simp only [*] at ok ⊢
  all_goals try exact services {s with pc := s.pc + 1} w ok
  all_goals
    refine ⟨?_,fun _ => ok⟩
    try simp only [call,store,Option.bind_eq_bind,Option.pure_def] at ok
    iterate 3 (all_goals try split at ok)
    all_goals try simp only [Option.bind_eq_some_iff,Option.some.injEq] at ok
    all_goals grind [State.put,State.record]

theorem replay {body : Program} {a : Frame} {fuel : Nat} {r : Result}
    (ok : run body a h fuel s = some r) :
    (∀ v ∈ s.events, v ∈ r.log) ∧
    ((∀ v ∈ r.log, h v = k v) → run body a k fuel s = some r) := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ fuel ih =>
    rw [run] at ok ⊢
    cases found : body.fetch s.pc with
    | none => simp [found] at ok
    | some word =>
      simp only [found,Option.bind_eq_bind,Option.bind_some] at ok ⊢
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

end SoraSwap.CodeSeedReplay
