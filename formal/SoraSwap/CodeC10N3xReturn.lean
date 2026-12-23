/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xTrace
import SoraSwap.CodeC10Steps

/-!
Check one balanced walk to a return per helper root. These witnesses
demonstrate existence in the control graph only. The universal prefix
and normal-return results place no restrictions on helper choices.
-/
namespace SoraSwap.CodeC10N3xReturn
open CodeFlow (Text State Inst edges)
open CodeC10Control (instruction)
open CodeC10Image (File text)
open CodeC10Flow (Step)
open CodeC10N3xTrace

def exampleChoice (i : Nat) := ![219,2082,2085,2264,2893].contains i

def dest (i : Nat) (stack : List Nat) (ins : Inst) :=
  match ins with
  | .branch d => if exampleChoice i then d else i+1
  | .ret => stack.headD 0
  | _ => (edges i ins).headD 0

def returns (t : Text) : Nat → Nat → List Nat → Bool
  | 0,_,_ => false
  | fuel+1,i,stack =>
    let ins := instruction t i
    if ins = .ret ∧ stack = [] then true else
    let j := dest i stack ins
    (CodeC10Steps.advance t i stack j).any fun next => returns t fuel j next

def targets : List Nat := [26,63,100,136,1964,2651,2871]

def check (f : File) :=
  let t := text f
  (targets.all fun i => returns t 1400 i []) &&
    (List.range t.size).all fun i =>
      !region i || match instruction t i with
        | .call d => targets.contains d
        | _ => true

variable {t : Text} {s u : State} {choose : Choices} {root fuel i : Nat}
  {stack : List Nat} {log : Writes} {f : File}

theorem lift (go : Step t s u) (suffix : List Nat) :
    Step t ⟨s.pc,s.stack ++ suffix⟩ ⟨u.pc,u.stack ++ suffix⟩ := by
  cases go with
  | ordinary plain edge => exact .ordinary plain edge
  | enter call => exact .enter call
  | leave ret => exact .leave ret

def Reaches (t : Text) (choose : Choices) (root : Nat) (suffix : List Nat) :=
  ∃ k out, Run t choose root ⟨k,suffix⟩ out ∧ instruction t k = .ret

theorem witness (ok : returns t fuel i stack = true)
    (suffix : List Nat) (either : suffix ≠ [] ∨ choose = exampleChoice)
    (run : Run t choose root ⟨i,stack ++ suffix⟩ log) :
    Reaches t choose root suffix := by
  induction fuel generalizing i stack log with
  | zero => contradiction
  | succ fuel ih =>
    simp only [returns] at ok
    split at ok
    · rename_i done
      rw [done.2,List.nil_append] at run
      exact ⟨_,_,run,done.1⟩
    · let j := dest i stack (instruction t i)
      cases h : CodeC10Steps.advance t i stack j with
      | none => rw [h] at ok; contradiction
      | some next =>
        have sel : Follows t choose ⟨i,stack ++ suffix⟩ ⟨j,next ++ suffix⟩ := by
          intro empty d branch
          have same := either.resolve_left (fun ne => ne (List.append_eq_nil_iff.mp empty).2)
          change instruction t i = .branch d at branch
          change j = if choose i then d else i+1
          simp [j,branch,dest,same]
        rw [h] at ok
        exact ih ok (.more run (lift (CodeC10Steps.step h) suffix) sel)

theorem successor {ins : Inst} (ok : outer i ins = true) (yes : (forecast choose i).2 = true) :
    ins = .ret ∨ (∃ d, ins = .call d) ∨
      ∃ j, i < j ∧ (∀ d, ins ≠ .call d) ∧ j ∈ edges i ins ∧ outcome choose i ins j := by
  obtain ⟨eq,name⟩ := progress choose ok
  rw [eq] at yes
  simp only [outer,Bool.and_eq_true] at ok
  cases ins with
  | bad | halt => contradiction
  | ret => exact .inl rfl
  | call d => exact .inr (.inl ⟨d,rfl⟩)
  | branch d =>
    have mark : atPC i table = .branch d := (Option.some.inj name).symm
    have gt := ok.1.2
    rw [mark,forward,decide_eq_true_eq] at gt
    refine .inr (.inr ⟨if choose i then d else i+1,by split <;> omega,by simp,
      by cases choose i <;> simp [edges],?_⟩)
    simp [outcome]
  | jump d =>
    by_cases addr : d = 57
    · subst d
      have mark : atPC i table = .reject := (Option.some.inj name).symm
      rw [mark] at yes
      contradiction
    · simp [kind,addr] at name
  | next =>
    exact .inr (.inr ⟨i+1,by omega,by simp,by simp [edges],by simp [outcome]⟩)
  | host id =>
    by_cases error : id = 4
    · subst id
      have mark : atPC i table = .reject := (Option.some.inj name).symm
      rw [mark] at yes
      contradiction
    · exact .inr (.inr ⟨i+1,by omega,by simp,by simp [edges,error],by simp [outcome]⟩)

theorem helpers (ok : check f = true) (live : i < (text f).size) (main : region i = true)
    {d : Nat} (call : instruction (text f) i = .call d) :
    returns (text f) 1400 d [] = true := by
  simp only [check,Bool.and_eq_true,List.all_eq_true] at ok
  exact ok.1 d (by simpa [main,call] using ok.2 i (List.mem_range.mpr live))

theorem finish (verified : Verified f) (ok : check f = true) (live : root < (text f).size)
    (writer : region root = true) (success : (forecast choose root).2 = true)
    {i : Nat} {log : Writes} (run : Run (text f) choose root ⟨i,[]⟩ log) :
    Reaches (text f) choose root [] := by
  obtain ⟨safe,eq⟩ := run.prefixInfo verified.valid live writer
  change i < (text f).size ∧ region i = true at safe
  have yes : (forecast choose i).2 = true := (congrArg Prod.snd eq.symm).trans success
  rcases successor (verified.valid.body i safe.1 safe.2) yes with
    ret | ⟨d,call⟩ | ⟨j,gt,plain,edge,selected⟩
  · exact ⟨_,_,run,ret⟩
  · have pushed := run.more (.enter call) (by simp [Follows,outcome,call])
    obtain ⟨k,out,there,done⟩ := witness (helpers ok safe.1 safe.2 call)
      [i+1] (Or.inl (by simp)) pushed
    exact finish verified ok live writer success
      (there.more (.leave done) (by simp [Follows]))
  · exact finish verified ok live writer success
      (run.more (.ordinary plain edge) (fun _ => selected))
termination_by (text f).size - i
decreasing_by all_goals omega

theorem tolerance (ok : check f = true) :
    Reaches (text f) exampleChoice 2871 [] := by
  simp only [check,Bool.and_eq_true,List.all_eq_true] at ok
  exact witness (ok.1 2871 (by decide)) [] (Or.inr rfl) .initial

end SoraSwap.CodeC10N3xReturn
