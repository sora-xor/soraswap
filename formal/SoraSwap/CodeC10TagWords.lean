/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10TagTree

/-! Decode scalar C10 data instructions before tag replay. The projection
checks canonical words and the data result, not program order, control
flow or the owner's separate frame and memory admission. -/
namespace SoraSwap.CodeC10TagWords
open CodeC10Word (Inst decode encode)
open CodeC10Image (File)
open CodeC10GuestISA (Action Reply lower eval update)
open CodeC10WordMemory (applyStore load valid)
open CodeC10TagStage (Stage Sound)
open CodeC10TagMachine (Event step run)
open CodeC10Region (Store)

def scalar (slots : Nat) : Action → Option Event
  | .binary op d x y => some (.binary op d x y)
  | .immediate op d x k => some (.immediate op d x k)
  | .constant d v => some (.constant d v)
  | .load d x k => some (.load d x k)
  | .store r x k => some (.store r x k slots)
  | _ => none

def result (p : Stage) (a : Action) :=
  eval p.vm.regs.words (fun addr => some (load p.vm.mem addr)) (fun _ => none) a

def Agrees (p q : Stage) (a : Action) :=
  ∃ r, result p a = some r ∧ q.vm.regs.words = update p.vm.regs.words r ∧
    q.vm.mem = r.stores.foldl applyStore p.vm.mem

inductive Record where
  | data (word slots : Nat)
  | input (word : Nat) (envelope : Store) (slots : Nat)
  | hostWrite (w : Store) (slots : Nat)

def translate (f : File) : Record → Option Event
  | .data w n => ((decode w).bind (lower f)).bind (scalar n)
  | .input w data n => if decode w = some (.syscall 0xfd) then some (.receive data n) else none
  | .hostWrite w n => some (.publish w n)

def events (f : File) : List Record → Option (List Event)
  | [] => some []
  | r::rs => do
    let e ← translate f r
    return e :: (← events f rs)

def Evidence (f : File) (p q : Stage) : Record → Prop
  | .data w n => ∃ i a e, decode w = some i ∧ encode i = w ∧ lower f i = some a ∧
      scalar n a = some e ∧ step p e = some q ∧ Agrees p q a
  | .input w data n => w = encode (.syscall 0xfd) ∧ step p (.receive data n) = some q
  | .hostWrite w n => step p (.publish w n) = some q

inductive History (f : File) : Stage → List Record → Stage → Prop where
  | nil {p} : History f p [] p
  | cons {p t q r rs} : Evidence f p t r → History f t rs q → History f p (r::rs) q

variable {p q : Stage} {a : Action} {e : Event} {es : List Event}
    {slots : Nat} {r : Record} {rs : List Record} {f : File}

theorem agrees (act : scalar slots a = some e) (go : step p e = some q) : Agrees p q a := by
  cases a with
  | binary | constant | immediate =>
    cases Option.some.inj act
    rw [step] at go
    split at go
    · cases Option.some.inj go
      exact ⟨_,rfl,rfl,rfl⟩
    · contradiction
  | load =>
    cases Option.some.inj act
    obtain ⟨_,_,_,_,_,_,rfl⟩ := CodeC10TagMachine.fetched go
    exact ⟨_,rfl,rfl,rfl⟩
  | store src base disp =>
    cases Option.some.inj act
    have written := (CodeC10TagMachine.saved go).2.2
    obtain ⟨_,_,_,rfl⟩ := CodeC10TagStage.pushed.mp written
    rw [CodeC10TagMachine.step,CodeC10TagMachine.save] at go
    dsimp only at go
    split at go
    · rename_i ok
      have address : valid (CodeC10WordMemory.effective p.vm.regs.words base disp) := ok.2.2.2.1
      simp only [Agrees,result,eval,address,ite_true,Option.some.injEq]
      exact ⟨_,rfl,rfl,rfl⟩
    · contradiction
  | service | control | leave => contradiction

theorem evidence (translated : translate f r = some e) (go : step p e = some q) :
    Evidence f p q r := by
  cases r with
  | data w n =>
    simp only [translate,Option.bind_eq_some_iff] at translated
    obtain ⟨a,⟨i,word,lowered⟩,act⟩ := translated
    exact ⟨i,a,e,word,CodeC10Word.exactWord word,lowered,act,go,agrees act go⟩
  | input w data n =>
    rw [translate] at translated
    split at translated
    · rename_i word
      cases Option.some.inj translated
      exact ⟨(CodeC10Word.exactWord word).symm,go⟩
    · contradiction
  | hostWrite =>
    cases Option.some.inj translated
    exact go

theorem history (seen : events f rs = some es) (go : run p es = some q) : History f p rs q := by
  induction rs generalizing es p with
  | nil =>
    cases Option.some.inj seen
    cases Option.some.inj go
    exact .nil
  | cons r rs ih =>
    simp only [events,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at seen
    obtain ⟨e,first,_,more,rfl⟩ := seen
    obtain ⟨t,act,tail⟩ := Option.bind_eq_some_iff.mp go
    exact .cons (evidence first act) (ih more tail)

end SoraSwap.CodeC10TagWords
