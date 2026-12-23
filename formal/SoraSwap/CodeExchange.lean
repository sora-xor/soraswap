/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSwap
import SoraSwap.CodeUser

/-!
Join the authority capture, router debit, arguments to the pool, result
load and router credit. The pool may return any word. Assume the replay
of the three reload instructions agrees with their actual interpreter
on the destination register. No pool price equation is assumed or proved.
-/
namespace SoraSwap.CodeExchange
open CodeSwap (owner debit credit swap asset through both Route)
open CodeAlias (Machine bank)
open CodeImage (text Root)
open CodePolicy (Loaded)
open CodeCatalog (Card)
open CodePassage (previous History)
open CodeSelection (Algebra eval)
open CodeOrigin (term start)
open CodeDelivery (values observe Preserves)
open CodeTargets (Hash Directory)

variable {x : Loaded} {files : List Loaded} {hash : Hash} {dir : Directory}
  {base : Bool} {α β : Type} {r : Root} {c : Card} {xs stack : List Nat}

def middle (base : Bool) (before : List Nat) :=
  previous (start (credit base)) 24 ++ both (debit base) before

def context (x : Loaded) (m : Machine α) (a : Algebra α) (xs : List Nat) :=
  { a with reg := bank (text x.file) m xs, authority := m.authority }

def pool (x : Loaded) (m : Machine α) (alg : CodeRegisters.Algebra α)
    (base : Bool) (before : List Nat) :=
  { alg with external := bank (text x.file) m (through base ++ before) }

def account (a : Algebra α) := eval a (term (.state 16 1))

def token (a : Algebra α) (base : Bool) := eval a (term (asset base).2)

theorem retained (m : Machine α) {t : CodeFlow.Text} {i : Nat} (before steps : List Nat)
    (kept : ∀ j ∈ steps, CodeAlias.writes (CodeFlow.fetch t j) i = false) :
    bank t m (steps ++ before) i = bank t m before i := by
  induction steps with
  | nil => rfl
  | cons j tail ih =>
    have safe := kept j List.mem_cons_self
    simp only [List.cons_append,bank,CodeAlias.update,safe,Bool.false_eq_true,↓reduceIte]
    exact ih fun k h => kept k (List.mem_cons_of_mem j h)

theorem authority (aliases : CodeUser.All files) (mem : x ∈ files) (name : x.file.owner = owner)
    (bound : CodeOrigins.Bound x c) (trader : CodeUser.aliases c = [("trader",.reg 8)])
    (root : r ∈ x.directory)
    (h : History (text x.file) (r.address / 4) ⟨start c,stack⟩ xs) (m : Machine α) :
    bank (text x.file) m xs 8 = m.authority := by
  obtain ⟨p,ok⟩ := aliases x mem c bound.member (by simp [trader])
  have reg := ok.names
  rw [trader] at reg
  have same : 8 = p.reg := by simpa using congrArg (fun z => z.head?.map Prod.snd) reg
  rw [same]
  exact CodeUser.router name (CodeUser.selection ok root h) m

theorem transfer {a : Algebra α} {p : CodePublish.Primitives α} {v : α → β}
    (bound : CodeOrigins.Bound x c) (op : c.op = .transfer) (keep : Preserves c a p v) :
    observe x.file c a p v = some ((values c a).map v) := by
  obtain ⟨regs,prepared,got⟩ := bound.delivery.selection.operands _ a
  have frame := CodeIsolation.delivered (x := x) (a := ⟨p,regs,v⟩) bound.delivery.publication
    (by unfold CodeIsolation.Keeps; dsimp; rw [got]; exact keep)
  rw [values,← got]
  simp only [observe,CodeDelivery.release,prepared,Option.bind_eq_bind,Option.bind_some]
  rw [op] at frame ⊢
  exact frame

/-- The pool setup and the decoded result access use the same arithmetic,
    frame pointer and location. Memory at return may differ arbitrarily. -/
theorem exchange (route : Route x hash dir base) (aliases : CodeUser.All files)
    (mem : x ∈ files) (root : r ∈ x.directory)
    (h : History (text x.file) (r.address / 4) ⟨(credit base).pc,stack⟩ xs) :
    ∃ before, xs = both (credit base) (middle base before) ∧
    ∀ (α β : Type) (m : Machine α) (a : Algebra α) (alg : CodeRegisters.Algebra α)
      (after : α → Nat → α) (p q : CodePublish.Primitives α) (v : α → β),
      let input := context x m a before
      let output := context x m a (middle base before)
      let call := pool x m alg base before
      ∃ sent read,
        CodeRegisters.prepare x.file call (swap base) 19 = some sent ∧
        sent.stores.map CodeRegisters.Store.value = [input.reg 24,input.reg 9] ∧
        sent.reg 15 = alg.number 1 ∧
        CodeRegisters.prepare x.file {alg with load := after} (start (credit base)) 3 = some read ∧
        read.reg 5 = after (sent.reg 14) 0 ∧
        (Preserves (debit base) input p v →
          observe x.file (debit base) input p v =
            some ([m.authority,account a,token a base,input.reg 24,a.zero].map v)) ∧
        (output.reg 5 = read.reg 5 → Preserves (credit base) output q v →
          observe x.file (credit base) output q v =
            some ([account a,m.authority,token a (!base),after (sent.reg 14) 0,a.zero].map v)) := by
  obtain ⟨before,saved,_,cut,first,last⟩ := route.path _ root _ _ h
  refine ⟨before,cut,?_⟩
  intro γ δ m a alg after p q v input output call
  have name : x.file.owner = owner := route.debitBound.delivery.selection.owner
  have left : input.reg 8 = m.authority := authority aliases mem name route.debitBound
    (by cases base <;> rfl) root first m
  have right : output.reg 8 = m.authority := authority aliases mem name route.creditBound
    (by cases base <;> rfl) root last m
  have safe := route.intact
  simp only [CodeSwap.stable,List.all_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at safe
  have amount : call.external 24 = input.reg 24 := retained m before (through base) fun i hi =>
    (safe i hi).1
  have minimum : call.external 9 = input.reg 9 := retained m before (through base) fun i hi =>
    (safe i hi).2
  obtain ⟨sent,ran,dst,size,args⟩ := route.args γ call
  obtain ⟨read,loaded,result,_⟩ := route.result γ {alg with load := after}
  have location : read.reg 5 = after (sent.reg 14) 0 := by rw [dst]; exact result
  refine ⟨sent,read,ran,by rw [args,amount,minimum],size,loaded,location,?_,?_⟩
  · intro keep
    rw [transfer route.debitBound rfl keep,← left]
    cases base <;> rfl
  · intro reload keep
    rw [transfer route.creditBound rfl keep,← right,← location,← reload]
    cases base <;> rfl

end SoraSwap.CodeExchange
