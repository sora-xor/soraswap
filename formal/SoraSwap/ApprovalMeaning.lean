/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.InstructionMeaning

/-! Positional semantics for an entire approval, including repeated lines. -/
namespace SoraSwap.ApprovalMeaning
open AssetInstruction (Instruction Resolution Input Decoded Describes issue)
open AssetPermit (Approval Issued)
open AssetValues (Values)
open CanonicalRequest (Bytes Request)
open AssetABI (Complete Signature)
open MultiSigner (Directory)

variable {n : Nat} {ρ : Resolution n} {actor : String} {src : Input} {vs : Values}
  {lines : List (Instruction n)} {ops : List (Ledger.Op n)}
  {network : Bytes} {users : Directory} {sigs : List Signature} {entries : List AssetAccess.Entry}
  {k : Nat} {req : Request} {book : List (Approval n)} {a : Approval n}

def Program (ρ : Resolution n) (actor : String) (src : Input)
    (lines : List (Instruction n)) (ops : List (Ledger.Op n)) :=
  lines.length = ops.length ∧
  ∀ (i : Nat) (line : Instruction n) (op : Ledger.Op n), lines[i]? = some line → ops[i]? = some op → Describes ρ actor src line op

theorem cons {line : Instruction n} {op : Ledger.Op n} :
    Program ρ actor src (line :: lines) (op :: ops) ↔
      Describes ρ actor src line op ∧ Program ρ actor src lines ops := by
  constructor
  · rintro ⟨size,all⟩
    exact ⟨all 0 _ _ rfl rfl,Nat.succ.inj size,fun i l o => all (i+1) l o⟩
  · rintro ⟨first,size,rest⟩
    refine ⟨congrArg Nat.succ size,?_⟩
    intro i l o lhs rhs
    cases i with
    | zero => cases lhs; cases rhs; exact first
    | succ i => exact rest i l o lhs rhs

theorem exact (read : Decoded src vs) (unique : src.signature.keys.Nodup) :
    lines.mapM (issue ρ actor vs) = some ops ↔ Program ρ actor src lines ops := by
  induction lines generalizing ops with
  | nil =>
    cases ops <;> simp [Program]
  | cons line lines ih =>
    cases ops with
    | nil => simp [Program,List.mapM_cons,Option.bind_eq_some_iff]
    | cons op ops =>
      rw [cons]
      simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,List.cons.injEq,← InstructionMeaning.exact read unique,← ih]
      constructor
      · rintro ⟨_,h,_,e,rfl,rfl⟩
        exact ⟨h,e⟩
      · rintro ⟨h,e⟩
        exact ⟨_,h,_,e,rfl,rfl⟩

structure Interpreted (network : Bytes) (users : Directory) (sigs : List Signature)
    (ρ : Resolution n) (k : Nat) (req : Request) (a : Approval n)
    (vs : Values) (ops : List (Ledger.Op n)) : Prop where
  key : a.ticket.key = k
  request : a.ticket.request = req
  valid : AssetIntent.Valid network users sigs a.ticket
  decoded : Decoded a.input vs
  ordered : AssetValues.schema vs = a.ticket.signature.params
  once : (vs.map Prod.fst).Nodup
  faithful : ∀ x ∈ vs, (x.1,x.2.text) ∈ a.ticket.args
  complete : ∀ x ∈ a.ticket.args, ∃ v, (x.1,v) ∈ vs ∧ v.text = x.2
  program : Program ρ (users k).account a.input a.lines ops

theorem issued (abi : Complete entries sigs) :
    Issued network users sigs ρ book k req ops a ↔
      book.filter (AssetPermit.matchesRequest k req) = [a] ∧
        ∃ vs, Interpreted network users sigs ρ k req a vs ops := by
  constructor
  · intro ok
    obtain ⟨_,key,request⟩ := ok.record
    obtain ⟨args,read,compiled⟩ := ok.issued
    obtain ⟨order,nd,faith,all⟩ := AssetValues.complete abi ok.valid read
    rw [key] at compiled
    exact ⟨ok.sole,args,key,request,ok.valid,read,order,nd,faith,all,
      (exact read (abi.safe _ ok.valid.declared).1).mp compiled⟩
  · rintro ⟨one,args,h⟩
    refine ⟨one,h.valid,args,h.decoded,?_⟩
    rw [h.key]
    exact (exact h.decoded (abi.safe _ h.valid.declared).1).mpr h.program

theorem unique (abi : Complete entries sigs)
    (one : Interpreted network users sigs ρ k req a vs ops)
    {ys : Values} {more : List (Ledger.Op n)}
    (two : Interpreted network users sigs ρ k req a ys more) :
    vs = ys ∧ ops = more := by
  have eq := Option.some.inj (one.decoded.symm.trans two.decoded)
  subst ys
  have compile := exact (ρ := ρ) (actor := (users k).account) (lines := a.lines) (ops := ops)
    one.decoded (abi.safe _ one.valid.declared).1
  exact ⟨rfl,Option.some.inj ((compile.mpr one.program).symm.trans
    ((exact one.decoded (abi.safe _ one.valid.declared).1).mpr two.program))⟩

end SoraSwap.ApprovalMeaning
