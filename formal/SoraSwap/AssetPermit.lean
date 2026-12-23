/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetInstruction

/-!
A book denotes independent approvals for specific requests. Search by
key and the *entire* request before interpreting the selected instructions.
Even two identical matching records are ambiguous. A malformed instruction
rejects the whole list, including all previously instantiated entries.
-/
namespace SoraSwap.AssetPermit
open AssetInstruction (Resolution Instruction Input Decoded Describes issue)
open AssetIntent (Ticket Valid)
open AssetABI (Signature)
open CanonicalRequest (Bytes Request Accepted)
open MultiSigner (Directory Call)
open Ledger (Op)

structure Approval (n : Nat) where
  ticket : Ticket
  lines : List (Instruction n)

variable {n : Nat} {network : Bytes} {users : Directory} {sigs : List Signature}
  {ρ : Resolution n} {book : List (Approval n)} {a : Approval n}
  {k : Nat} {r : Request} {ops : List (Op n)}

def Approval.input (a : Approval n) : Input := ⟨a.ticket.signature,a.ticket.args⟩

def matchesRequest (k : Nat) (r : Request) (a : Approval n) : Bool :=
  decide (a.ticket.key = k ∧ a.ticket.request = r)

def compile (network : Bytes) (users : Directory) (sigs : List Signature)
    (ρ : Resolution n) (a : Approval n) : Option (List (Op n)) :=
  if a.ticket.check network users sigs then do
    let vs ← AssetValues.decode a.ticket.args a.ticket.signature.params
    a.lines.mapM (issue ρ (users a.ticket.key).account vs)
  else none

def permits (network : Bytes) (users : Directory) (sigs : List Signature)
    (ρ : Resolution n) (book : List (Approval n)) : EffectAudit.Permits n :=
  fun k r => match book.filter (matchesRequest k r) with
    | [a] => compile network users sigs ρ a
    | _ => none

structure Issued (network : Bytes) (users : Directory) (sigs : List Signature)
    (ρ : Resolution n) (book : List (Approval n)) (k : Nat) (r : Request)
    (ops : List (Op n)) (a : Approval n) : Prop where
  sole : book.filter (matchesRequest k r) = [a]
  valid : Valid network users sigs a.ticket
  issued : ∃ vs, Decoded a.input vs ∧
    a.lines.mapM (issue ρ (users a.ticket.key).account vs) = some ops

theorem compile_iff : compile network users sigs ρ a = some ops ↔
    Valid network users sigs a.ticket ∧ ∃ vs, Decoded a.input vs ∧
      a.lines.mapM (issue ρ (users a.ticket.key).account vs) = some ops := by
  unfold compile
  split
  · rename_i yes
    rw [and_iff_right (AssetIntent.check_iff.mp yes)]
    exact Option.bind_eq_some_iff
  · rename_i no
    simp [← AssetIntent.check_iff,no]

theorem permits_iff : permits network users sigs ρ book k r = some ops ↔
    ∃ a, Issued network users sigs ρ book k r ops a := by
  constructor
  · unfold permits
    split
    · rename_i b sole
      intro ok
      obtain ⟨valid,issued⟩ := compile_iff.mp ok
      exact ⟨b,sole,valid,issued⟩
    · intro h; contradiction
  · rintro ⟨b,sole,valid,issued⟩
    rw [permits,sole]
    exact compile_iff.mpr ⟨valid,issued⟩

theorem Issued.record (h : Issued network users sigs ρ book k r ops a) :
    a ∈ book ∧ a.ticket.key = k ∧ a.ticket.request = r := by
  have mem : a ∈ book.filter (matchesRequest k r) := by rw [h.sole]; simp
  exact ⟨(List.mem_filter.mp mem).1,of_decide_eq_true (List.mem_filter.mp mem).2⟩

theorem Issued.unique (h : Issued network users sigs ρ book k r ops a)
    {b : Approval n} (mem : b ∈ book) (key : b.ticket.key = k)
    (req : b.ticket.request = r) : b = a := by
  have seen : b ∈ book.filter (matchesRequest k r) :=
    List.mem_filter.mpr ⟨mem,decide_eq_true ⟨key,req⟩⟩
  rwa [h.sole,List.mem_singleton] at seen

theorem ambiguous {b : Approval n} {l m z : List (Approval n)}
    (split : book = l ++ a :: m ++ b :: z)
    (left : matchesRequest k r a = true) (right : matchesRequest k r b = true) :
    permits network users sigs ρ book k r = none := by
  cases ok : permits network users sigs ρ book k r with
  | none => rfl
  | some ops =>
    obtain ⟨x,h⟩ := permits_iff.mp ok
    have bad := congrArg List.length h.sole
    simp only [split,List.filter_append,List.filter_cons_of_pos left,
      List.filter_cons_of_pos right,List.length_append,List.length_cons,List.length_nil] at bad
    omega

private theorem lengths {f : Instruction n → Option (Op n)} {ls : List (Instruction n)}
    (h : ls.mapM f = some ops) : ls.length = ops.length := by
  induction ls generalizing ops with
  | nil => cases h; rfl
  | cons l ls ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,
      Option.some.injEq] at h
    obtain ⟨_,_,_,rest,rfl⟩ := h
    exact congrArg Nat.succ (ih rest)

private theorem split_at {f : Instruction n → Option (Op n)} {ls : List (Instruction n)}
    {first last : List (Op n)} {o : Op n} (h : ls.mapM f = some (first ++ o :: last)) :
    ∃ left line right, ls = left ++ line :: right ∧ left.mapM f = some first ∧
      f line = some o ∧ right.mapM f = some last := by
  induction first generalizing ls with
  | nil =>
    cases ls with
    | nil => cases h
    | cons line right =>
      simp only [List.mapM_cons,List.nil_append,Option.bind_eq_bind,Option.bind_eq_some_iff,
        pure,Option.some.injEq,List.cons.injEq] at h
      obtain ⟨_,x,_,y,rfl,rfl⟩ := h
      exact ⟨[],line,right,rfl,rfl,x,y⟩
  | cons op first ih =>
    cases ls with
    | nil => cases h
    | cons l ls =>
      simp only [List.mapM_cons,List.cons_append,Option.bind_eq_bind,Option.bind_eq_some_iff,
        pure,Option.some.injEq,List.cons.injEq] at h
      obtain ⟨_,x,_,y,rfl,rfl⟩ := h
      obtain ⟨left,line,right,rfl,before,here,after⟩ := ih y
      exact ⟨l :: left,line,right,rfl,by rw [List.mapM_cons,x,before]; rfl,here,after⟩

theorem Issued.locate (h : Issued network users sigs ρ book k r ops a)
    {first last : List (Op n)} {o : Op n} (split : ops = first ++ o :: last) :
    ∃ left line right, a.lines = left ++ line :: right ∧ left.length = first.length ∧
      right.length = last.length ∧ Describes ρ (users k).account a.input line o := by
  obtain ⟨vs,decoded,all⟩ := h.issued
  rw [split,h.record.2.1] at all
  obtain ⟨left,line,right,seq,x,y,z⟩ := split_at all
  exact ⟨left,line,right,seq,lengths x,lengths z,AssetInstruction.correct decoded y⟩

def Uses (a : Approval n) (x : Call n) : Prop :=
  ∃ req : Accepted, x.tag = some (a.ticket.key,req) ∧ a.ticket.request = req.val

theorem single {sha : SignerAudit.Hashes} {bs front middle back : List (Call n)} {x y : Call n}
    (unique : (bs.map (EffectAudit.message sha)).Nodup)
    (split : bs = front ++ x :: middle ++ y :: back)
    (first : Uses a x) (second : Uses a y) : False := by
  rw [split,List.map_append,List.map_append] at unique
  have neq : EffectAudit.message sha x ≠ EffectAudit.message sha y :=
    (List.nodup_append.mp unique).2.2 _ (List.mem_append_right _ (by simp)) _ (by simp)
  obtain ⟨r₁,x₁,t₁⟩ := first
  obtain ⟨r₂,x₂,t₂⟩ := second
  apply neq
  simp only [EffectAudit.message,x₁,x₂,Option.map_some,← t₁,← t₂]

end SoraSwap.AssetPermit
