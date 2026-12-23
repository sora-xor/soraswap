/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetPrincipal
import SoraSwap.AmountBinding
import SoraSwap.AmountRoute
import SoraSwap.AmountConsistency
import SoraSwap.AssetPermit

/-!
A proposed path must belong to the root and match the entire approval.
Use the exact site word, including ordinals, to enforce signed operands
through positional and named helper calls. Guard truth is not inferred.
-/
namespace SoraSwap.AssetAlignment
open AssetPath (Site Rule Runs)
open AssetBinding (Binding)
open AssetIntent (Ticket)
open AssetPermit (Approval Issued)
open AssetInstruction (Resolution)
open AssetABI (Signature)
open AssetOperands (Matched)
open CanonicalRequest (Bytes Request)
open MultiSigner (Directory)

variable {n : Nat} {fs : List AssetBinding.Function} {ρ : Resolution n} {t : Ticket}
  {ss : List Site} {ops : List (Ledger.Op n)}

def alignFrom (fs : List AssetBinding.Function) (ρ : Resolution n) (t : Ticket) :
    Nat → List Site → List (Ledger.Op n) → Bool
  | _, [], [] => true
  | i, site :: sites, op :: more =>
    (AssetBinding.bind fs site).any (fun b =>
      AssetOperands.check ρ t b op && AssetPrincipal.check ρ t b i op &&
        AmountBinding.check ρ t b i op) &&
      alignFrom fs ρ t (i + 1) sites more
  | _, _, _ => false

def align (fs : List AssetBinding.Function) (ρ : Resolution n) (t : Ticket) :=
  fun ss ops => alignFrom fs ρ t 0 ss ops &&
    AmountRoute.accepts fs t.signature.root ss ops && AmountConsistency.accepts fs ρ t ss ops

def Pair (fs : List AssetBinding.Function) (ρ : Resolution n) (t : Ticket)
    (i : Nat) (site : Site) (op : Ledger.Op n) : Prop :=
  ∃ b, AssetBinding.bind fs site = some b ∧ Matched ρ t b op ∧ AssetPrincipal.Bound ρ t b i op ∧
    AmountBinding.Bound ρ t b i op

theorem sizes {i : Nat} (ok : alignFrom fs ρ t i ss ops = true) : ss.length = ops.length := by
  induction ss generalizing i ops with
  | nil => cases ops <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ops with
    | nil => contradiction
    | cons => exact congrArg Nat.succ (ih (Bool.and_eq_true_iff.mp ok).2)

theorem aligned {i : Nat} (ok : alignFrom fs ρ t i ss ops = true)
    {first last : List (Ledger.Op n)} {o : Ledger.Op n} (seq : ops = first ++ o :: last) :
    ∃ before site after, ss = before ++ site :: after ∧
      before.length = first.length ∧ after.length = last.length ∧
      Pair fs ρ t (first.length + i) site o := by
  subst ops
  induction first generalizing i ss with
  | nil =>
    cases ss with
    | nil => contradiction
    | cons s ss =>
      rw [List.nil_append,alignFrom,Bool.and_eq_true,Option.any_eq_true] at ok
      obtain ⟨⟨b,h,pass⟩,rest⟩ := ok
      obtain ⟨prior,amount⟩ := Bool.and_eq_true_iff.mp pass
      obtain ⟨args,source⟩ := Bool.and_eq_true_iff.mp prior
      rw [List.length_nil,Nat.zero_add]
      exact ⟨[],s,ss,rfl,rfl,sizes rest,b,h,AssetOperands.checked args,AssetPrincipal.check_iff.mp source,
        AmountBinding.check_iff.mp amount⟩
  | cons x xs ih =>
    cases ss with
    | nil => contradiction
    | cons s ss =>
      rw [List.cons_append,alignFrom,Bool.and_eq_true] at ok
      obtain ⟨before,site,after,rfl,l,r,pair⟩ := ih ok.2
      rw [List.length_cons,Nat.add_right_comm]
      exact ⟨s :: before,site,after,rfl,congrArg Nat.succ l,r,pair⟩

def review (network : Bytes) (users : Directory) (sigs : List Signature) (ρ : Resolution n)
    (table : List Rule) (fs : List AssetBinding.Function) (word : Ticket → List Site)
    (a : Approval n) : Bool :=
  let ss := word a.ticket
  table.any (fun r => decide (r.entry.name = a.ticket.signature.root) &&
    AssetPath.accepts id r.entry.name r.body ss) &&
  (AssetPermit.compile network users sigs ρ a).any (align fs ρ a.ticket ss)

variable {network : Bytes} {users : Directory} {sigs : List Signature} {table : List Rule}
  {word : Ticket → List Site} {book : List (Approval n)} {a : Approval n}
  {k : Nat} {req : Request}

theorem checked (pass : book.all (review network users sigs ρ table fs word) = true)
    (issued : Issued network users sigs ρ book k req ops a) :
    (∃ r ∈ table, r.entry.name = a.ticket.signature.root ∧
       Runs r.entry.name r.body (word a.ticket)) ∧
    align fs ρ a.ticket (word a.ticket) ops = true := by
  have valid := List.all_eq_true.mp pass _ issued.record.1
  have h := AssetPermit.compile_iff.mpr ⟨issued.valid,issued.issued⟩
  simpa only [review,h,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq,
    AssetPath.exact_sites,Option.any_some] using valid

def Located (table : List Rule) (fs : List AssetBinding.Function) (ρ : Resolution n)
    (word : Ticket → List Site) (t : Ticket) (first : List (Ledger.Op n))
    (o : Ledger.Op n) (last : List (Ledger.Op n)) : Prop :=
  ∃ r ∈ table, r.entry.name = t.signature.root ∧ Runs r.entry.name r.body (word t) ∧
    ∃ before s after b f labels,
      word t = before ++ s :: after ∧ before.length = first.length ∧ after.length = last.length ∧
      AssetBinding.bind fs s = some b ∧ f ∈ fs ∧ f.name = t.signature.root ∧
      f.params = t.signature.keys ∧ s.stack.reverse = t.signature.root :: labels ∧
      AssetBinding.Chain fs s.ordinal s.kind f labels b.calls b.write ∧ Matched ρ t b o ∧
      AssetPrincipal.Bound ρ t b first.length o ∧ AmountBinding.Bound ρ t b first.length o

theorem locate (cert : AssetBinding.Complete table sigs fs)
    (pass : book.all (review network users sigs ρ table fs word) = true)
    (issued : Issued network users sigs ρ book k req ops a)
    {first last : List (Ledger.Op n)} {o : Ledger.Op n} (seq : ops = first ++ o :: last) :
    Located table fs ρ word a.ticket first o last := by
  obtain ⟨⟨r,mem,root,path⟩,ok⟩ := checked pass issued
  obtain ⟨l,s,u,cut,start,finish,b,h,matchOp⟩ := aligned (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1 seq
  have seen := path.sites s (by rw [cut]; simp)
  obtain ⟨b',f,labels,h',all⟩ := cert.site mem seen issued.valid.declared root.symm
  cases Option.some.inj (h'.symm.trans h)
  obtain ⟨entry,name,params,stack,chain⟩ := all
  exact ⟨r,mem,root,path,l,s,u,b,f,labels,cut,start,finish,h,entry,name,params,stack,chain,matchOp⟩

end SoraSwap.AssetAlignment
