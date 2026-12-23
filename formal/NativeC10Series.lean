/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Batch

/-!
Compose receipts in ledger order. The next receipt starts at the previous
native store and application balance sheet, with the same layout, account
encoding, chain discriminant, signer directory and protected users.
-/
namespace SoraSwap.NativeC10Series
open Iroha (AssetKey replay)
open NativeC10Consent (Users)
open NativeScale (Layout)
open NativeProgram (Store)
open NativeOwnerRules (Encoding)
open NativeC10Batch (Piece Paid)
open NativeOwnerRules (owner)
open MultiSigner (Step events ledger)
open SignerTimeline (Population)
open PostedHistory (Batch posted)
open NativePosting (Tagged selected full auxiliary Reconciled)
open NativeWallet (paid volume)
open Native (debit total)

variable {n : Nat} {chain : UInt16} {p : Population} {enc : Encoding}
  {m : Layout n} {users : Users} {s : Ledger.State n} {w u v : Store}
  {steps head tail : List (Step p n)} {ts left right : List Tagged}
  {b : Batch n} {bs first rest : List (Batch n)}

inductive Series (chain : UInt16) (p : Population) (enc : Encoding) (m : Layout n) (users : Users) :
    Ledger.State n → Store → Store → List (Step p n) → List Tagged → List (Batch n) → Prop
  | nil (start store) : Series chain p enc m users start store store [] [] []
  | cons {start store next last xs ys a z b bs} :
      Piece chain p enc m users start store next xs a b →
      Series chain p enc m users (ledger start xs) next last ys z bs →
      Series chain p enc m users start store last (xs ++ ys) (a ++ z) (b :: bs)

theorem append (one : Series chain p enc m users s w u head left first)
    (two : Series chain p enc m users (ledger s head) u v tail right rest) :
    Series chain p enc m users s w v (head ++ tail) (left ++ right) (first ++ rest) := by
  induction one with
  | nil => exact two
  | cons piece _ ih =>
    rw [SharedSeries.ledger_append] at two
    rw [List.append_assoc,List.append_assoc,List.cons_append]
    exact .cons piece (ih two)

def entries (m : Layout n) (bs : List (Batch n)) :=
  (bs.flatMap Batch.ops).map m.event

structure Replayed (chain : UInt16) (p : Population) (enc : Encoding) (m : Layout n) (users : Users)
    (s : Ledger.State n) (w v : Store) (steps : List (Step p n)) (ts : List Tagged)
    (bs : List (Batch n)) : Prop where
  signedBy : SharedSeries.Signed s steps
  credentials : NativeC10User.localCheck (events steps) = true
  order : posted s steps = bs
  witness : ∀ b ∈ bs, ∃ id req, Paid chain p steps b id req ∧
    ∀ op ∈ b.ops, ∀ key, 0 < paid key (m.event op) → users key.account = true →
      key.account = owner enc (p.verification id)
  accounting : Reconciled w.numeric.ledger ts v.numeric.ledger
  ordered : selected ts = entries m bs
  zero : ∀ (k : AssetKey), users k.account = true → auxiliary debit k w.numeric.ledger ts = 0

theorem combine {l a z : Iroha.Ledger} (first : Reconciled l left a)
    (rest : Reconciled a right z) : Reconciled l (left ++ right) z := by
  apply NativePosting.account
  · rw [NativePosting.full_append,Iroha.replay_append,first.replayed]
    exact rest.replayed
  · intro d e mem
    rw [NativePosting.full_append,List.mem_append] at mem
    exact mem.elim (first.keeps d e) (rest.keeps d e)
  · intro e mem
    rw [NativePosting.selected_append,List.mem_append] at mem
    exact mem.elim (first.kind e) (rest.kind e)

theorem retain {id : Nat} {req : CanonicalRequest.Accepted}
    (one : Paid chain p head b id req) (sub : events head ⊆ events steps) :
    Paid chain p steps b id req := by
  obtain ⟨tag,⟨delivery,sig,mem,request,bound,pair⟩,who⟩ := one
  exact ⟨tag,⟨delivery,sig,sub mem,request,bound,pair⟩,who⟩

theorem replayed (runs : Series chain p enc m users s w v steps ts bs) :
    Replayed chain p enc m users s w v steps ts bs := by
  induction runs with
  | nil =>
    refine ⟨?_,rfl,rfl,by simp,?_,rfl,fun _ _ => rfl⟩
    · intro l x r t cut
      simp at cut
    · exact NativePosting.account rfl (by simp [full]) (by simp [selected])
  | @cons start store next last xs ys a z item more piece _ ih =>
    have split : events (xs ++ ys) = events xs ++ events ys := by simp [events]
    refine ⟨piece.signedBy.append ih.signedBy,?_,?_,?_,combine piece.ledger ih.accounting,?_,?_⟩
    · rw [split,NativeC10User.localCheck,CredentialBinding.append]
      exact Bool.and_eq_true_iff.mpr ⟨piece.credentials,ih.credentials⟩
    · rw [PostedHistory.append,piece.postedOnce,ih.order]
      rfl
    · intro current mem
      rcases List.mem_cons.mp mem with eq|inside
      · subst current
        obtain ⟨id,req,proof,guards⟩ := piece.signer
        exact ⟨id,req,retain proof (by rw [split]; exact List.subset_append_left ..),guards⟩
      · obtain ⟨id,req,proof,guards⟩ := ih.witness _ inside
        exact ⟨id,req,retain proof (by rw [split]; exact List.subset_append_right ..),guards⟩
    · simp only [NativePosting.selected_append,piece.journal,ih.ordered,entries,List.flatMap_cons,
        List.map_append]
    · intro k guard
      rw [NativePosting.auxiliary_append _ _ piece.ledger.replayed,piece.zero k guard,ih.zero k guard]

theorem gross (runs : Series chain p enc m users s w v steps ts bs)
    (k : AssetKey) (guard : users k.account = true) :
    NativeC10Debits.outgoing k w.numeric.ledger (full ts) =
      (entries m bs).filter (fun e => decide (0 < paid k e)) ∧
    total debit k w.numeric.ledger (full ts) = volume (paid k) (entries m bs) ∧
    ∀ pre post, full ts = pre ++ post →
      ∃ middle, replay pre w.numeric.ledger = .ok middle ∧
        total debit k w.numeric.ledger pre ≤ volume (paid k) (entries m bs) ∧
        w.numeric.ledger.amount k ≤ middle.amount k + total debit k w.numeric.ledger pre := by
  have h := replayed runs
  have all := h.accounting
  have free := h.zero k guard
  rw [← h.ordered]
  refine ⟨NativeC10Debits.ordered all.replayed all.kind free,by rw [all.debits,free,Nat.add_zero],?_⟩
  intro pre post cut
  obtain ⟨left,right,path,prior,_⟩ := List.map_eq_append_iff.mp cut
  change full left = pre at prior
  obtain ⟨u,first,_,sum⟩ := NativePosting.cut all path
  have eq := sum debit k
  have zero : auxiliary debit k w.numeric.ledger left = 0 := by omega
  have cost := first.debits k
  have balance := first.balances k
  rw [prior,zero,Nat.add_zero] at cost
  rw [zero] at balance
  refine ⟨u,prior ▸ first.replayed,?_,by omega⟩
  rw [cost,path,NativePosting.selected_append,volume,volume,List.map_append,List.sum_append]
  exact Nat.le_add_right ..

end SoraSwap.NativeC10Series
