/- SPDX-License-Identifier: Apache-2.0 -/
import C10WireOperations

namespace WireAdmission
open SoraSwap
open NativeOwnerRules (Encoding)
open MultiSigner (Step ledger Call)
open PostedHistory (Batch posted batch)
open CodeC10Privacy (Packet Channel)
open SignerTimeline (Population)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open Iroha (LedgerEvent)
open NativeC10HistoryApproval (Signer)
open Ledger (Op)
open WireLocation (index)
open NativeScope (replayLedger)
open WireOperations (state)
open NativeC10Fresh (fresh accounts)
set_option Elab.async false

variable {n : Nat} {enc : Encoding} {chain : UInt16} {p : Population}
  {steps : List (Step p n)} {bs : List (Batch n)} {ps : List Packet} {forms : Codecs}
  {secrets : Credentials} {order : List (Option Channel)} {s : Ledger.State n}
  {u : Iroha.Ledger} {e : LedgerEvent} {k i : Nat} {b : Batch n} {op : Op n}
  {l z : Iroha.Ledger} {t : Ledger.State n}

/-- The principal state after any list of steps is determined by the
nonempty committed calls, even with failed or empty calls interspersed. -/
theorem postedReplay (s : Ledger.State n) (steps : List (Step p n)) :
    replayLedger s ((posted s steps).flatMap Batch.ops) = some (ledger s steps) := by
  induction steps generalizing s with
  | nil => rfl
  | cons h tail ih =>
    cases h with
    | observe e =>
      cases e with
      | send j event => cases event <;> exact ih s
      | _ => exact ih s
    | invoke call =>
      change replayLedger s (((EffectAudit.batches s (.invoke call :: SignerAudit.inputs tail)).map
        batch).flatMap Batch.ops) = some (ledger (Ledger.commit call.inv.auth s call.inv.ops) tail)
      rw [EffectAudit.batches,Ledger.commit]
      cases ran : Ledger.run call.inv.auth s call.inv.ops with
      | none => exact ih s
      | some u =>
        by_cases empty : call.inv.ops = []
        · rw [empty,Ledger.run] at ran
          cases ran
          simp only [empty,List.isEmpty_nil,ite_true]
          exact ih s
        · simp only [List.isEmpty_iff,empty,ite_false,List.map_cons,List.flatMap_cons]
          exact NativeScope.sequential.mpr ⟨u,NativeScope.replayed ran,ih u⟩

theorem isolate {auth : Ledger.Admit n} {xs : List (Op n)}
    (run : Ledger.run auth s xs = some t) (hit : xs[i]? = some op) :
    ∃ l z, Ledger.run auth s (xs.take i) = some l ∧
      Ledger.step auth l op = some z ∧ Ledger.run auth z (xs.drop (i+1)) = some t := by
  induction xs generalizing s i with
  | nil => simp at hit
  | cons a tail ih =>
    obtain ⟨u,first,later⟩ := Option.bind_eq_some_iff.mp run
    cases i with
    | zero =>
      cases Option.some.inj hit
      exact ⟨s,u,rfl,first,later⟩
    | succ i =>
      obtain ⟨l,z,pre,done,rest⟩ := ih (i := i) later hit
      exact ⟨l,z,Option.bind_eq_some_iff.mpr ⟨u,first,pre⟩,done,rest⟩

theorem preceding {before after : List (Batch n)} (split : bs = before ++ b :: after)
    (once : fresh (accounts enc p.verification) p.sha bs = true)
    (slot : bs[k]? = some b) (atOp : b.ops[i]? = some op) :
    k = before.length ∧ (bs.flatMap Batch.ops).take (index bs k i) =
      before.flatMap Batch.ops ++ b.ops.take i := by
  have clean := of_decide_eq_true (Bool.and_eq_true_iff.mp once).1
  have bound : k < bs.length := (List.getElem?_eq_some_iff.mp slot).choose
  have pos : bs[before.length]? = some b := by
    rw [split,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  have same : k = before.length := by
    apply (List.Nodup.getElem?_inj (by simpa only [List.length_map] using bound) clean).mp
    rw [List.getElem?_map,List.getElem?_map,slot,pos]
  have inside := (List.getElem?_eq_some_iff.mp atOp).choose
  refine ⟨same,?_⟩
  rw [same,split,index,List.take_left,List.flatMap_append,List.flatMap_cons,List.take_add,
    List.take_left,List.drop_left,List.take_append_of_le_length (Nat.le_of_lt inside)]

def Admitted (s : Ledger.State n) (steps : List (Step p n)) (bs : List (Batch n))
    (k i : Nat) (b : Batch n) (op : Op n) (j : Nat) (req : CanonicalRequest.Accepted) :=
  ∃ front, ∃ call : Call n, ∃ rest last,
    steps = front ++ .invoke call :: rest ∧ b = batch call ∧ call.tag = some (j,req) ∧
    k = (posted s front).length ∧
    Ledger.run call.inv.auth (ledger s front) call.inv.ops = some last ∧
    Ledger.run call.inv.auth (ledger s front) (b.ops.take i) = some (state s bs (index bs k i)) ∧
    call.inv.auth (state s bs (index bs k i)) op = true ∧
    Ledger.step call.inv.auth (state s bs (index bs k i)) op = some (state s bs (index bs k i + 1)) ∧
    Ledger.run call.inv.auth (state s bs (index bs k i + 1)) (b.ops.drop (i+1)) = some last

theorem admitted {j : Nat} {req : CanonicalRequest.Accepted}
    (order : posted s steps = bs) (once : fresh (accounts enc p.verification) p.sha bs = true)
    (slot : bs[k]? = some b) (atOp : b.ops[i]? = some op)
    (signer : Signer chain p s steps ps forms secrets b j req) :
    Admitted s steps bs k i b op j req := by
  obtain ⟨front,call,rest,last,split,eq,tag,done,used,_⟩ := signer.before
  have history := PostedHistory.occurrence split done used
  rw [order,← eq] at history
  obtain ⟨kPos,earlier⟩ := preceding history once slot atOp
  have run : Ledger.run call.inv.auth (ledger s front) b.ops = some last := by rw [eq]; exact done
  obtain ⟨l,z,first,one,tail⟩ := isolate run atOp
  have app : replayLedger s ((bs.flatMap Batch.ops).take (index bs k i)) = some l := by
    rw [earlier,NativeScope.sequential]
    exact ⟨_,postedReplay s front,NativeScope.replayed first⟩
  have old : l = state s bs (index bs k i) := (FundingJournal.executed app).closed
  have appNext : replayLedger s ((bs.flatMap Batch.ops).take (index bs k i + 1)) = some z := by
    obtain ⟨bound,hit⟩ := List.getElem?_eq_some_iff.mp (WireLocation.forward slot atOp)
    rw [List.take_succ_eq_append_getElem bound,hit,NativeScope.sequential]
    exact ⟨l,app,NativeScope.replayed (auth := call.inv.auth)
      (Option.bind_eq_some_iff.mpr ⟨z,one,rfl⟩)⟩
  have new : z = state s bs (index bs k i + 1) := (FundingJournal.executed appNext).closed
  rw [old] at first one
  rw [new] at one tail
  exact ⟨front,call,rest,last,split,eq,tag,kPos,done,first,(Ledger.exact_step one).1,one,tail⟩

open Lean in
run_elab do
  for name in #[`WireAdmission.postedReplay,
      `WireAdmission.isolate,
      `WireAdmission.preceding,
      `WireAdmission.admitted] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WireAdmission
