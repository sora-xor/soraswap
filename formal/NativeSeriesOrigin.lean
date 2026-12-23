/- SPDX-License-Identifier: Apache-2.0 -/
import NativeShared
import SoraSwap.SharedSeries

/-!
Keep the local approval and exact physical offset when adjoining other
intervals. The earliest usable browser signature is determined by the
whole preceding history and can come from an earlier interval.
-/
namespace SoraSwap.NativeSeriesOrigin

open Iroha (AccountId LedgerEvent)
open NativeScale (Layout events)
open NativeOwnerRules (Encoding)
open NativePhysicalTrace (relevant)
open MultiSigner (Step ledger invocations Directory)
open SignerTimeline (Population)
open SharedSeries (Protected ledger_append journal_append)
open AssetHistory (journal)
open AssetAccess (Entry)
open AssetPath (Rule)
open AssetInstruction (Resolution)
open AssetPermit (Approval)
open CanonicalRequest (Bytes)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {network : Bytes} {users : Directory} {ρ : Resolution n} {book : List (Approval n)}
  {s : Ledger.State n} {a ys b : List (Step p n)}
  {chain : UInt16} {enc : Encoding} {protect : AccountId → Bool} {m : Layout n}
  {preA pre post postB : List LedgerEvent} {e : LedgerEvent}

theorem lift
    (linked : NativeIntent.Linked entries table AssetSignatures.all network users ρ book
      (ledger s a) ys chain enc protect m pre e post)
    (codec : ∀ i, p.fields i = BodyCodec.decode)
    (full : Protected s (a ++ ys ++ b))
    (before : preA.filter relevant = events m (journal s (invocations a)))
    (after : postB.filter relevant =
      events m (journal (ledger (ledger s a) ys) (invocations b))) :
    NativeShared.Covered network users ρ book s (a ++ ys ++ b) chain enc protect m
      (preA ++ pre) e (post ++ postB) := by
  obtain ⟨l,x,r,first,op,last,t,k,req,item,_,_,_,d,sig,
    whereAt,leg,ran,_,_,_,physical,prior,later,tag,_,issued,uses,root,
    _,_,_,_,_,direct,bound,_,address,method,account,payload,_,auth,controller⟩ := linked
  have place : a ++ ys ++ b = (a ++ l) ++ .invoke x :: (r ++ b) := by
    simp only [whereAt,List.append_assoc,List.cons_append]
  have run : Ledger.run x.inv.auth (ledger s (a ++ l)) x.inv.ops = some t := by
    rw [ledger_append]
    exact ran
  have state : ledger (ledger s a) ys = ledger t r := by
    rw [whereAt,ledger_append]
    change ledger (Ledger.commit x.inv.auth (ledger (ledger s a) l) x.inv.ops) r = _
    rw [Ledger.commit,ran]
    rfl
  have active : x.inv.ops ≠ [] := by rw [leg]; simp
  obtain ⟨_,_,same,_,safe⟩ := full _ _ _ _ place run active
  rw [tag] at same
  cases same
  obtain ⟨j,early,origin⟩ := safe.first
  obtain ⟨proof,who,dst,entry,args,_⟩ := SharedSafety.agreement codec origin.1 direct bound
  refine ⟨a ++ l,x,r ++ b,first,op,last,t,k,req,item,j,early,sig,place,leg,run,physical,
    ?_,?_,tag,safe,origin,issued,uses,root,proof,NativePermits.wire early,address.trans dst.symm,
    method.trans entry.symm,account.trans who.symm,payload.trans args.symm,?_,?_⟩
  · rw [List.filter_append,before,prior,journal_append]
    simp only [events,List.map_append,List.append_assoc]
  · rw [List.filter_append,later,after,state,journal_append]
    simp only [events,List.map_append,List.append_assoc]
  · rw [show p.fields j = p.fields k from (codec j).trans (codec k).symm,origin.1.2.1]
    exact auth
  · rw [origin.1.2.1]
    exact controller

end SoraSwap.NativeSeriesOrigin
