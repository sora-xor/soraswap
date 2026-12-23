/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.WriterAudit
import SoraSwap.AmountBindingCoverage

/-!
Start with an arbitrary row of the shared committed journal. Recover its
request tag rather than assuming one. Tie the concrete ledger step to
the exact same approval, ABI arguments, credential and browser release.
-/
namespace SoraSwap.WriterReceipt
open MultiSigner (Row Step Call journal ledger)
open SignerTimeline (Population)
open Ledger (State Op)
open PostedHistory (Policy batch Approved)
open WriterAudit (permits)
open AssetPermit (Approval)
open EffectAudit (batches)
open SignerAudit (inputs)
open CanonicalRequest (Accepted)

variable {n : Nat} {p : Population} {d : Policy n} {s : State n} {xs : List (Step p n)}
  {before after : List (Row n)} {row : Row n}

theorem flatten (s : State n) (xs : List (Step p n)) :
    journal s xs = (batches s (inputs xs)).flatMap
      (fun x => x.inv.ops.map (Row.mk x.tag x.inv.entry)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | observe event =>
      cases event with
      | send _ y => cases y <;> exact ih s
      | _ => exact ih s
    | invoke x =>
      change _ = (batches s (.invoke x :: inputs rest)).flatMap _
      simp only [batches,journal]
      cases ran : Ledger.run x.inv.auth s x.inv.ops with
      | none => exact ih s
      | some t =>
        by_cases empty : x.inv.ops = [] <;> simp [empty,ih]

theorem tagged {users : MultiSigner.Directory} {allow : EffectAudit.Permits n}
    (ok : EffectAudit.accept users s xs allow = true)
    (mem : row ∈ journal s xs) : ∃ k req, row.tag = some (k,req) := by
  rw [flatten] at mem
  obtain ⟨x,found,ops⟩ := List.mem_flatMap.mp mem
  obtain ⟨op,_,rfl⟩ := List.mem_map.mp ops
  simp only [EffectAudit.accept,EffectAudit.replay,Bool.and_eq_true,List.all_eq_true] at ok
  have pass := ok.2 x found
  cases tag : x.tag with
  | none => simp [EffectAudit.permitted,tag] at pass
  | some t => exact ⟨t.1,t.2,rfl⟩

private theorem join {auth : Ledger.Admit n} {u v t : State n} {op : Op n} {left right : List (Op n)}
    (first : Ledger.run auth s left = some u) (one : Ledger.step auth u op = some v)
    (last : Ledger.run auth v right = some t) :
    Ledger.run auth s (left ++ op :: right) = some t := by
  induction left generalizing s with
  | nil => cases first; simp [Ledger.run,one,last]
  | cons a as ih =>
    obtain ⟨w,part,tail⟩ := Option.bind_eq_some_iff.mp first
    exact Option.bind_eq_some_iff.mpr ⟨w,part,ih tail⟩

structure Receipt (d : Policy n) (s : State n) (xs : List (Step p n)) (before : List (Row n))
    (row : Row n) (after : List (Row n)) (l : List (Step p n)) (x : Call n) (r : List (Step p n))
    (left right : List (Op n)) (u v t : State n) (a : Approval n) (req : Accepted) : Prop where
  history : xs = l ++ .invoke x :: r
  entry : row.entry = x.inv.entry
  inside : x.inv.ops = left ++ row.op :: right
  prior : before.length = (journal s l).length + left.length
  later : after.length = right.length + (journal t r).length
  completed : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t
  first : Ledger.run x.inv.auth (ledger s l) left = some u
  step : Ledger.step x.inv.auth u row.op = some v
  last : Ledger.run x.inv.auth v right = some t
  grant : x.inv.auth u row.op = true
  wallet : ∀ w, Ledger.debit w row.op.action ≤ u.balance row.op.asset w ∧
    v.balance row.op.asset w + Ledger.debit w row.op.action =
      u.balance row.op.asset w + Ledger.credit w row.op.action
  supply : v.supply row.op.asset + Ledger.destroyed row.op.action =
    u.supply row.op.asset + Ledger.issued row.op.action
  other : ∀ coin, coin ≠ row.op.asset →
    v.policy coin = u.policy coin ∧ v.supply coin = u.supply coin ∧ v.balance coin = u.balance coin
  approved : Approved d (batch x) a
  identified : row.tag = some (a.ticket.key,req)
  tag : x.tag = some (a.ticket.key,req)
  request : a.ticket.request = req.val
  name : a.ticket.signature.root = row.entry.name
  decoded : WriterBody.decode d.users a.ticket.key req.val.body = some (WriterBody.input a.ticket)
  browser : WriterBody.Released d.users l a.ticket.key req (WriterBody.input a.ticket)
  protectedKey : ∀ j, ¬ SignerTimeline.Before (MultiSigner.events xs) j (.key a.ticket.key)

theorem atRow (ok : EffectAudit.accept d.users s xs (permits d) = true)
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (split : journal s xs = before ++ row :: after) :
    ∃ l x r left right u v t a req, Receipt d s xs before row after l x r left right u v t a req := by
  obtain ⟨k,req,tag⟩ := tagged ok (row := row) (by rw [split]; simp)
  obtain ⟨l,x,r,left,right,u,v,t,hist,source,entry,ops,prior,later,first,grant,step,last,_⟩ :=
    MultiSigner.source (WriterAudit.timed (d := d) ok) split tag
  have ran := join first step last
  rw [← ops] at ran
  obtain ⟨a,req',approved,actual,request,name,decoded,browser,safe⟩ :=
    WriterAudit.released ok codec hist ran (by simp [ops])
  obtain ⟨_,wallet,supply⟩ := Ledger.exact_step step
  exact ⟨l,x,r,left,right,u,v,t,a,req',
    hist,entry,ops,prior,later,ran,first,step,last,grant,wallet,supply,Ledger.frame step,
    approved,tag.trans (source.symm.trans actual),actual,request,by rw [entry,name],decoded,browser,safe⟩

end SoraSwap.WriterReceipt
