/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SignerTimeline

/-!
An interleaving of signature releases, credential exposures and principal
invocations. A tag belongs to the invocation at that occurrence. The host
supplies this association, the address resolution, and the actual ordered
history. An invocation never borrows knowledge from a later release.
-/
namespace SoraSwap.TimedHistory

open SignerTimeline (Population Event Before Cause sent detached world)
open AssetAccess (Entry approved)
open AssetTrace (execute Mapped Attributed)
open SignedHistory (Channel Routed Tagged Call Row log amount)
open Ledger (State debit credit)
open CanonicalRequest (Accepted signed)

structure Signer where
  key : Nat
  account : String
  resolve : String → Option String

inductive Step (p : Population) (n : Nat) where
  | observe (event : Event p)
  | invoke (call : Call n)

variable {p : Population} {n : Nat}

def events (xs : List (Step p n)) :=
  xs.filterMap fun x => match x with
    | .observe e => some e
    | .invoke _ => none

def calls (xs : List (Step p n)) :=
  xs.filterMap fun x => match x with
    | .observe _ => none
    | .invoke x => some x

def channel (who : Signer) (es : List (Event p)) : Channel (p.context who.key) :=
  ⟨world es, who.key, who.account, who.resolve,
    (es.filterMap (sent who.key)).map BrowserSubmission.Event.project,
    es.filterMap (detached who.key),rfl⟩

def ledger (s : State n) (xs : List (Step p n)) := execute s ((calls xs).map Call.inv)
def journal (s : State n) (xs : List (Step p n)) := log s (calls xs)

/-- Only observations preceding this exact invocation can justify its tag.
    The invocation and its tag can repeat, with different preceding events. -/
def Timed (who : Signer) (xs : List (Step p n)) : Prop :=
  ∀ l x r, xs = l ++ .invoke x :: r →
    ∀ req, x.tag = some req → Routed (channel who (events l)) x.inv.entry req

variable {who : Signer} {xs l r : List (Step p n)} {x : Call n}
  {s : State n} {entries : List Entry} {before after : List (Row n)}
  {row : Row n} {req : Accepted} {e : Entry}

private theorem split_call {prior later : List (Call n)}
    (eq : calls xs = prior ++ x :: later) :
    ∃ l r, xs = l ++ .invoke x :: r ∧ calls l = prior ∧ calls r = later := by
  induction xs generalizing prior with
  | nil => simp [calls] at eq
  | cons y xs ih =>
    cases y with
    | observe a =>
      obtain ⟨l,r,split,left,right⟩ := ih eq
      exact ⟨.observe a :: l,r,by rw [split]; rfl,left,right⟩
    | invoke z =>
      change z :: calls xs = _ at eq
      cases prior with
      | nil =>
        obtain ⟨rfl,post⟩ := List.cons.inj eq
        exact ⟨[],xs,rfl,rfl,post⟩
      | cons w prior =>
        obtain ⟨rfl,post⟩ := List.cons.inj eq
        obtain ⟨l,r,split,left,right⟩ := ih post
        exact ⟨.invoke _ :: l,r,by rw [split]; rfl,congrArg (List.cons _) left,right⟩

private theorem observations (split : xs = l ++ .invoke x :: r) :
    events xs = events l ++ events r := by
  simp [split,events]

/-- Move forward to the final observer only to invoke the existing
    accounting theorem. The stronger origin result uses the actual cutoff. -/
theorem tagged (timed : Timed who xs) : Tagged (channel who (events xs)) (calls xs) := by
  intro y mem request tag
  obtain ⟨_,_,eq⟩ := List.append_of_mem mem
  obtain ⟨prior,later,split,_⟩ := split_call eq
  obtain ⟨path,known,fields⟩ := timed _ _ _ split request tag
  refine ⟨path,?_,fields⟩
  have subset : events prior ⊆ events xs := by
    rw [observations split]
    exact List.subset_append_left ..
  exact SignerTimeline.retain subset _ known

/-- This occurrence of the operation belongs to the indicated successful
    invocation. Its complete input prefix fixes the cutoff and its starting
    ledger. The operation's suffix must also commit. -/
def Posted (s : State n) (xs : List (Step p n)) (before : List (Row n))
    (row : Row n) (after : List (Row n)) (prior : List (Step p n)) : Prop :=
  ∃ x later left right u v final,
    xs = prior ++ .invoke x :: later ∧ row.tag = x.tag ∧ row.entry = x.inv.entry ∧
    x.inv.ops = left ++ row.op :: right ∧
    before = journal s prior ++ left.map (Row.mk x.tag x.inv.entry) ∧
    after = right.map (Row.mk x.tag x.inv.entry) ++ journal final later ∧
    Ledger.run x.inv.auth (ledger s prior) left = some u ∧
    x.inv.auth u row.op ∧ Ledger.step x.inv.auth u row.op = some v ∧
    Ledger.run x.inv.auth v right = some final

/-- The very first supplying event both precedes the call and explains its
    root on its own. The threshold remains exact after later disclosures. -/
def Origin (who : Signer) (xs prior : List (Step p n)) (e : Entry) (req : Accepted) : Prop :=
  Routed (channel who (events prior)) e req ∧
  ∃ l event r sig,
    events prior = l ++ event :: r ∧ l.length < (events prior).length ∧
    p.fields who.key req.val.body "signature_b64" = some sig ∧
    Cause who.key req sig event ∧
    BrowserHistory.Explained (channel who [event]) ([event].filterMap (sent who.key)) e req ∧
    ∀ j, Before (events xs) j (.signature who.key (signed (p.sha who.key) req.val)) ↔
      l.length < j

private theorem explain {event : Event p} {sig : String}
    (route : Routed (channel who (events l)) e req)
    (cause : Cause who.key req sig event) :
    BrowserHistory.Explained (channel who [event]) ([event].filterMap (sent who.key)) e req := by
  have one : Routed (channel who [event]) e req := by
    refine ⟨route.1,(SignerTimeline.request [event] who.key req).mpr ?_,route.2.2⟩
    rcases cause with rfl | ⟨_,rfl,eq,_⟩ | ⟨s,rfl,eq,_⟩ | ⟨d,rfl,eq,_⟩
    · exact .inl List.mem_cons_self
    · exact .inr ⟨_,List.mem_cons_self,eq⟩
    · exact .inr ⟨_,List.mem_cons_self,congrArg (signed _) eq⟩
    · exact .inr ⟨_,List.mem_cons_self,congrArg (signed _) eq⟩
  exact BrowserHistory.explain rfl (SignedHistory.origin one)

theorem origin (timed : Timed who xs) (posted : Posted s xs before row after l)
    (tag : row.tag = some req) : Origin who xs l row.entry req := by
  obtain ⟨x,r,_,_,_,_,_,split,same,entry,_⟩ := posted
  have route : Routed (channel who (events l)) row.entry req :=
    entry.symm ▸ timed _ _ _ split req (same.symm.trans tag)
  obtain ⟨sig,_,_,_,attached,_⟩ := route.2.2
  have cut : (events xs).take (events l).length = events l := by
    rw [observations split,List.take_append_of_le_length (Nat.le_refl _),List.take_length]
  have seen : Before (events xs) (events l).length
      (.signature who.key (signed (p.sha who.key) req.val)) := by
    rw [Before,cut]
    exact route.2.1
  obtain ⟨prior,event,more,eq,early,cause,when⟩ :=
    SignerTimeline.origin req sig route.1 attached seen
  have earlierEvents : ∃ tail, events l = prior ++ event :: tail := by
    rw [← cut,eq,List.take_append,List.take_of_length_le (Nat.le_of_lt early)]
    obtain ⟨_,len⟩ := Nat.exists_eq_succ_of_ne_zero
      (show (events l).length - prior.length ≠ 0 by omega)
    rw [len]
    exact ⟨_,rfl⟩
  obtain ⟨tail,supplied⟩ := earlierEvents
  exact ⟨route,prior,event,tail,sig,supplied,early,attached,cause,explain route cause,when⟩

theorem Posted.committed (post : Posted s xs before row after l) :
    ∃ x later final, xs = l ++ .invoke x :: later ∧
      Ledger.run x.inv.auth (ledger s l) x.inv.ops = some final := by
  obtain ⟨x,later,left,right,u,v,final,split,_,_,ops,_,_,pre,ok,step,rest⟩ := post
  have hit : AssetTrace.Event (ledger s l) [x.inv] (fun _ _ => True) :=
    ⟨[],x.inv,[],left,row.op,right,u,v,final,rfl,ops,pre,ok,step,rest,trivial⟩
  obtain ⟨z,full⟩ := hit.committed
  exact ⟨x,later,z,split,full⟩

theorem occurrence (eq : journal s xs = before ++ row :: after) :
    ∃ prior, Posted s xs before row after prior := by
  obtain ⟨front,y,back,left,right,u,v,final,all,tag,entry,ops,pre,post,run,more⟩ :=
    SignedHistory.occurrence (xs := calls xs) eq
  obtain ⟨prior,later,split,rfl,rfl⟩ := split_call all
  exact ⟨prior,y,later,left,right,u,v,final,split,tag,entry,ops,pre,post,run,more⟩

/-- A rejected invocation can be erased without changing the whole ledger
    or the journal. This includes rejection after a nonempty admitted prefix. -/
theorem rollback (bad : Ledger.run x.inv.auth (ledger s l) x.inv.ops = none) :
    ledger s (l ++ .invoke x :: r) = ledger s (l ++ r) ∧
    journal s (l ++ .invoke x :: r) = journal s (l ++ r) := by
  induction l generalizing s with
  | nil =>
    change Ledger.run _ s _ = none at bad
    simp [ledger,journal,calls,execute,log,Ledger.commit,bad]
  | cons y l ih =>
    cases y with
    | observe => exact ih bad
    | invoke y =>
      have prior := ih (s := Ledger.commit y.inv.auth s y.inv.ops) bad
      refine ⟨prior.1,?_⟩
      change log s (y :: calls (l ++ .invoke x :: r)) = log s (y :: calls (l ++ r))
      cases ok : Ledger.run y.inv.auth s y.inv.ops <;>
        simp [journal,Ledger.commit,log,ok] at prior ⊢ <;> exact prior.2

/-- Every journal position identifies its batch, with an explanation
    at that batch's cutoff for any present tag. -/
def Recorded (entries : List Entry) (who : Signer) (s : State n) (xs : List (Step p n)) : Prop :=
  ∀ before row after, journal s xs = before ++ row :: after →
    Attributed entries row.entry row.op ∧ ∃ prior, Posted s xs before row after prior ∧
      ∀ req, row.tag = some req → Origin who xs prior row.entry req

def Loss (entries : List Entry) (who : Signer) (s : State n) (xs : List (Step p n)) : Prop :=
  ∀ a i, (ledger s xs).balance a i + amount false true a i (journal s xs) < s.balance a i →
    ∃ before row after prior req,
      journal s xs = before ++ row :: after ∧ Posted s xs before row after prior ∧
      row.tag = some req ∧ row.op.asset = a ∧ credit i row.op.action < debit i row.op.action ∧
      Attributed entries row.entry row.op ∧ Origin who xs prior row.entry req

def Checked (entries : List Entry) : Prop :=
  ∀ {n p} (who : Signer) (s : State n) (xs : List (Step p n)),
    Mapped entries ((calls xs).map Call.inv) → Timed who xs →
    SignedHistory.Balanced s (ledger s xs) (journal s xs) ∧
    Recorded entries who s xs ∧ Loss entries who s xs

theorem checked (pass : approved entries) : Checked entries := by
  intro n p who s xs mapped timed
  obtain ⟨loss,records⟩ := BrowserHistory.checked pass (channel who (events xs))
    ((events xs).filterMap (sent who.key)) s (calls xs) rfl mapped (tagged timed)
  refine ⟨SignedHistory.balances _ _,?_,?_⟩
  · intro before row after eq
    obtain ⟨prior,post⟩ := occurrence eq
    have mem : row ∈ journal s xs := by rw [eq]; simp
    exact ⟨(records row mem).1,prior,post,fun _ tag => origin timed post tag⟩
  · intro a i drop
    obtain ⟨row,mem,req,tag,asset,less,attr,_⟩ := loss a i drop
    obtain ⟨before,after,eq⟩ := List.append_of_mem mem
    obtain ⟨prior,post⟩ := occurrence (xs := xs) (s := s) eq
    exact ⟨before,row,after,prior,req,eq,post,tag,asset,less,attr,origin timed post tag⟩

end SoraSwap.TimedHistory
