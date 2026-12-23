/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetHistory
import SoraSwap.SignedCalls

/-!
Keep an optional authenticated call alongside each principal operation.
The application associates invocations with actual requests, resolves
addresses, and supplies the signer history. Untagged operations remain
in the accounting, even when they are delegated or automated. Signing a
request does not by itself authorize any particular transfer amount.
-/
namespace SoraSwap.SignedHistory
open AssetAccess AssetTrace
open SignedCalls (Context Sent)
open CanonicalRequest (Accepted)
open Ledger (State Asset debit credit)
open DetachedSigning.Projection (digest)

variable {n : Nat} {c : Context}

structure Call (n : Nat) where
  inv : Invocation n
  tag : Option Accepted

structure Row (n : Nat) where
  tag : Option Accepted
  entry : Entry
  op : Ledger.Op n

def Row.drop (r : Row n) := (r.entry,r.op)

/-- Keep a row for every occurrence, including repeated instructions.
    A failed batch drops its tag and all intermediate operations. -/
def log (s : State n) : List (Call n) → List (Row n)
  | [] => []
  | x :: xs =>
    match Ledger.run x.inv.auth s x.inv.ops with
    | none => log s xs
    | some t => x.inv.ops.map (Row.mk x.tag x.inv.entry) ++ log t xs

theorem forget (s : State n) (xs : List (Call n)) :
    (log s xs).map Row.drop = AssetHistory.journal s (xs.map Call.inv) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [log,List.map_cons,AssetHistory.journal]
    cases Ledger.run x.inv.auth s x.inv.ops <;>
      simp only [List.map_append,List.map_map,ih] <;> rfl

/-- Count net flow at each individual instruction. Self transfers count
    zero, and two opposite payments are both counted. -/
def movement (out : Bool) (asset : Asset) (i : Fin n) (row : Row n) :=
  let a := row.op.action
  if row.op.asset = asset then
    if out then debit i a - credit i a else credit i a - debit i a
  else 0

def amount (tagged out : Bool) (asset : Asset) (i : Fin n) (rows : List (Row n)) :=
  (rows.map fun r => if r.tag.isSome = tagged then movement out asset i r else 0).sum

private theorem split_flow (a : Asset) (i : Fin n) (rows : List (Row n)) :
    amount true true a i rows + amount false true a i rows +
      AssetHistory.total a (credit i) (rows.map Row.drop) =
    amount true false a i rows + amount false false a i rows +
      AssetHistory.total a (debit i) (rows.map Row.drop) := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    simp only [amount,AssetHistory.total,List.map_cons,List.sum_cons,Row.drop] at ih ⊢
    cases tag : r.tag <;> by_cases eq : r.op.asset = a <;>
      simp [movement,eq] at ih ⊢ <;> omega

def Balanced (s t : State n) (rows : List (Row n)) : Prop :=
  ∀ a i, t.balance a i + amount true true a i rows + amount false true a i rows =
    s.balance a i + amount true false a i rows + amount false false a i rows

theorem balances (s : State n) (xs : List (Call n)) :
    Balanced s (execute s (xs.map Call.inv)) (log s xs) := by
  intro a i
  have net := split_flow a i (log s xs)
  rw [forget] at net
  have wallets := (AssetHistory.history s (xs.map Call.inv) a).wallets i
  omega

/-- The host associates the observed request with this public root.
    Restrict tags to address-based calls with an attached signature.
    The signer and role of a nested execution are separate matters. -/
structure Channel (c : Context) where
  world : SignerIsolation.World (digest c.blake)
  key : Nat
  account : String
  resolve : String → Option String
  events : List (SignedCalls.Event c)
  extra : SignedCalls.Extra c
  complete : world.history key = SignedCalls.history events extra

def Routed (ch : Channel c) (e : Entry) (r : Accepted) : Prop :=
  r.val.path = Submission.callPath ∧
  SignerIsolation.Known ch.world (.signature ch.key (CanonicalRequest.signed c.sha r.val)) ∧
  ∃ sig address moduleName method,
    c.fields r.val.body "signature_b64" = some sig ∧
    c.fields r.val.body "authority" = some ch.account ∧
    c.fields r.val.body "contract_address" = some address ∧
    c.fields r.val.body "entrypoint" = some method ∧
    ch.resolve address = some moduleName ∧ e.name = moduleName ++ "." ++ method

def Tagged (ch : Channel c) (xs : List (Call n)) : Prop :=
  ∀ x ∈ xs, ∀ r, x.tag = some r → Routed ch x.inv.entry r

def Collision (ch : Channel c) (r : Accepted) : Prop :=
  ∃ e ∈ ch.events, r.val.body ≠ e.req.body ∧ c.sha r.val.body = c.sha e.req.body

/-- A witness recovers the authority and original application parameters
    before the signer overwrote the four submission fields. -/
def Origin (ch : Channel c) (e : Entry) (r : Accepted) : Prop :=
  ∃ s : Sent c, SignedCalls.Event.call s ∈ ch.events ∧ r.val = s.req ∧
    s.exchange.selected = ch.account ∧
    s.call.original "authority" = some ch.account ∧
    s.call.original "payload" = c.fields r.val.body "payload" ∧
    ∃ sig address moduleName method, s.Evidence sig ∧
      s.call.original "contract_address" = some address ∧
      s.call.original "entrypoint" = some method ∧
      ch.resolve address = some moduleName ∧ e.name = moduleName ++ "." ++ method

variable {ch : Channel c} {s : State n} {xs : List (Call n)} {r : Accepted}
  {e : Entry} {row : Row n} {entries : List Entry}

theorem origin (route : Routed ch e r) :
    ch.world.exposedKey ch.key ∨ Collision ch r ∨ Origin ch e r := by
  by_cases exposed : ch.world.exposedKey ch.key
  · exact .inl exposed
  refine .inr ?_
  obtain ⟨path,known,sig,address,modName,method,attached,actor,contract,entry,lookup,name⟩ := route
  rcases SignedCalls.origin ch.complete exposed r sig path attached known with
    hit | ⟨run,seen,exactReq,proof⟩
  · exact .inl hit
  · obtain ⟨_,_,_,_,_,_,_,link⟩ := DetachedSigning.linked run.ok
    rw [exactReq] at actor contract entry
    refine .inr ⟨run,seen,exactReq,Option.some.inj (proof.authority.symm.trans actor),?_,?_,
      sig,address,modName,method,proof,?_,?_,lookup,name⟩
    · rw [proof.body,link.original _ (by decide)] at actor
      exact actor
    · rw [exactReq,proof.body,link.original _ (by decide)]
    · rw [proof.body,link.original _ (by decide)] at contract
      exact contract
    · rw [proof.body,link.original _ (by decide)] at entry
      exact entry

/-- Locate a specific row by the entire prefix and suffix of the committed
    journal. Even two indistinguishable instructions at different offsets
    map to their own batch and their own intermediate ledger state. -/
def Occurrence (s : State n) (xs : List (Call n)) (before : List (Row n))
    (row : Row n) (after : List (Row n)) : Prop :=
  ∃ prior x later left right u v final,
    xs = prior ++ x :: later ∧ row.tag = x.tag ∧ row.entry = x.inv.entry ∧
    x.inv.ops = left ++ row.op :: right ∧
    before = log s prior ++ left.map (Row.mk x.tag x.inv.entry) ∧
    after = right.map (Row.mk x.tag x.inv.entry) ++ log final later ∧
    Ledger.run x.inv.auth (execute s (prior.map Call.inv)) left = some u ∧
    x.inv.auth u row.op ∧ Ledger.step x.inv.auth u row.op = some v ∧
    Ledger.run x.inv.auth v right = some final

private theorem locate_step {a : Ledger.Admit n} {l r : List (Ledger.Op n)}
    {op : Ledger.Op n} {t : State n} (ok : Ledger.run a s (l ++ op :: r) = some t) :
    ∃ u v, Ledger.run a s l = some u ∧ a u op ∧ Ledger.step a u op = some v ∧
      Ledger.run a v r = some t := by
  induction l generalizing s with
  | nil =>
    obtain ⟨v,hit,post⟩ := Option.bind_eq_some_iff.mp ok
    exact ⟨s,v,rfl,(Ledger.exact_step hit).1,hit,post⟩
  | cons p l ih =>
    obtain ⟨m,first,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨u,v,pre,rest⟩ := ih next
    exact ⟨u,v,by simp [Ledger.run,first,pre],rest⟩

private theorem past {x : Call n} {front before after : List (Row n)} {t : State n}
    (state : Ledger.commit x.inv.auth s x.inv.ops = t)
    (rows : ∀ ys, log s (x :: ys) = front ++ log t ys)
    (hit : Occurrence t xs before row after) :
    Occurrence s (x :: xs) (front ++ before) row after := by
  obtain ⟨prior,y,later,l,r,u,v,f,list,tag,name,ops,pre,post,run,checks⟩ := hit
  refine ⟨x :: prior,y,later,l,r,u,v,f,by simp [list],tag,name,ops,?_,post,?_,checks⟩
  · rw [rows,pre,List.append_assoc]
  · simpa only [List.map_cons,execute,state] using run

theorem occurrence {before after : List (Row n)}
    (eq : log s xs = before ++ row :: after) : Occurrence s xs before row after := by
  induction xs generalizing s before with
  | nil => simp [log] at eq
  | cons x xs ih =>
    cases ok : Ledger.run x.inv.auth s x.inv.ops with
    | none =>
      have empty (ys) : log s (x :: ys) = [] ++ log s ys := by simp [log,ok]
      rw [empty] at eq
      exact past (by simp [Ledger.commit,ok]) empty (ih eq)
    | some t =>
      have batch (ys) : log s (x :: ys) =
          x.inv.ops.map (Row.mk x.tag x.inv.entry) ++ log t ys := by simp [log,ok]
      rw [batch] at eq
      rcases List.append_eq_append_iff.mp eq with ⟨tail,pre,rest⟩ | ⟨suffix,full,rest⟩
      · rw [pre]
        exact past (by simp [Ledger.commit,ok]) batch (ih rest)
      · cases suffix with
        | nil =>
          rw [List.append_nil] at full
          rw [← full,← List.append_nil (x.inv.ops.map _)]
          exact past (by simp [Ledger.commit,ok]) batch (ih rest.symm)
        | cons first more =>
          simp only [List.cons_append,List.cons.injEq] at rest
          obtain ⟨rfl,rfl⟩ := rest
          obtain ⟨l,z,ops,left,right⟩ := List.map_eq_append_iff.mp full
          obtain ⟨op,r,zEq,rfl,rfl⟩ := List.map_eq_cons_iff.mp right
          subst z
          rw [ops] at ok
          obtain ⟨u,v,pre,other⟩ := locate_step ok
          exact ⟨[],x,xs,l,r,u,v,t,rfl,rfl,rfl,ops,left.symm,rfl,pre,other⟩

private theorem tagged_row (tagged : Tagged ch xs) (mem : row ∈ log s xs)
    (tag : row.tag = some r) : Routed ch row.entry r := by
  induction xs generalizing s with
  | nil => cases mem
  | cons x xs ih =>
    have later : Tagged ch xs := fun y hy => tagged y (List.mem_cons_of_mem _ hy)
    unfold log at mem
    split at mem
    · exact ih later mem
    · rcases List.mem_append.mp mem with first | tail
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp first
        exact tagged x List.mem_cons_self _ tag
      · exact ih later tail

/-- A matching entry and operation appear in the ordinary committed journal. -/
theorem recorded (pass : approved entries) (mapped : Mapped entries (xs.map Call.inv))
    (tagged : Tagged ch xs) (mem : row ∈ log s xs) :
    Attributed entries row.entry row.op ∧
    Event s (xs.map Call.inv) (fun root op => root = row.entry ∧ op = row.op) ∧
    ∀ r, row.tag = some r →
      ch.world.exposedKey ch.key ∨ Collision ch r ∨ Origin ch row.entry r := by
  have seen := List.mem_map_of_mem (f := Row.drop) mem
  rw [forget] at seen
  obtain ⟨root,event⟩ := AssetHistory.recorded pass mapped seen
  exact ⟨root,event,fun _ tag => origin (tagged_row tagged mem tag)⟩

private theorem positive (rows : List (Row n)) (a : Asset) (i : Fin n)
    (h : 0 < amount true true a i rows) :
    ∃ row ∈ rows, ∃ r, row.tag = some r ∧ row.op.asset = a ∧
      credit i row.op.action < debit i row.op.action := by
  induction rows with
  | nil => cases h
  | cons x rows ih =>
    have add : amount true true a i (x :: rows) =
        (if x.tag.isSome then movement true a i x else 0) + amount true true a i rows := rfl
    rw [add] at h
    by_cases later : 0 < amount true true a i rows
    · obtain ⟨y,mem,rest⟩ := ih later
      exact ⟨y,.tail _ mem,rest⟩
    · have zero := Nat.eq_zero_of_not_pos later
      rw [zero,Nat.add_zero] at h
      cases tag : x.tag with
      | none => simp [tag] at h
      | some r =>
        by_cases asset : x.op.asset = a
        · simp [tag,movement,asset] at h
          exact ⟨x,.head _,r,tag,asset,by omega⟩
        · simp [tag,movement,asset] at h

/-- If a loss exceeds *all* other outgoing payments, a tagged operation
    must have actually reduced this account's balance. This remains valid
    even if the signer is not the holder of the debited asset. -/
def Loss (entries : List Entry) (ch : Channel c) (s : State n) (xs : List (Call n)) : Prop :=
  ∀ a i, (execute s (xs.map Call.inv)).balance a i + amount false true a i (log s xs) <
      s.balance a i →
    ∃ row ∈ log s xs, ∃ r, row.tag = some r ∧ row.op.asset = a ∧
      credit i row.op.action < debit i row.op.action ∧ Attributed entries row.entry row.op ∧
      (ch.world.exposedKey ch.key ∨ Collision ch r ∨ Origin ch row.entry r)

theorem loss (pass : approved entries) (mapped : Mapped entries (xs.map Call.inv))
    (tagged : Tagged ch xs) : Loss entries ch s xs := by
  intro a i drop
  have equal := balances s xs a i
  obtain ⟨row,mem,r,tag,asset,less⟩ := positive (log s xs) a i (by omega)
  obtain ⟨attributed,_,proof⟩ := recorded pass mapped tagged mem
  exact ⟨row,mem,r,tag,asset,less,attributed,proof r tag⟩

/-- Instantiated by the generated contract-bundle theorem. -/
def Checked (entries : List Entry) : Prop :=
  ∀ {n c} (ch : Channel c) (s : State n) (xs : List (Call n)),
    Mapped entries (xs.map Call.inv) → Tagged ch xs →
    Balanced s (execute s (xs.map Call.inv)) (log s xs) ∧ Loss entries ch s xs ∧
    (∀ before row after, log s xs = before ++ row :: after → Occurrence s xs before row after) ∧
    ∀ row ∈ log s xs, Attributed entries row.entry row.op ∧
      Event s (xs.map Call.inv) (fun root op => root = row.entry ∧ op = row.op) ∧
      ∀ r, row.tag = some r →
        ch.world.exposedKey ch.key ∨ Collision ch r ∨ Origin ch row.entry r

theorem checked (pass : approved entries) : Checked entries :=
  fun _ s xs mapped tagged =>
    ⟨balances s xs,loss pass mapped tagged,fun _ _ _ => occurrence,
      fun _ mem => recorded pass mapped tagged mem⟩

end SoraSwap.SignedHistory
