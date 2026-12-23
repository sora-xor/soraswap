/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SignedBudget

/-!
Interleaved invocations and signing observations from multiple users. A
tag identifies one key in a host-supplied directory and one accepted
request. Projecting to a key hides other tags while retaining all events
and ledger calls. See MULTI_SIGNER.md for the interpretation and limits.
-/
namespace SoraSwap.MultiSigner

open SignerTimeline (Population Event)
open CanonicalRequest (Accepted signed)
open AssetAccess (Entry approved)
open AssetTrace (Invocation Mapped Attributed execute)
open Ledger (State Asset credit debit)
open TimedHistory (Signer channel)

structure Profile where
  account : String
  resolve : String → Option String

abbrev Directory := Nat → Profile

def signer (users : Directory) (k : Nat) : Signer :=
  ⟨k,(users k).account,(users k).resolve⟩

abbrev Tag := Nat × Accepted

structure Call (n : Nat) where
  inv : Invocation n
  tag : Option Tag

structure Row (n : Nat) where
  tag : Option Tag
  entry : Entry
  op : Ledger.Op n

inductive Step (p : Population) (n : Nat) where
  | observe (e : Event p)
  | invoke (x : Call n)

variable {p : Population} {n : Nat}

def events (xs : List (Step p n)) :=
  xs.filterMap fun y => match y with
    | .observe e => some e
    | .invoke _ => none

def invocations (xs : List (Step p n)) :=
  xs.filterMap fun y => match y with
    | .observe _ => none
    | .invoke x => some x.inv

def ledger (s : State n) (xs : List (Step p n)) := execute s (invocations xs)

def journal (s : State n) : List (Step p n) → List (Row n)
  | [] => []
  | .observe _ :: xs => journal s xs
  | .invoke x :: xs =>
    match Ledger.run x.inv.auth s x.inv.ops with
    | none => journal s xs
    | some t => x.inv.ops.map (Row.mk x.tag x.inv.entry) ++ journal t xs

def select (k : Nat) : Option Tag → Option Accepted
  | some (id,req) => if id = k then some req else none
  | none => none

def Row.project (k : Nat) (row : Row n) : SignedHistory.Row n :=
  ⟨select k row.tag,row.entry,row.op⟩

def Row.drop (row : Row n) := (row.entry,row.op)

def Call.project (k : Nat) (x : Call n) : SignedHistory.Call n := ⟨x.inv,select k x.tag⟩

def Step.project (k : Nat) : Step p n → TimedHistory.Step p n
  | .observe e => .observe e
  | .invoke x => .invoke (x.project k)

def project (k : Nat) (xs : List (Step p n)) := xs.map (Step.project k)

/-- The only routing premise. Check the tag on each occurrence in its own
    input prefix, with exactly the key, account and resolver it selects. -/
def Timed (users : Directory) (xs : List (Step p n)) : Prop :=
  ∀ l x r, xs = l ++ .invoke x :: r → ∀ k req, x.tag = some (k,req) →
    SignedHistory.Routed (channel (signer users k) (events l)) x.inv.entry req

variable {users : Directory} {xs l r : List (Step p n)} {s : State n}
  {x : Call n} {k : Nat} {req : Accepted} {entries : List Entry}
  {before after : List (Row n)} {row : Row n}

theorem select_iff {tag : Option Tag} : select k tag = some req ↔ tag = some (k,req) := by
  rcases tag with _ | ⟨j,b⟩
  · simp [select]
  by_cases eq : j = k <;> simp [select,eq]

theorem observations (k : Nat) (xs : List (Step p n)) :
    TimedHistory.events (project k xs) = events xs := by
  induction xs with
  | nil => rfl
  | cons y xs ih => cases y <;> simp [TimedHistory.events,project,Step.project,events] at ih ⊢ <;> exact ih

theorem ordered (k : Nat) (xs : List (Step p n)) :
    (TimedHistory.calls (project k xs)).map SignedHistory.Call.inv = invocations xs := by
  induction xs with
  | nil => rfl
  | cons y xs ih =>
    cases y <;>
      simp [TimedHistory.calls,project,Step.project,invocations,Call.project] at ih ⊢ <;> exact ih

theorem state (k : Nat) (s : State n) (xs : List (Step p n)) :
    TimedHistory.ledger s (project k xs) = ledger s xs := by
  rw [TimedHistory.ledger,ordered,ledger]

/-- All committed operations keep their exact positions, including
    repetitions and instructions in batches involving other users. -/
theorem rows (k : Nat) (s : State n) (xs : List (Step p n)) :
    TimedHistory.journal s (project k xs) = (journal s xs).map (Row.project k) := by
  induction xs generalizing s with
  | nil => rfl
  | cons y xs ih =>
    cases y with
    | observe => exact ih s
    | invoke x =>
      change SignedHistory.log s (x.project k :: TimedHistory.calls (project k xs)) = _
      rw [SignedHistory.log,journal]
      cases ok : Ledger.run x.inv.auth s x.inv.ops with
      | none =>
        simp only [Call.project,ok]
        exact ih s
      | some t =>
        simp only [Call.project,ok,List.map_append,List.map_map]
        exact congrArg (_ ++ ·) (ih t)

theorem forget (s : State n) (xs : List (Step p n)) :
    (journal s xs).map Row.drop = AssetHistory.journal s (invocations xs) := by
  have eq := SignedHistory.forget s (TimedHistory.calls (project 0 xs))
  rw [ordered,← TimedHistory.journal,rows,List.map_map] at eq
  exact eq

/-- Recover the original occurrence, including both sides of the split,
    even when projecting two distinct invocations gives identical calls. -/
theorem split_project {a b : List (TimedHistory.Step p n)} {y : SignedHistory.Call n}
    (eq : project k xs = a ++ .invoke y :: b) :
    ∃ l x r, xs = l ++ .invoke x :: r ∧ project k l = a ∧
      x.project k = y ∧ project k r = b := by
  obtain ⟨l,tail,parts,front,rest⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨step,r,rfl,hit,back⟩ := List.map_eq_cons_iff.mp rest
  cases step with
  | observe => cases hit
  | invoke x => exact ⟨l,x,r,parts,front,TimedHistory.Step.invoke.inj hit,back⟩

theorem timed_iff : Timed users xs ↔
    ∀ k, TimedHistory.Timed (signer users k) (project k xs) := by
  constructor
  · intro valid k a y b eq req tag
    obtain ⟨l,x,r,split,rfl,rfl,rfl⟩ := split_project eq
    rw [observations]
    exact valid l x r split k req (select_iff.mp tag)
  · intro each l x r split k req tag
    have eq : project k xs = project k l ++ .invoke (x.project k) :: project k r := by
      simp [split,project,Step.project]
    have route := each k _ _ _ eq req (select_iff.mpr tag)
    rw [observations] at route
    exact route

/-- Any other releases, key exposures or password exposures are
    insufficient without a preceding supply for this particular key. -/
theorem key_source (valid : Timed users xs) (split : xs = l ++ .invoke x :: r)
    (tag : x.tag = some (k,req)) :
    .exposeKey k ∈ events l ∨ ∃ event, .send k event ∈ events l ∧
      signed (p.sha k) req.val = signed (p.sha k) event.project.req :=
  (SignerTimeline.request _ k req).mp (valid l x r split k req tag).2.1

theorem rollback (bad : Ledger.run x.inv.auth (ledger s l) x.inv.ops = none) :
    ledger s (l ++ .invoke x :: r) = ledger s (l ++ r) ∧
    journal s (l ++ .invoke x :: r) = journal s (l ++ r) := by
  induction l generalizing s with
  | nil =>
    change Ledger.run _ s _ = none at bad
    simp [ledger,invocations,journal,execute,Ledger.commit,bad]
  | cons y l ih =>
    cases y with
    | observe => exact ih bad
    | invoke y =>
      have prior := ih (s := Ledger.commit y.inv.auth s y.inv.ops) bad
      refine ⟨prior.1,?_⟩
      cases ok : Ledger.run y.inv.auth s y.inv.ops <;>
        simp [journal,Ledger.commit,ok] at prior ⊢ <;> exact prior.2

/-- The original invocation, the actual grant at this instruction, and
    the prefix at which the signed request was available. The two lengths
    locate this instruction even among repeated identical journal rows. -/
def Source (users : Directory) (s : State n) (xs : List (Step p n))
    (before : List (Row n)) (row : Row n) (after : List (Row n))
    (k : Nat) (req : Accepted) : Prop :=
  ∃ l x r left right u v final,
    xs = l ++ .invoke x :: r ∧ x.tag = some (k,req) ∧ row.entry = x.inv.entry ∧
    x.inv.ops = left ++ row.op :: right ∧
    before.length = (journal s l).length + left.length ∧
    after.length = right.length + (journal final r).length ∧
    Ledger.run x.inv.auth (ledger s l) left = some u ∧ x.inv.auth u row.op ∧
    Ledger.step x.inv.auth u row.op = some v ∧ Ledger.run x.inv.auth v right = some final ∧
    TimedHistory.Origin (signer users k) (project k xs) (project k l) row.entry req

theorem source (valid : Timed users xs) (split : journal s xs = before ++ row :: after)
    (tag : row.tag = some (k,req)) :
    Source users s xs before row after k req := by
  have seen : TimedHistory.journal s (project k xs) =
      before.map (Row.project k) ++ row.project k :: after.map (Row.project k) := by
    rw [rows,split,List.map_append,List.map_cons]
  obtain ⟨prior,posted⟩ := TimedHistory.occurrence seen
  have hit : (row.project k).tag = some req := select_iff.mpr tag
  have why := TimedHistory.origin (timed_iff.mp valid k) posted hit
  obtain ⟨y,b,left,right,u,v,final,eq,same,root,ops,pre,post,run,grant,step,last⟩ := posted
  obtain ⟨l,x,r,actual,rfl,rfl,rfl⟩ := split_project eq
  have leading := congrArg List.length pre
  have trailing := congrArg List.length post
  simp only [rows,List.length_append,List.length_map] at leading trailing
  rw [state] at run
  exact ⟨l,x,r,left,right,u,v,final,actual,select_iff.mp (same.symm.trans hit),
    root,ops,leading,trailing,run,grant,step,last,why⟩

def Recorded (entries : List Entry) (users : Directory) (s : State n)
    (xs : List (Step p n)) : Prop :=
  ∀ before row after, journal s xs = before ++ row :: after →
    Attributed entries row.entry row.op ∧
    ∀ k req, row.tag = some (k,req) → Source users s xs before row after k req

theorem recorded (pass : approved entries) (mapped : Mapped entries (invocations xs))
    (valid : Timed users xs) : Recorded entries users s xs := by
  intro before row after eq
  have mem : (row.entry,row.op) ∈ AssetHistory.journal s (invocations xs) := by
    rw [← forget,eq]
    exact List.mem_map_of_mem (f := Row.drop) (by simp)
  exact ⟨(AssetHistory.recorded pass mapped mem).1,fun _ _ tag => source valid eq tag⟩

/-- For this key, count every outgoing amount lacking a tag for this key.
    This includes both untagged operations and all other signers' operations. -/
def outside (k : Nat) (a : Asset) (i : Fin n) (log : List (Row n)) :=
  (log.map fun y => if y.op.asset = a ∧ y.tag.map Prod.fst ≠ some k then
    debit i y.op.action - credit i y.op.action else 0).sum

theorem outflow (k : Nat) (a : Asset) (i : Fin n) (s : State n) (xs : List (Step p n)) :
    SignedHistory.amount false true a i (TimedHistory.journal s (project k xs)) =
      outside k a i (journal s xs) := by
  rw [rows,SignedHistory.amount,List.map_map,outside]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro y _
  rcases y with ⟨_ | ⟨id,request⟩,e,o⟩
  · simp [Row.project,select,SignedHistory.movement]
    rfl
  · by_cases same : id = k <;> simp [Row.project,select,SignedHistory.movement,same]

def Loss (entries : List Entry) (users : Directory) (k : Nat) (s : State n)
    (xs : List (Step p n)) : Prop :=
  ∀ a i, (ledger s xs).balance a i + outside k a i (journal s xs) < s.balance a i →
    ∃ before row after req, journal s xs = before ++ row :: after ∧ row.tag = some (k,req) ∧
      row.op.asset = a ∧ credit i row.op.action < debit i row.op.action ∧
      Attributed entries row.entry row.op ∧ Source users s xs before row after k req

theorem loss (valid : Timed users xs)
    (result : TimedHistory.Loss entries (signer users k) s (project k xs)) :
    Loss entries users k s xs := by
  intro a i drop
  rw [← state k,← outflow] at drop
  obtain ⟨before,row,after,_,req,eq,_,tag,asset,decreased,attr,_⟩ := result a i drop
  rw [rows] at eq
  obtain ⟨front,tail,parts,_,rest⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨y,back,rfl,rfl,_⟩ := List.map_eq_cons_iff.mp rest
  have localTag : y.tag = some (k,req) := select_iff.mp tag
  exact ⟨front,y,back,req,parts,localTag,asset,decreased,attr,source valid parts localTag⟩

open SignedBudget (Charge charges gross Alternative Reuse released)
open CanonicalRequest (Request)

/-- An actual charged invocation in the mixed input. Only positive
    committed debits under the selected key contribute. -/
def Charged (k : Nat) (a : Asset) (i : Fin n) (s : State n) (xs l : List (Step p n))
    (c : Charge) : Prop :=
  ∃ x r t, xs = l ++ .invoke x :: r ∧ x.tag = some (k,c.request) ∧
    Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t ∧
    c.value = gross a i (x.project k) ∧ 0 < c.value

theorem charged {c : Charge} {a : Asset} {i : Fin n} {prior : List (TimedHistory.Step p n)}
    {y : SignedHistory.Call n}
    (posted : SignedBudget.Posted a i s (project k xs) prior y c) :
    ∃ l, prior = project k l ∧ Charged k a i s xs l c := by
  obtain ⟨b,t,split,tag,ok,value,pos⟩ := posted
  obtain ⟨l,x,r,actual,rfl,rfl,rfl⟩ := split_project split
  rw [state] at ok
  exact ⟨l,rfl,x,r,t,actual,select_iff.mp tag,ok,value,pos⟩

/-- Reuse concerns the two distinct occurrences in *this key's* charge
    list. The other alternatives are located in the original input. -/
def Budget (users : Directory) (k : Nat) (s : State n) (xs : List (Step p n)) : Prop :=
  ∀ (a : Asset) (i : Fin n) (limit : Request → Nat) (book : List Request),
    released k (project k xs) ⊆ book →
    (ledger s xs).balance a i + outside k a i (journal s xs) + (book.map limit).sum <
      s.balance a i →
    Reuse (p.sha k) (charges a i s (project k xs)) ∨
    ∃ c ∈ charges a i s (project k xs), ∃ l, Charged k a i s xs l c ∧
      (limit c.request.val < c.value ∨ Alternative (signer users k) (project k l) c.request)

theorem budget (valid : Timed users xs) : Budget users k s xs := by
  intro a i limit book all drop
  rw [← state k,← outflow] at drop
  rcases SignedBudget.excess (limit := limit) (timed_iff.mp valid k) all drop with
    repeated | ⟨c,mem,prior,y,posted,reason⟩
  · exact .inl repeated
  obtain ⟨l,rfl,actual⟩ := charged posted
  exact .inr ⟨c,mem,l,actual,reason⟩

structure Report (entries : List Entry) (users : Directory) (k : Nat)
    (s : State n) (xs : List (Step p n)) : Prop where
  timed : TimedHistory.Timed (signer users k) (project k xs)
  observations : TimedHistory.events (project k xs) = events xs
  ordered : (TimedHistory.calls (project k xs)).map SignedHistory.Call.inv = invocations xs
  state : TimedHistory.ledger s (project k xs) = ledger s xs
  rows : TimedHistory.journal s (project k xs) = (journal s xs).map (Row.project k)
  balanced : SignedHistory.Balanced s (ledger s xs) ((journal s xs).map (Row.project k))
  loss : Loss entries users k s xs
  budget : Budget users k s xs

def Checked (entries : List Entry) : Prop :=
  ∀ {n : Nat} {p : Population} (users : Directory) (s : State n) (xs : List (Step p n)),
    Mapped entries (invocations xs) → Timed users xs →
    Recorded entries users s xs ∧ ∀ k, Report entries users k s xs

theorem checked (pass : approved entries) : Checked entries := by
  intro n p users s xs mapped valid
  refine ⟨recorded pass mapped valid,fun k => ?_⟩
  have timed := timed_iff.mp valid k
  have paths : Mapped entries ((TimedHistory.calls (project k xs)).map SignedHistory.Call.inv) :=
    (ordered k xs).symm ▸ mapped
  obtain ⟨flow,_,drop⟩ := TimedHistory.checked pass _ s _ paths timed
  rw [state,rows] at flow
  exact ⟨timed,observations k xs,ordered k xs,state k s xs,rows k s xs,flow,
    loss valid drop,budget valid⟩

end SoraSwap.MultiSigner
