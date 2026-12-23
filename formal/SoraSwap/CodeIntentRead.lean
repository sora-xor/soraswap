/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentExecution

/-!
Decode the public view results of the settlement router. A state query
exposes ten numbers, including the nonce and a solver-presence bit.
The owner, solver account, asset identifiers, opening and fill slots
and ledger balances do not appear in this interface. Configuration
publishes both routing accounts. Adaptive queries can use every earlier
answer when choosing what to read next.
-/
namespace SoraSwap.CodeIntentRead
open CodeIntentMachine (Cell Result)
open CodeIntentSelect (Registry Frame base stored settlement select)
open CodeIntentExecution (actual inspect preview)
open CodeIntentDecode (writes packets)
open EscrowExecution (Context)
open EscrowExecution.Projection (status)
open Escrow (Config State Row)
open CodePolicy (Loaded)

variable {n : Nat} {x : Loaded}

def value (f : Frame n) : Cell → Option Nat
  | .lit 12 => some 1
  | .lit 19 | .lit 20 => some 0
  | .field 9 => f.row.map fun r => status r.result
  | .field 5 => CodeIntentGuards.quantity f (.field 5)
  | .field 6 => CodeIntentGuards.quantity f (.field 6)
  | .field 7 => f.row.map fun r => (stored r).bps
  | .field 8 => f.row.map fun r => r.terms.expiry
  | .field 42 => f.row.map fun r => (stored r).nonce
  | .field 38 => f.row.map fun r => ((settlement r).map (·.2.2.1)).getD 0
  | .field 39 => f.row.map fun r => ((settlement r).map (·.2.2.2)).getD 0
  | _ => none

def cells (r : Result) := match r.final with
  | .returned vs => some vs
  | .aborted .. => none

def numbers (file : CodeImage.File) (f : Frame n) := do
  let vs ← (inspect file f).bind cells
  vs.mapM (value f)

def config (file : CodeImage.File) (f : Frame n) : Option (Fin n × Fin n) := do
  let [a,b] ← (inspect file f).bind cells | none
  return (← CodeIntentGuards.account f a,← CodeIntentGuards.account f b)

def query (file : CodeImage.File) (m : Registry) (c : Config n) (ctx : Context n)
    (s : State n) (i : Nat) :=
  numbers file (base m c ctx s i .state)

def publicRow : Option (Row n) → List Nat
  | none => [0,0,0,0,0,0,0,0,0,0]
  | some r =>
    let (bound,amountOut,solverFee) := match r.result with
      | some ⟨_,_,.filled q cost⟩ => (1,q,cost)
      | _ => (0,0,0)
    [1,status r.result,r.terms.amount,(stored r).minimum,(stored r).bps,r.terms.expiry,
      (stored r).nonce,bound,amountOut,solverFee]

theorem fixed (ok : CodeIntentImage.Checked x) (m : Registry) (c : Config n) (ctx : Context n)
    (s : State n) (i : Nat) :
    config x.file (base m c ctx s i .config) = some (c.custody,c.fees) ∧
    numbers x.file (base m c ctx s i .main) = some [1] := by
  simp only [config,numbers,inspect,actual ok]
  exact ⟨rfl,rfl⟩

theorem read (ok : CodeIntentImage.Checked x) (m : Registry) (c : Config n) (ctx : Context n)
    (s : State n) (i : Nat) :
    query x.file m c ctx s i = some (publicRow (s.book i)) := by
  rw [query,numbers,inspect,actual ok]
  cases hit : s.book i with
  | none => simp only [select,base,hit]; rfl
  | some r =>
    obtain ⟨o,b,u⟩ := r
    cases u with
    | none => simp only [select,base,hit]; rfl
    | some u =>
      obtain ⟨a,t,outcome⟩ := u
      cases outcome <;> simp only [select,base,hit] <;> rfl

/-- Every view terminates successfully without even a tentative state
write or transfer. Views cannot be decoded as a writer proposal. -/
theorem readOnly (ok : CodeIntentImage.Checked x) (f : Frame n)
    (view : f.method = .state ∨ f.method = .main ∨ f.method = .config) :
    ∃ r vs, inspect x.file f = some r ∧ r.final = .returned vs ∧
      writes r.log = [] ∧ packets r.log = [] ∧ preview x.file f = none := by
  rw [inspect,actual ok,CodeIntentExecution.previewed ok]
  rcases view with h | h | h <;> simp only [select,h] <;> exact ⟨_,_,rfl,rfl,rfl,rfl,rfl⟩

/-- The presence checks and the data field lookups have a fixed order
even for an absent row or an intent without a solver. -/
theorem lookups (ok : CodeIntentImage.Checked x) (f : Frame n) (view : f.method = .state) :
    (inspect x.file f).map (·.log) =
      some (CodeIntentSpec.reads [10,37,9,5,6,7,8,42,38,39]) := by
  rw [inspect,actual ok,select,view]; rfl

/-- The returned amounts agree with the fill receipt, including the
gross amount on a self-fill and the fee when the net transfer is zero. -/
theorem filled {m : Registry} {c : Config n} {ctx : Context n} {s : State n} {i q : Nat}
    {out : EscrowExecution.Result n}
    (ok : CodeIntentImage.Checked x) (safe : Escrow.Sound c s)
    (ran : EscrowExecution.Projection.execute .router c ctx s i (.fill q) = some out)
    (viewer : Context n) :
    ∃ o opened output minimum bps nonce,
      s.book i = some ⟨o,opened,none⟩ ∧ o.kind = .intent output minimum bps nonce ∧
      query x.file m c viewer out.state i =
        some [1,2,o.amount,minimum,bps,o.expiry,nonce,1,q,Escrow.fee c o bps] := by
  obtain ⟨o,opened,output,minimum,bps,nonce,cost,found,terms,saved,_,_,_,_,fee,_⟩ :=
    EscrowExecution.fill safe ran
  refine ⟨o,opened,output,minimum,bps,nonce,found,terms,?_⟩
  rw [read ok,saved,fee]
  simp only [publicRow,stored,terms,status]

inductive Question where
  | main | config | state (id : Nat)

inductive Answer (n : Nat) where
  | accounts (custody fees : Fin n)
  | values (xs : List Nat)

def ask (file : CodeImage.File) (m : Registry) (c : Config n) (ctx : Context n)
    (s : State n) : Question → Option (Answer n)
  | .main => (numbers file (base m c ctx s 0 .main)).map .values
  | .config => (config file (base m c ctx s 0 .config)).map fun (u,v) => .accounts u v
  | .state id => (query file m c ctx s id).map .values

inductive Plan (n : Nat) where
  | stop
  | request (question : Question) (next : Answer n → Plan n)

def collect (file : CodeImage.File) (m : Registry) (c : Config n) (ctx : Context n)
    (s : State n) : Plan n → Option (List (Question × Answer n))
  | .stop => some []
  | .request q next => do
    let response ← ask file m c ctx s q
    return (q,response) :: (← collect file m c ctx s (next response))

def Equivalent (c d : Config n) (s t : State n) : Prop :=
  c.custody = d.custody ∧ c.fees = d.fees ∧ ∀ i, publicRow (s.book i) = publicRow (t.book i)

theorem adaptive (ok : CodeIntentImage.Checked x) (m market : Registry) (c d : Config n)
    (ctx other : Context n) (s t : State n)
    (same : Equivalent c d s t) (questions : Plan n) :
    collect x.file m c ctx s questions = collect x.file market d other t questions := by
  have step (q : Question) : ask x.file m c ctx s q = ask x.file market d other t q := by
    cases q <;> simp only [ask,read ok,(fixed ok _ _ _ _ _).1,(fixed ok _ _ _ _ _).2,
      same.1,same.2.1,same.2.2]
  induction questions with
  | stop => rfl
  | request q next ih => simp only [collect,step,ih]

/-- Equality of public values is necessary as well as sufficient for
indistinguishability through every adaptive view transcript. -/
theorem observations (ok : CodeIntentImage.Checked x) (m market : Registry) (c d : Config n)
    (ctx other : Context n) (s t : State n) :
    (∀ questions, collect x.file m c ctx s questions =
        collect x.file market d other t questions) ↔ Equivalent c d s t := by
  refine ⟨fun h => ?_,fun same => adaptive ok m market c d ctx other s t same⟩
  have accounts := h (.request .config (fun _ => .stop))
  simp [collect,ask,(fixed ok _ _ _ _ _).1] at accounts
  refine ⟨accounts.1,accounts.2,fun i => ?_⟩
  have row := h (.request (.state i) (fun _ => .stop))
  simpa [collect,ask,read ok] using row

end SoraSwap.CodeIntentRead
