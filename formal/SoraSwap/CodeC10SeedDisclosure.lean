/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10SeedLedger
import SoraSwap.CodeSeedDisclosure
import SoraSwap.CodeSeedFailure

/-! Read-only effects, complete public reconstruction, and the observations
which survive a failed call in the symbolic host log. -/
namespace SoraSwap.CodeC10SeedDisclosure
open CodeImage (File)
open CodeSeedMachine (Event Result)
open CodeSeedGuards (Input)
open CodeC10SeedReplay (inspect actual)
open CodeSeedGate (Consistent)
open CodeSeedAdmin (Store)
open CodeSeedViews (View Reply resolve lookup report display recover History Choose session)
open CodeSeedDisclosure (difference Change)
open CodeSeedAccounting (Credit Sum)
open SeedPosted (Manager State)

variable {n : Nat} {f g : File}

theorem frame (ok : CodeC10SeedProgram.check f = true) (v : View) (i : Input)
    (root : i.method = .root v.action) :
    inspect f i = some v.result := by
  rw [actual ok,CodeSeedGuards.select,root]
  cases v <;> rfl

theorem inert (ok : CodeC10SeedProgram.check f = true) (v : View) (i : Input)
    (root : i.method = .root v.action) :
    ∃ r, inspect f i = some r ∧ r.log = v.keys.map Event.lookup ∧
      (CodeSeedDecode.effects r).log = [] ∧ r.final = .returned v.cells ∧
      v.cells.length = v.action.width :=
  ⟨_,frame ok v i root,rfl,by cases v <;> rfl,rfl,by cases v <;> rfl⟩

def observe (file : File) (s : Store n) (subject : Fin n) (i : Input) : Option (Reply n) := do
  let r ← inspect file i
  let .returned out := r.final | none
  return ⟨← out.mapM (resolve s subject),← r.log.mapM (lookup s)⟩

def read (file : File) (s : Store n) (subject : Fin n) (v : View) :=
  observe file s subject v.input

theorem observed (ok : CodeC10SeedProgram.check f = true) (s : Store n) (subject : Fin n)
    (v : View) (i : Input) (root : i.method = .root v.action) :
    observe f s subject i = some (report v (display s subject v)) := by
  rw [observe,frame ok v i root]
  cases v <;> rfl

theorem exactRead (ok : CodeC10SeedProgram.check f = true) (s : Store n) (subject : Fin n) (v : View) :
    read f s subject v = some (report v (display s subject v)) :=
  observed ok s subject v v.input rfl

theorem same (a : CodeC10SeedProgram.check f = true) (b : CodeC10SeedProgram.check g = true)
    (s t : Store n) (p q : Fin n) (v : View) :
    read f s p v = read g t q v ↔ display s p v = display t q v := by
  rw [exactRead a,exactRead b,Option.some.injEq]
  exact ⟨fun h => congrArg Reply.values h,fun h => congrArg (report v) h⟩

theorem publicStore (ok : CodeC10SeedProgram.check f = true) (s : Store n) (subject : Fin n) :
    recover (fun v => (read f s subject v).map Reply.values) = some (s,subject) := by
  simp only [exactRead ok]
  obtain ⟨_,a,p,_,_⟩ := s
  cases a <;> cases p <;> rfl

theorem indistinguishable (a : CodeC10SeedProgram.check f = true) (b : CodeC10SeedProgram.check g = true)
    (s t : Store n) (p q : Fin n) :
    (∀ v, read f s p v = read g t q v) ↔ s = t ∧ p = q := by
  constructor
  · intro eq
    have yes := publicStore a s p
    simp only [eq,publicStore b,Option.some.injEq,Prod.mk.injEq] at yes
    exact ⟨yes.1.symm,yes.2.symm⟩
  · rintro ⟨rfl,rfl⟩ v
    exact (same a b s s p p v).2 rfl

theorem adaptive (a : CodeC10SeedProgram.check f = true) (b : CodeC10SeedProgram.check g = true)
    (s t : Store n) (p q : Fin n) (choose : Choose n)
    (equal : ∀ seen v, choose seen = some v → display s p v = display t q v)
    (fuel : Nat) (seen : History n) :
    session (read f s p) choose fuel seen =
      session (read g t q) choose fuel seen := by
  induction fuel generalizing seen with
  | zero => simp only [session]
  | succ k ih =>
    rw [session,session]
    cases chose : choose seen with
    | none => rfl
    | some v =>
      simp only [(same a b s t p q v).2 (equal seen v chose),ih]

def compare (file : File) (before after : Store n) (p q : Fin n) : Option Change := do
  let a ← read file before p .state
  let b ← read file after q .state
  difference a.values b.values

variable {c : Manager n} {s v : State n} {a b : Store n}
  {bs : List (PostedHistory.Batch n)} {ks : List Credit}

theorem amounts (ok : CodeC10SeedProgram.check f = true) (p q : Fin n) (time : a.slot ≤ b.slot)
    (count base quote minted : Nat)
    (steps : b.totals.count = a.totals.count + count)
    (first : b.totals.base = a.totals.base + base)
    (second : b.totals.quote = a.totals.quote + quote)
    (shares : b.totals.shares = a.totals.shares + minted) :
    compare f a b p q = some ⟨count,base,quote,minted,b.slot⟩ := by
  simp [compare,exactRead ok,CodeSeedViews.report,CodeSeedViews.display,difference,
    guard,steps,first,second,shares,time]

theorem interval (ok : CodeC10SeedProgram.check f = true) (p q : Fin n)
    (initial : Consistent c s a) (final : Consistent c v b) (sum : Sum s v bs ks) :
    compare f a b p q = some ⟨bs.length,(ks.map Credit.base).sum,
      (ks.map Credit.quote).sum,(ks.map Credit.shares).sum,v.slot⟩ := by
  obtain ⟨_,_,_,_,_,_,u,t⟩ := initial
  obtain ⟨_,_,_,_,_,_,w,h⟩ := final
  rw [← h]
  apply amounts ok
  · rw [t,h]; exact sum.slots
  · rw [w,u]; exact sum.count
  · rw [w,u]; exact sum.base
  · rw [w,u]; exact sum.quote
  · rw [w,u]; exact sum.shares

theorem one {m : Liquidity.Terms} {u w : Nat} (ok : CodeC10SeedProgram.check f = true)
    (p q : Fin n) (initial : Consistent c s a) (final : Consistent c v b)
    (time : s.slot ≤ v.slot) (mint : SeedPosted.Mint c s v u w m) :
    compare f a b p q = some ⟨1,u,w,m.minted,v.slot⟩ := by
  obtain ⟨_,_,_,_,_,_,i,t⟩ := initial
  obtain ⟨_,_,_,_,_,_,j,h⟩ := final
  rw [← h]
  apply amounts ok
  · rw [t,h]; exact time
  all_goals rw [j,i,mint.counters]; rfl

open CodeSeedRules (seedInput check selected)
open CodeSeedSpec (spec)
open CodeSeedDecode (effects)
open CodeSeedFailure (refusal projected late)
open CodeC10SeedLedger (prepare recognized)
open CodeSeedRuntime (atomic)

theorem reply (h : CodeC10SeedProgram.check f = true) (paused : Bool) (factory actor : Fin n) (u w minted : Nat) :
    inspect f (seedInput paused factory actor u w minted) =
      some (spec (.seed (check paused factory actor u w minted))) := by
  rw [actual h,selected]

theorem comparison {factory caller : Fin n} (ok : CodeC10SeedProgram.check f = true) (u w m : Nat)
    (other : caller ≠ factory) :
    ∃ r, inspect f (CodeSeedRules.seedInput false factory caller u w m) =
        some r ∧ r.final = .aborted 2 7 ∧
      r.log.filterMap (fun e => match e with
        | .publish value => some value
        | _ => none) = [.field 11,.authority,.lit 2] := by
  rw [reply ok]
  simp only [CodeSeedRules.check,Bool.false_eq_true,ite_false,other,ne_eq,not_false_eq_true,ite_true]
  exact ⟨_,rfl,rfl,rfl⟩

variable (h : CodeC10SeedProgram.check f = true)
  {c : Manager n} {s : State n} {sender : Fin n} {u w minted : Nat} {r : Result}

include h

theorem rejected
    (deny : refusal (check c.paused c.allowedFactory sender u w minted) = some r)
    (s : State n) (height : Nat) :
    (inspect f (seedInput c.paused c.allowedFactory sender u w minted)).map effects = some r ∧
    prepare f c s sender height u w minted = none := by
  refine ⟨by rw [reply h,Option.map_some,projected _ _ deny],?_⟩
  simp only [prepare,recognized h]
  split
  · rename_i ok
    obtain ⟨off,same,a,b,d⟩ := ok
    simp [check,off,same,Nat.ne_of_gt a,Nat.ne_of_gt b,Nat.ne_of_gt d,refusal] at deny
  · rfl

theorem zero (active : c.paused = false) (a : 0 < u) (b : 0 < w)
    (s : State n) (height : Nat) (tentative : Ledger.State n) :
    (inspect f (seedInput c.paused c.allowedFactory c.allowedFactory u w 0)).map effects =
      some late ∧
    atomic s ((prepare f c s c.allowedFactory height u w 0).map fun o => (o,tentative)) =
      (s.ledger,s.totals,s.slot,none) := by
  have deny : refusal (check c.paused c.allowedFactory c.allowedFactory u w 0) = some late := by
    simp [check,active,Nat.ne_of_gt a,Nat.ne_of_gt b,refusal]
  obtain ⟨ok,fail⟩ := rejected h deny s height
  exact ⟨ok,by rw [fail]; rfl⟩

end SoraSwap.CodeC10SeedDisclosure
