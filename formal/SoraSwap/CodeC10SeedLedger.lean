/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10SeedReplay
import SoraSwap.CodeSeedHistory

/-! Project actual C10 comparisons onto the executor's payment journal.
The host supplies representable inputs and atomic ledger execution. The
factory and pool use the same sale choices and liquidity terms as SeedPosted. -/
namespace SoraSwap.CodeC10SeedLedger
open CodeC10SeedReplay (decode decoded)
open CodeC10SeedProgram (check)
open CodeSeedRules (payment seedInput selected)
open CodeSeedGuards (select)
open CodeSeedDecode (expected)
open CodeSeedRuntime (Output receipt payments atomic)
open CodeSeedCommit (extract lines witness)
open SeedPosted (Manager State Action Transition order stagePair depositPair)
open PostedHistory (Batch Policy scan lookup)
open Liquidity.Projection (accept)
open CodeImage (File)

variable {n : Nat} {f : File}

def move (file : CodeImage.File) (src dst : Fin n) (asset : Ledger.Asset) (q : Nat) :
    Option (List (Ledger.Op n)) := do
  match ← decode file (payment src dst q) with
  | .transfer => return [⟨asset,.transfer src dst q⟩]
  | .skip => return []
  | _ => none

theorem moved (h : check f = true) (src dst : Fin n) (asset : Ledger.Asset) (q : Nat) :
    move f src dst asset q =
      some (if dst = src then [] else AuctionSettlement.Projection.leg src dst asset q) := by
  by_cases positive : 0 < q <;> by_cases same : dst = src <;>
    simp [move,decoded h,payment,select,positive,same,expected,AuctionSettlement.Projection.leg]

theorem recognized (h : check f = true) (paused : Bool) (factory actor : Fin n)
    (u w minted : Nat) :
    decode f (seedInput paused factory actor u w minted) =
      if paused = false ∧ actor = factory ∧ 0 < u ∧ 0 < w ∧ 0 < minted then some .seed else none := by
  rw [decoded h,selected]
  cases paused <;> by_cases eq : actor = factory <;>
    simp [CodeSeedRules.check,expected,eq,Nat.pos_iff_ne_zero]
  by_cases a : u = 0 <;> by_cases b : w = 0 <;> by_cases d : minted = 0 <;>
    simp [a,b,d]

def prepare (file : File) (c : Manager n) (s : State n) (sender : Fin n)
    (height u w minted : Nat) : Option (Output n) := do
  let p ← decode file (seedInput c.paused c.allowedFactory sender u w minted)
  guard (p = .seed)
  let base ← move file c.allowedFactory c.executor c.base u
  let quote ← move file c.allowedFactory c.executor c.quote w
  return ⟨base ++ quote, ⟨s.totals.count + 1,s.totals.base + u,s.totals.quote + w,
    s.totals.shares + minted⟩,height,minted⟩

def execute (file : File) (c : Manager n) (s : State n) (sender : Fin n)
    (height u w : Nat) (left right : List (Ledger.Op n)) (auth : Ledger.Admit n) :
    Option (Output n × Ledger.State n) := do
  let m ← accept (order c u w) s.base.reserve s.quote.reserve s.base.total
  let o ← prepare file c s sender height u w m.minted
  let after ← Ledger.run auth s.ledger (payments c u w left right o)
  return (o,after)

section
variable (h : check f = true) {c : Manager n} {s : State n}
    {sender : Fin n} {height u w : Nat} {m : Liquidity.Terms}
    {left right : List (Ledger.Op n)} {auth : Ledger.Admit n}

include h

theorem staged (binding : SeedPosted.enabled c) (s : State n)
    (height u w : Nat) (m : Liquidity.Terms) (sender : Fin n) :
    prepare f c s sender height u w m.minted =
      if sender = c.factory.account ∧ 0 < u ∧ 0 < w ∧ 0 < m.minted then
        some (receipt c s height u w m) else none := by
  simp only [prepare,recognized h,binding.1,binding.2.1,true_and]
  split
  · simp [guard,moved h,c.first.symm]; rfl
  · rfl

theorem executed (binding : SeedPosted.enabled c)
    (ok : accept (order c u w) s.base.reserve s.quote.reserve s.base.total = some m)
    (height : Nat) (sender : Fin n) (left right : List (Ledger.Op n)) (auth : Ledger.Admit n) :
    execute f c s sender height u w left right auth =
      if sender = c.factory.account ∧ 0 < u ∧ 0 < w then
        (Ledger.run auth s.ledger (left ++ (stagePair c u w ++
          (depositPair c u w ++ right)))).map fun l => (receipt c s height u w m,l)
      else none := by
  simp only [execute,ok,Option.bind_eq_bind,Option.bind_some,staged h binding,
    (Liquidity.admission ok).positive,and_true]
  split
  · simp [payments,receipt,Option.map_eq_bind,Function.comp_def]
  · rfl

theorem refused (binding : SeedPosted.enabled c)
    (bad : sender ≠ c.factory.account ∨ u = 0 ∨ w = 0)
    (height : Nat) (left right : List (Ledger.Op n)) (auth : Ledger.Admit n) :
    execute f c s sender height u w left right auth = none := by
  cases ok : accept (order c u w) s.base.reserve s.quote.reserve s.base.total with
  | none => simp [execute,ok]
  | some m =>
    rw [executed h binding ok]
    split
    · grind
    · rfl

theorem rollback (binding : SeedPosted.enabled c)
    (fail : Ledger.run auth s.ledger (left ++ (stagePair c u w ++ (depositPair c u w ++ right))) = none)
    (sender : Fin n) (height : Nat) :
    atomic s (execute f c s sender height u w left right auth) =
      (s.ledger,s.totals,s.slot,none) := by
  cases ok : accept (order c u w) s.base.reserve s.quote.reserve s.base.total with
  | none => simp [atomic,execute,ok]
  | some m => simp [executed h binding ok,fail,atomic]

end

def replay (file : File) (c : Manager n) (s : State n) (actor : Fin n) (now : Nat)
    (i : Action) (auth : Ledger.Admit n) (next : Ledger.State n → State n) :
    Option (List (Ledger.Op n) × State n) := do
  let a ← extract c s actor now i
  let (o,l) ← execute file c s a.sender now a.base a.quote a.left a.right auth
  return (payments c a.base a.quote a.left a.right o,{next l with totals := o.totals,slot := o.slot})

variable {c : Manager n} {s : State n} {actor : Fin n} {now : Nat}
  {i : Action} {next : Ledger.State n → State n} {ops : List (Ledger.Op n)}

theorem exactCall (h : check f = true) (binding : SeedPosted.enabled c)
    (chosen : Transition c s actor now i (next,ops)) (auth : Ledger.Admit n) :
    replay f c s actor now i auth next =
      (Ledger.run auth s.ledger ops).map (fun l => (ops,next l)) := by
  obtain ⟨a,m,proof⟩ := witness chosen
  unfold replay
  simp only [proof.input,Option.bind_eq_bind,Option.bind_some,
    executed h binding proof.accepted,proof.caller,proof.base,proof.quote,
    and_self,ite_true]
  change ((Ledger.run auth s.ledger (lines c a)).map _).bind _ = _
  rw [proof.ordered]
  cases Ledger.run auth s.ledger ops with
  | none => rfl
  | some l =>
    have same : payments c a.base a.quote a.left a.right (receipt c s now a.base a.quote m) =
        ops := proof.ordered
    simp only [Option.map_some,Option.bind_some,same]
    change some (ops,{next l with totals := SeedPosted.counters s (order c a.base a.quote) m, slot := now}) = _
    rw [← proof.counters l,← proof.slot l]

def step (file : File) (d : Policy n) (c : Manager n) (s : State n) (b : Batch n) :
    Option (State n) := do
  let a ← lookup d b
  let r ← SeedPosted.route b.name
  let actor ← d.resolve.account (d.users a.ticket.key).account
  let i ← SeedPosted.read c a.ticket r
  let choice ← SeedPosted.plan c s actor (c.now a.ticket) i
  if a.ticket.address = c.address ∧ r.mode = c.mode ∧ c.assetOps a.ticket = true ∧
      SeedPosted.enabled c ∧ s.slot ≤ c.now a.ticket then
    let result ← replay file c s actor (c.now a.ticket) i (fun _ _ => true) choice.val.1
    if b.ops = result.1 ∧ b.ops ≠ [] then return result.2 else none
  else none

variable (h : check f = true)

include h

theorem simulate (d : Policy n) (c : Manager n) : step f d c = SeedPosted.step d c := by
  funext s b
  unfold step SeedPosted.step
  simp only [Option.bind_eq_bind]
  congr 1
  funext a
  congr 1
  funext r
  congr 1
  funext actor
  congr 1
  funext i
  congr 1
  funext choice
  obtain ⟨⟨next,ops⟩,chosen⟩ := choice
  dsimp only
  split
  · rename_i ok
    rw [exactCall h ok.2.2.2.1 chosen]
    simp only [ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2,true_and]
    by_cases matchOps : b.ops = ops
    · rw [matchOps]
      cases Ledger.run (fun _ _ => true) s.ledger ops <;> simp
    · cases Ledger.run (fun _ _ => true) s.ledger ops <;> simp [matchOps]
  · split
    · grind
    · rfl

theorem history (d : Policy n) (c : Manager n) (s : State n) (bs : List (Batch n)) :
    scan (step f d c) s bs = scan (SeedPosted.step d c) s bs := by
  rw [simulate h]

end SoraSwap.CodeC10SeedLedger
