/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSeedAccounting
import SoraSwap.CodeSeedSettlement
import SoraSwap.CodeSeedViews

/-! Public snapshots determine the exact volume of a checked interval.
For a single seed, both deposits, minted shares and the execution slot
are recoverable from liquidity_state alone. -/
namespace SoraSwap.CodeSeedDisclosure
open CodePolicy (Loaded)
open CodeSeedGate (Consistent)
open CodeSeedAdmin (Store Value)
open CodeSeedViews (read exactRead)
open CodeSeedAccounting (Credit Sum)
open SeedPosted (State Manager)
open CodeImage (File)

structure Change where
  count : Nat
  base : Nat
  quote : Nat
  minted : Nat
  slot : Nat
  deriving DecidableEq, Repr

variable {n : Nat}

def difference (before after : List (Value n)) : Option Change := do
  let [.integer c,.quantity b,.quantity q,.quantity s,.integer t] := before | none
  let [.integer d,.quantity x,.quantity y,.quantity z,.integer h] := after | none
  guard (c ≤ d ∧ b ≤ x ∧ q ≤ y ∧ s ≤ z ∧ t ≤ h)
  return ⟨d-c,x-b,y-q,z-s,h⟩

def compare (file : File) (before after : Store n) (p q : Fin n) : Option Change := do
  let a ← read file before p .state
  let b ← read file after q .state
  difference a.values b.values

variable {x : Loaded} {c : Manager n} {s v : State n} {a b : Store n}
  {bs : List (PostedHistory.Batch n)} {ks : List Credit}

theorem amounts (ok : CodeSeedImage.Checked x) (p q : Fin n) (time : a.slot ≤ b.slot)
    (count base quote minted : Nat)
    (steps : b.totals.count = a.totals.count + count)
    (first : b.totals.base = a.totals.base + base)
    (second : b.totals.quote = a.totals.quote + quote)
    (shares : b.totals.shares = a.totals.shares + minted) :
    compare x.file a b p q = some ⟨count,base,quote,minted,b.slot⟩ := by
  simp [compare,exactRead ok,CodeSeedViews.report,CodeSeedViews.display,difference,
    guard,steps,first,second,shares,time]

theorem interval (ok : CodeSeedImage.Checked x) (p q : Fin n)
    (initial : Consistent c s a) (final : Consistent c v b) (sum : Sum s v bs ks) :
    compare x.file a b p q = some ⟨bs.length,(ks.map Credit.base).sum,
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

theorem one {m : Liquidity.Terms} {u w : Nat} (ok : CodeSeedImage.Checked x)
    (p q : Fin n) (initial : Consistent c s a) (final : Consistent c v b)
    (time : s.slot ≤ v.slot) (mint : SeedPosted.Mint c s v u w m) :
    compare x.file a b p q = some ⟨1,u,w,m.minted,v.slot⟩ := by
  obtain ⟨_,_,_,_,_,_,i,t⟩ := initial
  obtain ⟨_,_,_,_,_,_,j,h⟩ := final
  rw [← h]
  apply amounts ok
  · rw [t,h]; exact time
  all_goals rw [j,i,mint.counters]; rfl

theorem comparison {factory caller : Fin n} (ok : CodeSeedImage.Checked x) (u w m : Nat)
    (other : caller ≠ factory) :
    ∃ r, CodeSeedGuards.inspect x.file (CodeSeedRules.seedInput false factory caller u w m) =
        some r ∧ r.final = .aborted 2 7 ∧
      r.log.filterMap (fun e => match e with
        | .publish value => some value
        | _ => none) = [.field 11,.authority,.lit 2] := by
  rw [CodeSeedRules.reply ok]
  simp only [CodeSeedRules.check,Bool.false_eq_true,ite_false,other,ne_eq,not_false_eq_true,ite_true]
  exact ⟨_,rfl,rfl,rfl⟩

end SoraSwap.CodeSeedDisclosure
