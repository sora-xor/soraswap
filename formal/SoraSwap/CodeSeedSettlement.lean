/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSeedGate
import SoraSwap.CodeSeedSigned

/-! Each posted invocation stages the same pair as the nested position receives.
Outer entry checks and the nested host grant are separate premises. -/
namespace SoraSwap.CodeSeedSettlement
open SeedPosted (Manager State Route Action Applied)
open CodePolicy (Loaded)
open CodeSeedCommit (Call extract lines)
open CodeSeedRuntime (receipt execute)
open AssetPermit (Approval)
open PostedHistory (Policy)

variable {n : Nat}
abbrev Permit (n : Nat) := Fin n → AssetAccess.Role → Bool

structure Settled (file : CodeImage.File) (entries : List AssetAccess.Entry)
    (c : Manager n) (s v : State n) (x : MultiSigner.Call n) (actor : Fin n)
    (i : Action) (a : Call n) (m : Liquidity.Terms) : Prop where
  extracted : extract c s actor v.slot i = some a
  sender : a.sender = c.factory.account
  ops : lines c a = x.inv.ops
  nested : Liquidity.Projection.accept (SeedPosted.order c a.base a.quote)
    s.base.reserve s.quote.reserve s.base.total = some m
  minted : SeedPosted.Mint c s v a.base a.quote m
  positive : 0 < m.minted
  run : execute file c s a.sender v.slot a.base a.quote a.left a.right x.inv.auth =
    some (receipt c s v.slot a.base a.quote m,v.ledger)
  ledger : v.ledger.supply = s.ledger.supply ∧
    ∀ coin, v.ledger.balance coin c.executor = s.ledger.balance coin c.executor
  granted : ∀ permit : Permit n,
    CodeSeedGate.invoke file entries c s a.sender v.slot a.base a.quote a.left a.right x.inv.auth permit =
      if permit c.factory.account .assetOps then some (receipt c s v.slot a.base a.quote m,v.ledger)
      else none
  updated : ∀ store, CodeSeedGate.Consistent c s store →
    CodeSeedGate.Consistent c v (CodeSeedGate.applyOutput store (receipt c s v.slot a.base a.quote m))

variable {files : List Loaded} {entries : List AssetAccess.Entry} {image : Loaded}
  {d : Policy n} {c : Manager n} {s v : State n} {x : MultiSigner.Call n} {p : Approval n}
  {r : Route} {actor : Fin n} {i : Action}

theorem settled (bundle : CodeSeedImage.Bundle files entries) (h : CodeSeedImage.Checked image)
    (app : Applied d c s x v p r actor i) (ready : SeedPosted.Ready c s) :
    ∃ a m, Settled image.file entries c s v x actor i a m := by
  obtain ⟨next,chosen,after⟩ := app.chosen
  obtain ⟨a,m,w⟩ := CodeSeedCommit.witness chosen
  have mint : SeedPosted.Mint c s v a.base a.quote m := by
    have made := w.minted v.ledger
    rw [← after] at made
    exact made
  have paid := app.actual
  rw [← w.ordered] at paid
  have run : execute image.file c s a.sender v.slot a.base a.quote a.left a.right x.inv.auth =
      some (receipt c s v.slot a.base a.quote m,v.ledger) := by
    rw [CodeSeedRuntime.executed h app.binding w.accepted,ite_eq_left ⟨w.caller,w.base,w.quote⟩]
    unfold lines at paid
    rw [paid,Option.map_some]
  obtain ⟨_,supply,balance,_⟩ := app.preserved ready
  refine ⟨a,m,w.input,w.caller,w.ordered,w.accepted,mint,mint.terms.positive,run,
    ⟨supply,balance⟩,fun permit => ?_,fun _ before => (CodeSeedGate.written before mint).1⟩
  rw [CodeSeedGate.gated bundle,run,w.caller]

theorem unique {a b : Call n} {m t : Liquidity.Terms}
    (one : Settled image.file entries c s v x actor i a m)
    (two : Settled image.file entries c s v x actor i b t) : a = b ∧ m = t := by
  have eq := Option.some.inj (one.extracted.symm.trans two.extracted)
  subst b
  exact ⟨rfl,Option.some.inj (one.nested.symm.trans two.nested)⟩

end SoraSwap.CodeSeedSettlement
