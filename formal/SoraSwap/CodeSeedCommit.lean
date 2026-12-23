/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSeedRuntime

/-! Reconstruct the enclosing operation independently of the selected
journal. The sale owner may fund inventory but the executor always
runs with the factory as its immediate caller. -/
namespace SoraSwap.CodeSeedCommit
open CodePolicy (Loaded)
open SeedPosted (Manager State Action Transition order stagePair depositPair)
open CodeSeedRuntime (execute receipt payments)
open CodeImage (File)
open SaleActivation.Projection (proceeds)

structure Call (n : Nat) where
  sender : Fin n
  base : Nat
  quote : Nat
  left : List (Ledger.Op n)
  right : List (Ledger.Op n)

variable {n : Nat}

def extract (c : Manager n) (s : State n) (actor : Fin n) (now : Nat) :
    Action → Option (Call n)
  | .direct u w => some ⟨actor,u,w,[],[]⟩
  | .sale id claim => do
    let (u,w) ← c.plans id
    let b ← SeedPosted.stage c s id actor now claim
    let sale := (SeedPosted.extra b id (claim.getD 0)).sale id
    let terms := c.factory.terms id
    return ⟨c.factory.account,u,w,SeedPosted.refill c id actor (claim.getD 0),
      AuctionSettlement.Projection.leg c.factory.account terms.treasury terms.payment
        (proceeds sale (order c u w))⟩

def lines (c : Manager n) (a : Call n) :=
  a.left ++ (stagePair c a.base a.quote ++ (depositPair c a.base a.quote ++ a.right))

def replay (file : File) (c : Manager n) (s : State n) (actor : Fin n) (now : Nat)
    (i : Action) (auth : Ledger.Admit n) (next : Ledger.State n → State n) :
    Option (List (Ledger.Op n) × State n) := do
  let a ← extract c s actor now i
  let (o,l) ← execute file c s a.sender now a.base a.quote a.left a.right auth
  return (payments c a.base a.quote a.left a.right o,{next l with totals := o.totals,slot := o.slot})

variable {x : Loaded} {c : Manager n} {s v : State n} {actor : Fin n} {now : Nat}
  {i : Action} {next : Ledger.State n → State n} {ops : List (Ledger.Op n)}

structure Witness (c : Manager n) (s : State n) (actor : Fin n) (now : Nat)
    (i : Action) (next : Ledger.State n → State n) (ops : List (Ledger.Op n))
    (a : Call n) (m : Liquidity.Terms) : Prop where
  input : extract c s actor now i = some a
  caller : a.sender = c.factory.account
  base : 0 < a.base
  quote : 0 < a.quote
  accepted : Liquidity.Projection.accept (order c a.base a.quote)
    s.base.reserve s.quote.reserve s.base.total = some m
  ordered : lines c a = ops
  slot : ∀ l, (next l).slot = now
  counters : ∀ l, (next l).totals = SeedPosted.counters s (order c a.base a.quote) m
  minted : ∀ l, SeedPosted.Mint c s (next l) a.base a.quote m

theorem witness (chosen : Transition c s actor now i (next,ops)) :
    ∃ a m, Witness c s actor now i next ops a m := by
  cases chosen with
  | @direct u w m who _ route accepted =>
    simp only [Liquidity.Projection.route,decide_eq_true_eq,ite_true] at route
    have bp := route.2.2.2.1
    have qp := route.2.2.2.2.1
    exact ⟨⟨actor,u,w,[],[]⟩,m,rfl,who,bp,qp,accepted,by simp [lines],
      fun _ => rfl,fun _ => rfl,fun _ => SeedPosted.minted bp qp accepted⟩
  | @sale id claim u w b m _ pair before permitted accepted =>
    obtain ⟨_,_,_,bp,qp,_⟩ := SeedPosted.admitted permitted
    refine ⟨⟨c.factory.account,u,w,SeedPosted.refill c id actor (claim.getD 0),_⟩,m,
      ?_,rfl,bp,qp,accepted,rfl,fun _ => rfl,fun _ => rfl,fun _ => SeedPosted.minted bp qp accepted⟩
    simp [extract,pair,before]; rfl

theorem exactCall (h : CodeSeedImage.Checked x) (binding : SeedPosted.enabled c)
    (chosen : Transition c s actor now i (next,ops)) (auth : Ledger.Admit n) :
    replay x.file c s actor now i auth next =
      (Ledger.run auth s.ledger ops).map (fun l => (ops,next l)) := by
  obtain ⟨a,m,proof⟩ := witness chosen
  unfold replay
  simp only [proof.input,Option.bind_eq_bind,Option.bind_some,
    CodeSeedRuntime.executed h binding proof.accepted,proof.caller,proof.base,proof.quote,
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

end SoraSwap.CodeSeedCommit
