/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SignedExample
import SoraSwap.SignedHistory
import SoraSwap.CoverExecution

/-!
Composition at a checked transfer root. A successful funding call and the
tagged asset journal must agree on the transfer and its final ledger. The
example instantiates the root from the generated public bundle. It interprets
the single synthetic payload as one whole unit at the ledger scale.
-/
namespace SoraSwap.SignedFunding
open AssetAccess AssetTrace
open SignedHistory (Channel Call Row Origin Tagged Routed)
open CoverExecution (Config Controls)
open CoverExecution.Projection (initial)
open SignedExample

def root := "cover.policy_manager.fund_reserve"

def packet {n : Nat} (entry : Entry) (r : CanonicalRequest.Accepted)
    (c : Config n) (auth : Ledger.Admit n) (actor : Fin n) (q : Nat) : Call n :=
  ⟨⟨entry,auth,[⟨c.asset,.transfer actor c.vault q⟩]⟩,some r⟩

/-- Each successful modeled funding operation has exactly one matching
    instruction. Both paths use the very same admission function. -/
theorem posted {n : Nat} {s t : CoverExecution.State n} {c : Config n}
    {k : Controls n} {auth : Ledger.Admit n} {actor : Fin n} {q now : Nat}
    (entry : Entry) (r : CanonicalRequest.Accepted)
    (ok : CoverExecution.Projection.execute c k auth s actor now (.fund q) = some t) :
    let xs := [packet entry r c auth actor q]
    execute s.ledger (xs.map Call.inv) = t.ledger ∧
    SignedHistory.log s.ledger xs =
      [⟨some r,entry,⟨c.asset,.transfer actor c.vault q⟩⟩] ∧
    CoverExecution.Payment c s actor c.vault q t.ledger := by
  obtain ⟨_,out,moved,rfl⟩ := CoverExecution.funded ok
  have paid := CoverExecution.payment moved
  rw [CoverExecution.Projection.move,ite_eq_left paid.distinct] at moved
  refine ⟨?_,?_,paid⟩ <;>
    simp [packet,execute,Ledger.commit,SignedHistory.log,Ledger.run,moved]

def channel : Channel context :=
  ⟨world,key,account,fun addr => if addr = address then some "cover.policy_manager" else none,
    events,[],recorded⟩

-- A numeral keeps definitional equality checks on large balances cheap.
def unit : Nat := 10_000_000_000_000_000_000_000_000_000
theorem unit_scale : unit = 10^28 := by decide
def config : Config 2 := ⟨0,1,7,unit⟩
def allow : Ledger.Admit 2 := fun _ _ => true
def start : Ledger.State 2 :=
  ⟨fun a => if a = 7 then .closed else .absent,
   fun a => if a = 7 then unit else 0,
   fun a i => if a = 7 ∧ i = 0 then unit else 0⟩

theorem backed : Ledger.Backed start := by
  intro a
  by_cases h : a = 7
  · subst a; decide
  · simp [start,h]; rfl

def funding (e : Entry) := packet e accepted config allow 0 unit

def output := Ledger.commit allow start [⟨7,.transfer 0 1 unit⟩]

theorem funded (k : Controls 2) :
    CoverExecution.Projection.execute config k allow (initial start) 0 3 (.fund unit) =
      some { initial start with ledger := output } := rfl

theorem routed {e : Entry} (name : e.name = root) : Routed channel e accepted :=
  ⟨path,released.1,sig,address,"cover.policy_manager",method,attached,
    bound.1,bound.2.1,bound.2.2,rfl,name⟩

def Settled (entries : List Entry) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ Mapped entries [ (funding e).inv ] ∧
    Tagged channel [funding e] ∧ Origin channel e accepted ∧
    Attributed entries e ⟨7,.transfer (0 : Fin 2) 1 unit⟩ ∧
    (∀ k, CoverExecution.Projection.execute config k allow (initial start) 0 3 (.fund unit) =
      some { initial start with ledger := output }) ∧
    (∀ k, CoverExecution.History config (initial start)
      (CoverExecution.Projection.applyCall config k allow (initial start) 0 3 (.fund unit))) ∧
    execute start [(funding e).inv] = output ∧
    output.balance 7 0 = 0 ∧ output.balance 7 1 = unit ∧ Ledger.Backed output ∧
    SignedHistory.amount true true 7 0 (SignedHistory.log start [funding e]) = unit ∧
    ¬ SignerIsolation.Known channel.world (.key channel.key)

theorem mapped_payment {entries : List Entry} {e : Entry}
    (mem : e ∈ entries) (reachable : Reach e.plan .transfer) (r : CanonicalRequest.Accepted) :
    Mapped entries [(packet e r config allow 0 unit).inv] := by
  intro x seen
  obtain rfl := List.mem_singleton.mp seen
  refine ⟨mem,?_⟩
  intro op hit
  obtain rfl := List.mem_singleton.mp hit
  exact reachable

theorem labels {c : SignedCalls.Context} {ch : Channel c} {e : Entry}
    {r : CanonicalRequest.Accepted} (route : Routed ch e r) :
    Tagged ch [packet e r config allow 0 unit] := by
  intro x seen req eq
  obtain rfl := List.mem_singleton.mp seen
  change some r = some req at eq
  obtain rfl := Option.some.inj eq
  exact route

/-- Derive the matching run from the journal's debit for any such channel. -/
private theorem from_loss {entries : List Entry} {e : Entry} {c : SignedCalls.Context}
    {ch : Channel c} {req : CanonicalRequest.Accepted} (pass : approved entries)
    (mapped : Mapped entries [(packet e req config allow 0 unit).inv])
    (tags : Tagged ch [packet e req config allow 0 unit])
    (secure : ¬ ch.world.exposedKey ch.key) (unique : ¬ SignedHistory.Collision ch req) :
    Origin ch e req ∧ Attributed entries e ⟨7,.transfer (0 : Fin 2) 1 unit⟩ := by
  have proof := SignedHistory.checked pass ch start [packet e req config allow 0 unit] mapped tags
  have decrease : output.balance 7 0 + 0 < start.balance 7 0 := by decide
  have loss := proof.2.1 7 0 decrease
  obtain ⟨row,member,r,tag,_,_,attr,source⟩ := loss
  change row ∈ [⟨some req,e,⟨7,.transfer 0 1 unit⟩⟩] at member
  have eq : row = ⟨some req,e,⟨7,.transfer 0 1 unit⟩⟩ := List.mem_singleton.mp member
  subst row
  change some req = some r at tag
  obtain rfl := Option.some.inj tag
  exact ⟨(source.resolve_left secure).resolve_left unique,attr⟩

/-- Derive a matching recorded run from a strict debit, discharging both
    alternatives in the example. No global hash injectivity is assumed. -/
theorem settled {entries : List Entry} (pass : approved entries)
    (included : root ∈ origins entries .transfer) : Settled entries := by
  obtain ⟨e,mem,name,reachable⟩ := (origins_iff _).mp included
  have mapped := mapped_payment mem reachable accepted
  have tags := labels (routed name)
  obtain ⟨matchRun,attr⟩ := from_loss pass mapped tags safe no_collision
  exact ⟨e,mem,name,mapped,tags,matchRun,attr,funded,fun k => .next .start k allow 0 3 (.fund unit),
    rfl,rfl,rfl,Ledger.batch_preserves allow [⟨7,.transfer 0 1 unit⟩] backed,rfl,secret_unknown⟩

end SoraSwap.SignedFunding
