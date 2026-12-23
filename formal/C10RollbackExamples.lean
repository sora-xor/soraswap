/- SPDX-License-Identifier: Apache-2.0 -/
import C10DeliveryExamples
import SoraSwap.CodeC10RollbackTree
import SoraSwap.CodeC10RollbackPayload

/-! The compiled router delivers an account result from a pool view.
The compiled cover writer posts exactly one authorized transfer in
the synthetic two-account ledger. No production accounts are used. -/
namespace GuestRollback
open SoraSwap
open CodeC10RollbackTree (Certified replay plan)
open CodeC10ChildTree (Output run complete closed)
open CodeC10GuestCalls (Invocation)
open CodeC10Queue (Valid)
open CodeC10HostQueue (change State Pricing)
open GuestChildren (env address)
open GuestDelivery (router subject cursor)
open GuestArguments (fixture)
set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

theorem checked {j : Invocation} {choices} {out : Output}
    (ok : run env 1 j choices = some out) : Certified 1 j out.children out.principals :=
  CodeC10RollbackTree.certified outcomeCatalog byteControl
    (closed (complete childSchemas linkedChain ok)) ok

open GuestDelivery (visit child)

theorem account :
    plan 1 (router 7) [.node child []] = some (.call .view 5 .done .done) := by
  obtain ⟨ys,halt,len⟩ := Option.map_eq_some_iff.mp GuestDelivery.completed
  rw [List.length_eq_zero_iff.mp len] at halt
  have id : visit.id = 0xa9 := by decide +kernel
  have kind : CodeC10RollbackCatalog.mode child.source = .view := by decide +kernel
  have tag : CodeC10RollbackTree.tag child = some 5 := by decide +kernel
  simp [plan,GuestDelivery.poolCall.2.1,CodeC10RollbackTree.walk,id,tag,halt,kind]

theorem pool {n : Nat} (s : State n) (valid : Valid change s.queued)
    (query : Option CodeC10Queue.Catalog) (fees : Pricing n) :
    run env 1 (router 7) [.child address subject []] = some ⟨[.node child []],[]⟩ ∧
    CodeC10DeliveryTree.replay IdentifierSamples.profile 1 (router 7)
      [.node child []] [.call cursor []] ∧
    Certified 1 (router 7) [.node child []] [] ∧
    replay query fees s 1 (router 7) [.node child []] [] = some (s,[]) := by
  have ran := GuestDelivery.poolCall.1
  have pass := GuestDelivery.roundTrip
  rw [GuestDelivery.rounds,ran,Option.map_some,Option.some.injEq] at pass
  have cert := checked ran
  refine ⟨ran,pass,cert,?_⟩
  rw [CodeC10RollbackTree.exact cert valid]
  rfl

theorem funding {n : Nat} (s : State n) (valid : Valid change s.queued)
    (query : Option CodeC10Queue.Catalog) (fees : Pricing n) (ds : List (CodeC10GuestQueue.Settings n)) :
    ∃ v, fixture.calls = some [v] ∧
      replay query fees s 1 fixture [] ds =
        CodeC10GuestQueue.replay query fees s [⟨v.id,v.regs⟩] ds ∧
      GuestWrite.settleFunding ⟨v.id,v.regs⟩ 25 = some (0,25,25,[3]) ∧
      GuestWrite.settleFunding ⟨v.id,v.regs⟩ 24 = none := by
  obtain ⟨v,ran,paid,denied⟩ := GuestArguments.settlement
  obtain ⟨out,ok,count⟩ := Option.map_eq_some_iff.mp GuestChildren.cover.1
  have cert := checked ok
  have nil : out.children = [] := List.length_eq_zero_iff.mp (Prod.mk.inj count).1
  have tree := closed (complete childSchemas linkedChain ok)
  obtain ⟨p,proof,_⟩ := GuestArguments.exact
  have one := proof.2
  obtain ⟨_,seen,weave⟩ := one
  cases Option.some.inj (ran.symm.trans seen)
  rw [nil] at cert tree
  have order := CodeC10GuestTree.unique tree proof
  refine ⟨v,ran,?_,paid,denied⟩
  rw [CodeC10RollbackTree.exact cert valid,order]
  cases weave with
  | write => rfl

open CodeC10RollbackPayload (Single needs)
open GuestArguments (payload)

theorem bare : Single payload GuestArguments.call :=
  CodeC10RollbackPayload.single GuestArguments.parsed

def replaceLast (field : NoritoChecksum.Bytes) :=
  PayloadFields.encode ((PayloadFields.decode 9 payload).1.set 8 field)

-- Even a supplied decoder accepting every present body cannot make
-- the modified transaction pass the browser payment parser.
theorem rejected :
    let anyAction := needs (fun _ => some [true]) id
    anyAction payload = some false ∧ anyAction (replaceLast [1,0]) = some true ∧
    anyAction (replaceLast [0,0]) = none ∧ anyAction (payload ++ [0]) = none ∧
    (CallPayload.parse (replaceLast [1,0])).isNone ∧
    (CallPayload.parse (replaceLast [0,0])).isNone := by decide +kernel

end GuestRollback
