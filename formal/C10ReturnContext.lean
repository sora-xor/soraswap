/- SPDX-License-Identifier: Apache-2.0 -/
import C10RollbackExamples
import SoraSwap.CodeC10ReturnTree

/-! Compiled router to pool account return, with synthetic VM bounds,
gas allowance, private ranges and account data. -/
namespace GuestReturns
open SoraSwap
open CodeC10ReturnTree (Trace Bill replay)
open CodeC10ReturnCheck (Snapshot check)
open CodeC10ReturnGas (Charges Grant)
open GuestDelivery (child cursor account)
open GuestChildren (env address)
open CodeC10GuestCalls (Invocation)
open IdentifierSamples (profile)
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def router : Invocation :=
  let j := GuestDelivery.router 7
  {j with ctx := {j.ctx with gas := 100000000}}

def first := router.calls.bind List.head?
theorem here : first.isSome := by decide +kernel
def visit := first.get here

def snapshot (gas : Nat) : Snapshot :=
  ⟨⟨0x130048,0,[],[]⟩,⟨0x700000,[],[]⟩,⟨100000000,3912506,3912506,3812506,gas⟩⟩

theorem called : router.calls = some [visit] := by
  have one {α : Type} (l : Option (List α)) (v : α)
      (len : l.map List.length = some 1) (head : l.bind List.head? = some v) :
      l = some [v] := by
    match l with
    | some [x] => cases Option.some.inj head; rfl
    | none | some [] | some (_::_::_) => simp at len
  exact one _ _ (by decide +kernel) (Option.some_get _).symm

theorem id : visit.id = 0xa9 := by decide +kernel

theorem halt : child.calls = some [] := by
  obtain ⟨ys,ok,len⟩ := Option.map_eq_some_iff.mp GuestDelivery.completed
  rw [List.length_eq_zero_iff.mp len] at ok
  exact ok

theorem funded :
    CodeC10ReturnDispatch.check env router visit child cursor (snapshot 501) = some 99960 := by
  decide +kernel

def wrong :=
  let s := snapshot 501
  {s with gas := {s.gas with boundary := 3812505}}

theorem mismatched :
    CodeC10ReturnDispatch.check env router visit child cursor wrong = none := by decide +kernel

open CodeC10ChildLaunch (launch admits enter)
open GuestDelivery (subject)
open CodeC10GuestHistory (Occurrence)

private theorem sent (j : Invocation) (v : Occurrence)
    (got : GuestChildren.extract j v address subject = some (1,⟨[],none⟩)) :
    launch env.files env.bundle env.table env.resolve j v address subject = some child := by
  simp only [GuestChildren.extract,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,
    Prod.mk.injEq] at got
  obtain ⟨u,g,c,pos,x,name,s,shape,d,found,tape,ok,count,empty⟩ := got
  simp only [launch,bind,pure,Option.bind_eq_some_iff,Option.some.injEq]
  have entered : enter subject 1 ⟨[],none⟩ = some child := (Option.some_get _).symm
  have auth : admits env.files env.bundle child := by decide +kernel
  exact ⟨u,g,c,pos,x,name,s,shape,d,found,tape,ok,child,by rw [count,empty,entered],
    (),by simp [guard,auth],rfl⟩


theorem authenticated : admits env.files env.bundle router := by decide +kernel

theorem started :
    launch env.files env.bundle env.table env.resolve router visit address subject = some child :=
  sent router visit (by decide +kernel)

private theorem single (j k : Invocation) (v : Occurrence)
    (auth : admits env.files env.bundle j) (only : j.calls = some [v])
    (service : v.id = 0xa9)
    (send : launch env.files env.bundle env.table env.resolve j v address subject = some k)
    (done : k.calls = some []) :
    CodeC10ChildTree.run env 1 j [.child address subject []] =
      some ⟨[.node k []],[]⟩ := by
  simp [CodeC10ChildTree.run,guard,auth,only,CodeC10ChildTree.walk,service,send,done,
    CodeC10ChildTree.consCall]

theorem spawned :
    CodeC10ChildTree.run env 1 router [.child address subject []] =
      some ⟨[.node child []],[]⟩ := by
  exact single _ _ _ authenticated called id started halt

end GuestReturns
