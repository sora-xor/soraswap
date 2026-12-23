/- SPDX-License-Identifier: Apache-2.0 -/
import C10ChildExamples
import SoraSwap.CodeC10DeliveryOutput

/-! Replay the router calling execution_account on the compiled pool.
The two VMs use different pointer locations. All host replies and
account identifiers here are synthetic. -/
namespace GuestDelivery
open SoraSwap
open CodeC10DeliveryPacket (transfer collect)
open CodeC10DeliveryTree (Hint replay)
open CodeC10GuestISA (Host)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestHistory (Occurrence)
open CodeC10ArgumentHeap (Cursor copy)
open CodeC10ArgumentBrowser (Seed)
open CodeC10ChildLaunch (enter launch)
open CodeC10ChildTree (run)
open CodeC10WordMemory (store)
open IdentifierSamples (profile)
open GuestChildren (address env)
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def account (x : UInt8) :=
  IdentifierFrame.envelope (.account (4::1::List.replicate 48 x))

def subject : Seed := { GuestChildren.subject with
  mem := copy GuestChildren.subject.mem 0x120300 (account 7) }

theorem ready : (enter subject 1 ⟨[],none⟩).isSome := by decide +kernel
def child := (enter subject 1 ⟨[],none⟩).get ready

def cursor : Cursor := ⟨0x130040,0x200000⟩

def deposit (x : UInt8) : CodeC10Region.Store :=
  ⟨⟨0x200000,0x200000+(account x).length⟩,fun i => ((account x)[i]?.getD 0).toBitVec⟩

def answers (x : UInt8) : Host := fun n id b port => do
  if id = 0xa9 then
    return ⟨[],[deposit x,store (b 14).toNat 0x200000]⟩
  GuestChildren.answers n id b port

def router (x : UInt8) : Invocation := { GuestChildren.router with
  ctx := {GuestChildren.router.ctx with host := answers x} }

def call (x : UInt8) := (router x).calls.bind List.head?
theorem arrived (x : UInt8) (hx : x = 7 ∨ x = 8) : (call x).isSome := by
  rcases hx with rfl|rfl <;> decide +kernel
def visit := (call 7).get (arrived 7 (.inl rfl))

theorem completed : child.calls.map List.length = some 0 := by decide +kernel
theorem result : collect profile child [.account] = some [account 7] := by decide +kernel

def cross (x : UInt8) := transfer (router x) {GuestChildren.visit with cut := 87}

theorem reached : (cross 7).isSome := by decide +kernel
def taken := (cross 7).get reached
theorem installed : (CodeC10DeliveryWrite.check profile cursor taken [.account] [account 7]).isSome :=
  by decide +kernel

def wrong := (call 8).get (arrived 8 (.inr rfl))
theorem returned : (cross 8).isSome := by decide +kernel
def other := (cross 8).get returned

theorem rejected :
    (CodeC10DeliveryWrite.check profile cursor other [.account] [account 7]).isSome = false :=
  by decide +kernel
theorem wellFormed :
    (CodeC10DeliveryWrite.check profile cursor other [.account] [account 8]).isSome :=
  by decide +kernel

private theorem observed (v : Occurrence) (x : UInt8) (cut : v.cut = 87) :
    transfer (router x) v = cross x := by
  unfold cross transfer
  rw [cut]

private theorem compare (v : Occurrence) (x : UInt8) (cut : v.cut = 87)
    (b : CodeC10DeliveryPacket.Boundary) (got : cross x = some b) :
    CodeC10DeliveryCheck.verify profile (router x) v child cursor =
      CodeC10DeliveryWrite.check profile cursor b [.account] [account 7] := by
  have sel : CodeC10DeliverySchema.plan child.source.name = some [.account] := by decide +kernel
  simp only [CodeC10DeliveryCheck.verify,sel,Option.bind_eq_bind,Option.bind_some,result,
    observed v x cut,got]

theorem delivered :
    (CodeC10DeliveryCheck.verify profile (router 7) visit child cursor).isSome := by
  rw [compare visit 7 (by decide +kernel) taken (Option.some_get _).symm]
  exact installed

theorem substituted :
    (CodeC10DeliveryCheck.verify profile (router 8) wrong child cursor).isSome = false := by
  rw [compare wrong 8 (by decide +kernel) other (Option.some_get _).symm]
  exact rejected

open CodeC10ChildLaunch (admits)

-- A successful run alone checks the input handoff. Apply the new check
-- to the exact tree returned by that run, with one publication cursor.
def rounds (j : Invocation) :=
  (run env 1 j [.child address subject []]).map fun out =>
    replay profile 1 j out.children [.call cursor []]

private theorem single {α : Type} (l : Option (List α)) (v : α)
    (len : l.map List.length = some 1) (first : l.bind List.head? = some v) :
    l = some [v] := by
  match l with
  | some [x] => cases Option.some.inj first; rfl
  | none | some [] | some (_::_::_) => simp at len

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

private theorem one (j : Invocation) (v : Occurrence)
    (auth : admits env.files env.bundle j)
    (only : j.calls = some [v]) (id : v.id = 0xa9)
    (inputs : GuestChildren.extract j v address subject = some (1,⟨[],none⟩)) :
    run env 1 j [.child address subject []] = some ⟨[.node child []],[]⟩ ∧
    rounds j = some (CodeC10DeliveryCheck.verify profile j v child cursor).isSome := by
  have halt : child.calls = some [] := by
    obtain ⟨ys,ok,len⟩ := Option.map_eq_some_iff.mp completed
    rw [List.length_eq_zero_iff.mp len] at ok
    exact ok
  have dispatched := sent j v inputs
  simp [rounds,run,guard,auth,only,CodeC10ChildTree.walk,id,dispatched,halt,
    CodeC10ChildTree.consCall,replay,CodeC10DeliveryTree.visits,CodeC10DeliveryTree.walk]

theorem poolCall :
    run env 1 (router 7) [.child address subject []] = some ⟨[.node child []],[]⟩ ∧
    (router 7).calls = some [visit] ∧ rounds (router 7) = some true := by
  have only : (router 7).calls = some [visit] :=
    single _ _ (by decide +kernel) (Option.some_get _).symm
  have checked := one (router 7) visit (by decide +kernel) only (by decide +kernel)
    (by decide +kernel)
  exact ⟨checked.1,only,checked.2.trans (congrArg some delivered)⟩

theorem roundTrip : rounds (router 7) = some true := poolCall.2.2

theorem mismatch : rounds (router 8) = some false := by
  have only : (router 8).calls = some [wrong] :=
    single _ _ (by decide +kernel) (Option.some_get _).symm
  exact (one (router 8) wrong (by decide +kernel) only (by decide +kernel)
    (by decide +kernel)).2.trans (congrArg some substituted)

open CodeC10DeliveryOutput (tree Internal needles)

theorem exactScan (c : ResponseTokens.Codecs) (raw : NoritoChecksum.Bytes) :
    tree profile 369 c raw 1 [.node child []] =
      CodeC10ArgumentOutput.clear (needles profile 369 c (account 7)) raw := by
  have selected : CodeC10DeliverySchema.plan child.source.name = some [.account] := by decide +kernel
  simp only [tree,CodeC10DeliveryOutput.scan,selected,Option.any_some,result,
    Bool.and_true,List.flatMap_cons,List.flatMap_nil,List.append_nil]

-- Splitting an internal value across adjacent chunks does not let the
-- whole envelope pass. No assumption on the outer credential scan is needed.
theorem withheld (c : ResponseTokens.Codecs) (n : Nat) (left right : NoritoChecksum.Bytes) :
    tree profile 369 c (left ++ (account 7).take n ++ (account 7).drop n ++ right)
      1 [.node child []] = false := by
  rw [List.append_assoc left, List.take_append_drop]
  by_cases ok : tree profile 369 c (left ++ account 7 ++ right) 1 [.node child []]
  · obtain ⟨ks,xs,select,got,_,safe⟩ :=
      CodeC10DeliveryOutput.all ok (Internal.here (k := child))
    have chosen : CodeC10DeliverySchema.plan child.source.name = some [.account] := by decide +kernel
    cases Option.some.inj (chosen.symm.trans select)
    cases Option.some.inj (result.symm.trans got)
    have no := (CodeC10DeliveryOutput.binary safe List.mem_cons_self
      (bs := left ++ account 7 ++ right) ⟨[],by simp⟩).1
    exact (no ⟨left,right,by simp⟩).elim
  exact Bool.eq_false_iff.mpr ok

end GuestDelivery
