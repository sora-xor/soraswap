/- SPDX-License-Identifier: Apache-2.0 -/
import C10ReturnContext
import SoraSwap.CodeC10CallRestrictions

/-! Compiled router to pool account return, with synthetic VM bounds,
gas allowance, private ranges and account data. -/
namespace GuestReturns
open SoraSwap
open CodeC10ReturnTree (Trace Bill replay)
open CodeC10ReturnCheck (Snapshot check)
open CodeC10ReturnGas (Charges Grant)
open GuestDelivery (child cursor account)
open GuestChildren (env address)
open IdentifierSamples (profile)
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def run (s : Snapshot) :=
  replay profile env 1 router [.node child []] [.call cursor []] [.call s []]

def calculate (j k : CodeC10GuestCalls.Invocation) (v : CodeC10GuestHistory.Occurrence) (s : Snapshot) := do
  guard (s.gas.before ≤ 100000000)
  let price ← check profile v k cursor s
  let start ← CodeC10ReturnDispatch.check env j v k cursor s
  let body ← if s.gas.remaining ≤ start then some [] else none
  return [Bill.call (CodeC10ReturnGas.actual s.gas price) price body]

private theorem single (j k : CodeC10GuestCalls.Invocation) (v : CodeC10GuestHistory.Occurrence)
    (s : Snapshot) (gas : j.ctx.gas = 100000000) (only : j.calls = some [v])
    (service : v.id = 0xa9) (done : k.calls = some []) :
    replay profile env 1 j [.node k []] [.call cursor []] [.call s []] = calculate j k v s := by
  have step (n m : Nat) (f : List Bill → Option (List Bill)) :
      (if n ≤ m then some [] else none).bind f = if n ≤ m then f [] else none := by
    split <;> rfl
  simp [step,replay,gas,only,CodeC10DeliveryTree.visits,service,CodeC10ReturnTree.walk,done,
    calculate,guard]

theorem call (s : Snapshot) : run s = calculate router child visit s :=
  single router child visit s rfl called id halt

theorem completed : child.done.isSome := by decide +kernel

def packet := child.done.get completed

def summary : CodeC10Region.Store := ⟨⟨0x130040,0x130048⟩,
  fun i => (NoritoChecksum.little 8 0x120300)[i]?.getD 0 |>.toBitVec⟩

def point : CodeC10GuestHistory.Occurrence :=
  {visit with regs := fun i => if i = 14 then 0x6ffff0 else 1}

theorem source :
    packet.range.start = 0x130040 ∧ packet.range.stop = 0x130048 ∧
    (CodeC10WordMemory.load packet.byteAt 0).toNat = 0x120300 := by decide +kernel

theorem target :
    (visit.regs 14).toNat = 0x6ffff0 ∧ (visit.regs 15).toNat = 1 := by decide +kernel

theorem access (s : Snapshot) :
    CodeC10ReturnAccess.check s.source s.target cursor visit packet [account 7] =
    CodeC10ReturnAccess.check s.source s.target cursor point summary [account 7] := by
  have rg : packet.range = summary.range := by
    have eq (r : CodeC10Region.Region) (a : r.start = 0x130040)
        (b : r.stop = 0x130048) : r = summary.range := by
      cases r
      simp only at a b
      subst_vars
      rfl
    exact eq packet.range source.1 source.2.1
  simp only [CodeC10ReturnAccess.check,CodeC10ReturnAccess.slots,CodeC10ReturnAccess.writable,
    CodeC10ReturnAccess.result,CodeC10ReturnAccess.pointers,CodeC10ReturnAccess.envelope,
    rg,Nat.mul_zero,source.2.2,target.1,target.2]
  rfl

def reduced (s : Snapshot) : Option Charges := do
  guard (CodeC10ReturnAccess.check s.source s.target cursor point summary [account 7])
  guard (CodeC10ReturnGas.Valid s.gas)
  CodeC10ReturnGas.assess 59 s.gas.remaining [137]

theorem reduce (s : Snapshot) :
    check profile visit child cursor s = reduced s := by
  have ks : CodeC10DeliverySchema.plan child.source.name = some [.account] := by decide +kernel
  have done : child.done = some packet := (Option.some_get _).symm
  simp only [check,ks,done,bind,Option.bind_some,GuestDelivery.result,access]
  rfl

theorem threshold : run (snapshot 501) = some [.call 3880762 ⟨300,201⟩ []] ∧
    CodeC10ReturnGas.refund (snapshot 501).gas ⟨300,201⟩ = 0 := by
  have ok : reduced (snapshot 501) = some ⟨300,201⟩ := by decide +kernel
  rw [call,calculate,reduce,ok,funded]
  exact ⟨rfl,rfl⟩

theorem short : run (snapshot 500) = none ∧ run wrong = none := by
  have bad : reduced (snapshot 500) = none := by decide +kernel
  have other : reduced wrong = some ⟨300,201⟩ := by decide +kernel
  rw [call,call,calculate,calculate,reduce,reduce,bad,other,mismatched]
  exact ⟨rfl,rfl⟩

def mark (start : Nat) :=
  let s := snapshot 501
  {s with source := {s.source with labels := [⟨start,start+1⟩]}}

def tag (i : Nat) :=
  let s := snapshot 501
  {s with target := {s.target with tags := [i]}}

def write :=
  let s := snapshot 501
  {s with target := {s.target with labels := [⟨0x6ffff7,0x6ffff8⟩]}}

theorem boundaries :
    run (mark (0x120300+136)) = none ∧
    check profile visit child cursor (mark (0x120300+137)) = some ⟨300,201⟩ ∧
    run (mark 0x130047) = none ∧ run write = none ∧ run (tag 15) = none := by
  have spans :
      reduced (mark (0x120300+136)) = none ∧
      reduced (mark (0x120300+137)) = some ⟨300,201⟩ ∧
      reduced (mark 0x130047) = none ∧
      reduced write = none ∧ reduced (tag 15) = none := by decide +kernel
  obtain ⟨a,b,c,d,e⟩ := spans
  simp only [call,calculate,reduce,a,b,c,d,e]
  exact ⟨rfl,trivial,rfl,rfl,rfl⟩

open CodeC10DeliveryPacket (transfer collect)

def cross := transfer router {GuestChildren.visit with cut := 87}
theorem arrived : cross.isSome := by decide +kernel
def publication := cross.get arrived

theorem written :
    (CodeC10DeliveryWrite.check profile cursor publication [.account] [account 7]).isSome :=
  by decide +kernel

private theorem observed (v : CodeC10GuestHistory.Occurrence) (cut : v.cut = 87) :
    transfer router v = cross := by
  unfold cross transfer
  rw [cut]

private theorem compare (v : CodeC10GuestHistory.Occurrence) (cut : v.cut = 87)
    (b : CodeC10DeliveryPacket.Boundary) (got : cross = some b) :
    CodeC10DeliveryCheck.verify profile router v child cursor =
      CodeC10DeliveryWrite.check profile cursor b [.account] [account 7] := by
  have sel : CodeC10DeliverySchema.plan child.source.name = some [.account] := by decide +kernel
  simp only [CodeC10DeliveryCheck.verify,sel,Option.bind_eq_bind,Option.bind_some,GuestDelivery.result,
    observed v cut,got]

theorem delivered :
    (CodeC10DeliveryCheck.verify profile router visit child cursor).isSome := by
  rw [compare visit (by decide +kernel) publication (Option.some_get _).symm]
  exact written

private theorem replayed {j k : CodeC10GuestCalls.Invocation} {v : CodeC10GuestHistory.Occurrence}
    (only : j.calls = some [v]) (service : v.id = 0xa9) (done : k.calls = some [])
    (written : (CodeC10DeliveryCheck.verify profile j v k cursor).isSome) :
    CodeC10DeliveryTree.replay profile 1 j [.node k []] [.call cursor []] := by
  simp [CodeC10DeliveryTree.replay,only,CodeC10DeliveryTree.visits,service,
    CodeC10DeliveryTree.walk,written,done]

theorem accepted :
    CodeC10ReturnTree.Passed profile env router [.node child []] [.call cursor []]
      [.call (snapshot 501) []] [.call 3880762 ⟨300,201⟩ []] := by
  have tree := CodeC10ChildTree.complete childSchemas linkedChain spawned
  have back := CodeC10DeliveryTree.delivered deliverySchemas linkedChain tree
    (replayed called id halt delivered)
  exact CodeC10ReturnTree.accepted back threshold.1

open CodeC10ReturnAccess (Public)
open CodeC10CallInspect (span)
open CodeC10CallOwner (bindingSize)
open CodeC10ChildLaunch (site)
open CodeC10Region (inside)

theorem descriptors :
    (visit.regs 10).toNat = 0x120200 ∧ (visit.regs 11).toNat = 14058 ∧
    (site env.files env.table router visit).map (bindingSize router.image.file) = some 117 :=
  by decide +kernel

private theorem firstGrant {j k : CodeC10GuestCalls.Invocation} {v : CodeC10GuestHistory.Occurrence}
    {a : Snapshot} {bs : List Bill}
    (ok : calculate j k v a = some bs) :
    ∃ start, CodeC10ReturnDispatch.Funded env j v k cursor a start := by
  simp only [calculate,bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,price,checked,start,charge,_⟩ := ok
  simp only [check,bind,Option.bind_eq_some_iff] at checked
  obtain ⟨_,_,_,_,_,_,_,_,_,valid,_⟩ := checked
  simp [guard] at valid
  exact ⟨start,CodeC10ReturnDispatch.funded charge valid⟩

theorem ranges {a : Snapshot} {bs : List Bill} (ok : run a = some bs) :
    Public a.target.labels (span 0x120200 99) ∧
    Public a.target.labels (span 14058 117) := by
  rw [call] at ok
  obtain ⟨_,c,_,_,_,pos,_,_,visible,_⟩ := firstGrant ok
  obtain ⟨addr,slot,sz⟩ := descriptors
  rw [pos,Option.map_some,Option.some.injEq] at sz
  rw [← addr,← slot,← sz]
  exact ⟨visible.descriptors.address.1.2.2.2,visible.descriptors.binding.1.2.2.2⟩

private theorem denied (r : Option (List Bill)) (a : Snapshot)
    (approved : ∀ bs, r = some bs → Public a.target.labels (span 0x120200 99) ∧
      Public a.target.labels (span 14058 117)) (zone : CodeC10Region.Region) (i : Nat)
    (marked : zone ∈ a.target.labels) (privateByte : inside zone i)
    (hit : inside (span 0x120200 99) i ∨ inside (span 14058 117) i) :
    r = none := by
  cases h : r with
  | none => rfl
  | some bs =>
    have no : inside zone i = false :=
      hit.elim (fun x => (approved bs h).1 i x zone marked) (fun x => (approved bs h).2 i x zone marked)
    rw [privateByte] at no
    contradiction

theorem protectedByte (a : Snapshot) (zone : CodeC10Region.Region) (i : Nat)
    (marked : zone ∈ a.target.labels) (privateByte : inside zone i)
    (hit : inside (span 0x120200 99) i ∨ inside (span 14058 117) i) :
    run a = none :=
  denied (run a) a (fun _ h => ranges h) zone i marked privateByte hit

def privateAt (i : Nat) : Snapshot :=
  let s := snapshot 501
  {s with target := {s.target with labels := [⟨i,i+1⟩]}}

theorem ends :
    run (privateAt (0x120200+98)) = none ∧ run (privateAt (14058+116)) = none :=
  ⟨protectedByte (privateAt (0x120200+98)) ⟨0x120200+98,0x120200+99⟩ (0x120200+98)
      List.mem_cons_self (by decide) (by decide),
   protectedByte (privateAt (14058+116)) ⟨14058+116,14058+117⟩ (14058+116)
      List.mem_cons_self (by decide) (by decide)⟩

open CodeC10CallRestrictions (Policy)
open CodeC10CallPolicy (Extra)

def policy (i : Nat) : Extra := ⟨[⟨i,i+1⟩],[],[]⟩

def guarded (es : List Policy) :=
  CodeC10CallRestrictions.verify profile env 1 router [.node child []] [.call cursor []]
    [.call (snapshot 501) []] es

theorem rule (i : Nat) : guarded [.call (policy i) []] = run (privateAt i) := by
  have shape (i : Nat) : CodeC10CallPolicy.mark (snapshot 501) (policy i) = privateAt i := rfl
  have step (j k : CodeC10GuestCalls.Invocation) (s : Snapshot) (e : Extra) :
      CodeC10CallRestrictions.verify profile env 1 j [.node k []] [.call cursor []]
        [.call s []] [.call e []] =
      replay profile env 1 j [.node k []] [.call cursor []] [.call (CodeC10CallPolicy.mark s e) []] := by
    rfl
  exact (step router child _ _).trans (congrArg run (shape i))

theorem deniedByPolicy :
    guarded [.call (policy (0x120200+98)) []] = none ∧
    guarded [.call (policy (14058+116)) []] = none :=
  ⟨(rule (0x120200+98)).trans ends.1,(rule (14058+116)).trans ends.2⟩

theorem required (e : Extra) :
    guarded [] = none ∧ guarded [.call e [],.call e []] = none ∧
    guarded [.call e [.call e []]] = none :=
  by simp [guarded,CodeC10CallRestrictions.verify,CodeC10CallRestrictions.restrict]

theorem admittedByPolicy :
    guarded [.call (policy 0x120300) []] = some [.call 3880762 ⟨300,201⟩ []] := by
  have paid : CodeC10ReturnDispatch.check env router visit child cursor (privateAt 0x120300)
      = some 99960 := by decide +kernel
  have ok : reduced (privateAt 0x120300) = some ⟨300,201⟩ := by decide +kernel
  rw [rule,call,calculate,reduce,ok,paid]
  rfl

end GuestReturns
