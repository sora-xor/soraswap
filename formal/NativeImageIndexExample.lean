/- SPDX-License-Identifier: Apache-2.0 -/
import NativeImageIndex
import NativeFunding

/-!
Two identical modeled payments commit in separate calls. An account
event intervenes in the physical trace. This example checks the compact
record and positions without assuming a signature or a running host.
-/
namespace SoraSwap.NativeImageIndexExample
open NativeImageIndex (Leg Point Match Bijection)
open NativeFunding (payer vault transfer)
open NativeScaleExamples (m)
open PermitFunding (payment people)
open SignedFunding (unit allow root)
open NativeEffects (trace)
open NativeSlice (rows)
open NativePhysicalTrace (relevant)
open MultiSigner (Step Call)

set_option exponentiation.threshold 512
set_option maxRecDepth 8192

def entry : AssetAccess.Entry := ⟨root,true,.assetOps,.write .transfer⟩
def call : Call 2 := ⟨⟨entry,allow,[payment]⟩,none⟩
def xs : List (Step people 2) := [.invoke call,.invoke call]
def opening : Ledger.State 2 :=
  ⟨SignedFunding.start.policy,fun a => if a = 7 then 2 * unit else 0,
    fun a i => if a = 7 ∧ i = 0 then 2 * unit else 0⟩
def middle := Ledger.commit allow opening [payment]
def closing := Ledger.commit allow middle [payment]

def native : Iroha.Ledger :=
  {NativeFunding.initial with
    bal := fun k => if k = payer then some (2 * unit) else none
    supply := fun d => if d = payer.definition then 2 * unit else 0}
def account : Iroha.LedgerEvent := .account ⟨2⟩ true
def out : NativeCompact.Record :=
  ⟨[(entry,[⟨[],transfer,[]⟩]),(entry,[⟨[account],transfer,[]⟩])],
    NativeReadSet.take [transfer,account,transfer] native⟩

def first : Leg people 2 := ⟨[],call,[.invoke call],middle,[],payment,[]⟩
def second : Leg people 2 := ⟨[.invoke call],call,[],closing,[],payment,[]⟩
def left : Point := ⟨[],transfer,[account,transfer]⟩
def right : Point := ⟨[transfer,account],transfer,[]⟩

theorem compact : NativeCompact.inspect [⟨entry,.write 0 .transfer⟩] out = true := by
  decide +kernel

theorem committed :
    MultiSigner.ledger opening xs = closing ∧
    closing.balance 7 0 = 0 ∧ closing.balance 7 1 = 2 * unit ∧
    (Iroha.replay (trace (rows out.groups)) native).toOption.map
      (fun v => (v.amount payer,v.amount vault,v.account ⟨2⟩)) = some (0,2 * unit,true) := by
  exact ⟨rfl,rfl,rfl,by decide +kernel⟩

theorem one : Match opening xs m out first left :=
  ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩
theorem two : Match opening xs m out second right :=
  ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩

theorem positions :
    first.op = second.op ∧ left.event = right.event ∧ relevant account = false ∧
    left.rank = 0 ∧ right.rank = 1 ∧ left.prior.length = 0 ∧ right.prior.length = 2 ∧
    left.prior.length < right.prior.length :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,(one.before_iff two).mpr (.inl (by decide))⟩

theorem cannotSwap :
    ¬ Match opening xs m out first right ∧ ¬ Match opening xs m out second left := by
  have points : left ≠ right := fun eq =>
    (by decide : left.prior.length ≠ right.prior.length) (congrArg (fun a => a.prior.length) eq)
  have legs : first ≠ second := fun eq =>
    (by decide : first.front.length ≠ second.front.length) (congrArg (fun a => a.front.length) eq)
  exact ⟨fun mixed => points (one.point mixed),fun mixed => legs (one.leg mixed)⟩

private theorem sameLeg {i j : Leg people 2} (a : i.paid opening xs) (b : j.paid opening xs)
    (eq : i.rank opening = j.rank opening) : i = j := by
  obtain ⟨_,_,_,_,_,_,_⟩ :=
    PostedIndex.unique a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 eq
  cases i
  cases j
  congr

theorem bijection : Bijection opening xs m out := by
  refine ⟨?_,?_,fun _ _ _ => Match.point,fun _ _ _ => Match.leg,
    fun _ _ _ _ => Match.before_iff⟩
  · intro i paid
    have count : i.rank opening < 2 := by
      have size : (PostedLeg.log opening xs).length = 2 := rfl
      rw [PostedLeg.cut paid.1 paid.2.2 paid.2.1] at size
      simp only [List.length_append,List.length_cons,List.length_map] at size
      unfold Leg.rank
      omega
    rcases (show i.rank opening = 0 ∨ i.rank opening = 1 by omega) with eq|eq
    · rw [sameLeg paid one.paid eq]; exact ⟨left,one⟩
    · rw [sameLeg paid two.paid eq]; exact ⟨right,two⟩
  intro point live
  have count : point.rank < 2 := by
    have size : ((trace (rows out.groups)).filter relevant).length = 2 := rfl
    rw [live.1,List.filter_append,List.filter_cons,ite_eq_left live.2,List.length_append,
      List.length_cons] at size
    unfold Point.rank
    omega
  rcases (show point.rank = 0 ∨ point.rank = 1 by omega) with eq|eq
  · rw [Point.unique live one.live eq]; exact ⟨first,one⟩
  · rw [Point.unique live two.live eq]; exact ⟨second,two⟩

end SoraSwap.NativeImageIndexExample
