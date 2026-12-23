/- SPDX-License-Identifier: Apache-2.0 -/
import NativeSharedWallet
import NativeSharedExample

/-! A protected balance at the exact limit, including the actual handler trace. -/
namespace SoraSwap.NativeSharedWalletExample

open NativeSharedWallet (unique account screen review Guarded Physical)
open NativeSharedExample (budget)
open NativeIntent.Reserve (approval request resolver)
open NativeReview.Reserve (word)
open NativeOwnerPayment (users encoding protect history)
open NativeOwnerDelivery (delivery)
open NativeDisclosure (verifier)
open NativeDisclosureExample (receipt)
open NativeScaleExamples (m)
open NativeFunding (payer)
open NativeWallet (paid volume)
open NativeEffects (trace)
open NativeSlice (rows)
open NativePolicyExample (opening pay)
open SignedFunding (start root unit)
open PermitFunding (people)
open NativeDirectory.Reserve (window Settlement)
open AssetAccess (Entry)
open AssetPath (Rule)
open AssetIntent (Ticket)
open NativeContinuity (Window)
open NativeFinite (Defaults)
open NativeShared (reduce)
open MultiSigner (invocations)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}

def check (table : List Rule) (fs : List AssetBinding.Function) (e : Entry) (w : Window 2)
    (v : Ticket → SwapIntent.Venue 2) (h : Ticket → N3xIntent.Snapshot 2) (pad : Defaults) (q : Nat) :=
  review table fs true request.network resolver word w 369 encoding protect m v h pad (budget q) []
    (reduce (verifier people) users [approval] (receipt e))

theorem same (e : Entry) (w : Window 2)
    (v : Ticket → SwapIntent.Venue 2) (h : Ticket → N3xIntent.Snapshot 2) (pad : Defaults) (q : Nat) :
    check table fs e w v h pad q =
    NativeSharedExample.run table fs w v h pad q (receipt e) := by
  have read : (NativeFinite.reduce (verifier people) users [approval] (receipt e)).settings.verification =
      [(0,(budget q).key)] := rfl
  have guard : (reduce (verifier people) users [approval] (receipt e)).any
      (screen encoding protect m (budget q)) = true := by
    rw [reduce,ite_eq_left (NativeSharedExample.guard e).1,Option.any_some,screen,read]
    have binding : (account m (budget q)).account =
        NativeOwnerRules.owner encoding (budget q).key := NativeOwnerPayment.payer_id
    simp only [binding,decide_true,unique,List.all_cons,List.all_nil,protect,Bool.and_true]
    simp
  rw [check,review,ite_eq_left guard]
  rfl

def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out, NativeCompact.inspect table out = true ∧
    ∀ k v h, Settlement entries table fs e out k v h ∧
      ∀ v' h' pad,
        let f := check table fs e (window k v h) v' h' pad
        f unit = some out ∧ f (unit - 1) = none ∧
        Guarded start (history e delivery) (budget unit) ∧
        Physical m start (history e delivery) (budget unit) (trace (rows out.groups)) ∧
        volume (paid payer) (trace (rows out.groups)) = unit ∧
        (∀ pre post, trace (rows out.groups) = pre ++ post → volume (paid payer) pre ≤ unit)

theorem verified (prior : NativeSharedExample.Example entries table fs)
    (full : NativeSharedWallet.Checked table fs) : Example entries table fs := by
  obtain ⟨e,mem,name,out,inspected,each⟩ := prior
  refine ⟨e,mem,name,out,inspected,?_⟩
  intro k v h
  obtain ⟨settled,_,test⟩ := each k v h
  refine ⟨settled,?_⟩
  intro v' h' pad
  have yes : check table fs e (window k v h) v' h' pad unit = some out :=
    (same ..).trans (test v' h' pad).1
  refine ⟨yes,(same ..).trans (test v' h' pad).2.1,?_⟩
  obtain ⟨host,_,z,exec,_⟩ := settled
  have invs : invocations (history e delivery) = invocations (PermitFunding.history e) :=
    Eq.trans (b := [(PermitFunding.request e).inv]) rfl rfl
  have report := full request.network users resolver word (window k v h) [approval] start
    (history e delivery) 369 encoding protect m opening [pay] NativePolicyExample.rows z out
    v' h' pad (budget unit) [] (fun _ => rfl) NativeFunding.matches_initial NativeFunding.safe
    (by rw [invs]; exact NativeFunding.budget _) exec
  dsimp only at report
  rw [host] at report
  obtain ⟨_,_,_,balance,paidAt⟩ := report yes
  refine ⟨balance,paidAt,paidAt.exactPaid.trans ?_,?_⟩
  · rfl
  · intro pre post split
    have le := paidAt.initial pre post split
    rw [NativeSharedExample.single] at le
    exact le

end SoraSwap.NativeSharedWalletExample
