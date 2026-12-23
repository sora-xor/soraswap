/- SPDX-License-Identifier: Apache-2.0 -/
import NativeEffectCheck

/-!
An execution records the actor passed to the handler, distinct from
the balance key and any signer inferred from an application permit.
-/
namespace SoraSwap.NativeActors

open Iroha Iroha.Isi.Asset Iroha.Isi.Asset.Numeric
open Iroha.Isi.Registry.LifecycleDefinition (ordinary direct)
open NativeHandlerSegments (Grant Posting)
open NativeEffects (Segment)
open Native.Principal (Charge Authorized Privileged privilege)
variable {l v : Ledger} {a : AccountId} {r : Segment} {k : AssetKey}

/-- Keep the concrete actor, request and principal together. In particular
    the checked transfer can have a different scope from the requested key.
    The handler's entry world determines the permissions and routing. -/
inductive Executed : Ledger → AccountId → Segment → Ledger → Prop
  | send {a s t q w u r src dst}
      (ok : (Transfer.exec a s t q).run w = .ok ((),u))
      (posting : Posting (Transfer.exec a s t q) w u r)
      (actual : (Transfer.exec a s t q).trace w = r.trace)
      (main : r.operation = .move src dst q)
      (auth : Authorized src ⟨w,a,s,q,false⟩) :
      Executed w.ledger a r u.ledger
  | mint {a k q w u r dst}
      (ok : (Mint.exec a k q).run w = .ok ((),u))
      (posting : Posting (Mint.exec a k q) w u r)
      (actual : (Mint.exec a k q).trace w = r.trace)
      (main : r.operation = .mint dst q) :
      Executed w.ledger a r u.ledger
  | burn {a k q w u r src}
      (ok : (Burn.exec a k q).run w = .ok ((),u))
      (posting : Posting (Burn.exec a k q) w u r)
      (actual : (Burn.exec a k q).trace w = r.trace)
      (main : r.operation = .burn src q)
      (route : Routing.resolve w.fam.routing w.ledger k = .ok src)
      (auth : supplyAuthority w a k false = true) :
      Executed w.ledger a r u.ledger
  | register {a i w u r}
      (ok : (ordinary a i).run w = .ok ((),u))
      (posting : Posting (ordinary a i) w u r)
      (actual : (ordinary a i).trace w = r.trace)
      (main : r.operation = .define i.id i.spec) :
      Executed w.ledger a r u.ledger
  | registerSpace {a i id w u r}
      (ok : (direct a i id).run w = .ok ((),u))
      (posting : Posting (direct a i id) w u r)
      (actual : (direct a i id).trace w = r.trace)
      (main : r.operation = .define i.id i.spec) :
      Executed w.ledger a r u.ledger

theorem Executed.grant (h : Executed l a r v) : Grant l r v := by
  cases h with
  | send ok post actual => exact .issued (.send ..) ok post actual
  | mint ok post actual => exact .issued (.mint ..) ok post actual
  | burn ok post actual => exact .issued (.burn ..) ok post actual
  | register ok post actual => exact .issued (.register ..) ok post actual
  | registerSpace ok post actual => exact .issued (.registerSpace ..) ok post actual

/-- A grant retains an actor, but equality of ledger events alone need
    not determine which authorized account executed a movement. -/
theorem identify (h : Grant l r v) : ∃ a, Executed l a r v := by
  cases h with
  | issued _ ok post actual =>
    have witness := post
    cases post with
    | send _ _ _ _ _ _ _ _ _ _ _ _ _ grant => exact ⟨_,.send ok witness actual rfl grant⟩
    | mint => exact ⟨_,.mint ok witness actual rfl⟩
    | burn grant route _ => exact ⟨_,.burn ok witness actual rfl route grant⟩
    | register => exact ⟨_,.register ok witness actual rfl⟩
    | registerSpace => exact ⟨_,.registerSpace ok witness actual rfl⟩

/-- Includes gross payments to the same key. The privilege alternatives
    concern the handler's actual actor at entry, even for delegated use. -/
theorem authorized (h : Executed l a r v) (paid : 0 < NativeWallet.paid k r.operation) :
    ∃ c : Charge, c.actor = a ∧ c.entry.ledger = l ∧ c.amount = NativeWallet.paid k r.operation ∧
      Authorized k c ∧ Privileged k c := by
  cases h with
  | send _ _ _ main auth =>
    rw [main] at paid ⊢
    simp only [NativeWallet.paid] at paid ⊢
    split at paid
    · rename_i same
      subst k
      exact ⟨_,rfl,rfl,by simp,auth,privilege auth⟩
    · contradiction
  | @burn a key q w u r src _ _ _ main route grant =>
    rw [main] at paid ⊢
    simp only [NativeWallet.paid] at paid ⊢
    split at paid
    · rename_i same
      subst k
      obtain ⟨acc,defn⟩ := Routing.resolve_preserves_identity route
      have auth : Authorized src ⟨w,a,key,q,true⟩ :=
        ⟨Nat.ne_of_gt paid,acc.symm,defn.symm,route,grant⟩
      exact ⟨_,rfl,rfl,by simp,auth,privilege auth⟩
    · contradiction
  | mint _ _ _ main | register _ _ _ main | registerSpace _ _ _ main =>
    simp [main,NativeWallet.paid] at paid

/-- Use the actual transfer program's own projection. An actor is an
    input to the program and is preserved in this construction. -/
theorem movement {a s t q w u} (ok : (Transfer.exec a s t q).run w = .ok ((),u)) :
    ∃ row, Executed w.ledger a row u.ledger ∧ (Transfer.exec a s t q).trace w = row.trace ∧
      Posting (Transfer.exec a s t q) w u row ∧
      ∃ src dst, row.operation = .move src dst q ∧ dst.account = t ∧
        dst.definition = s.definition ∧ Authorized src ⟨w,a,s,q,false⟩ ∧
        (s.scope = .global → w.fam.routing.restricted s.definition = false →
          src = s ∧ dst = ⟨t,s.definition,.global⟩) := by
  obtain ⟨_,plan,prepared,call,owner,prep,hash,wrapped⟩ := (Transfer.ok ..).mp ok
  obtain ⟨flushed,held,occ,z,flush,reserve,body,out⟩ := wrapped
  obtain ⟨r,n,x,y,noted,src,dst,pay,persist⟩ := applyPlan_window body
  obtain ⟨payer,asset,recipient,definition,amount,_,stable⟩ := Native.prepared_ids prep
  obtain ⟨checked,route,auth⟩ := Transfer.authority _ _ _ _ _ _ ok
  have grant : Authorized plan.source ⟨w,a,s,q,false⟩ :=
    ⟨Transfer.positive ok,payer.symm,asset.symm,checked,route,auth,
      fun fixed => (stable _ fixed route).symm⟩
  have reserved : ReservedFor a call plan prepared
      {prepared with fam := {prepared.fam with
        maintenance := {prepared.fam.maintenance with transcripts := []}, transcript := held}} :=
    ⟨flushed,held,occ,flush,reserve,rfl⟩
  have actual := NativeHandlerSegments.trace_transfer owner prep hash reserved body noted src dst pay amount
  have post := Posting.send (u := u) prep hash reserved body noted src dst pay persist (by rw [out])
    amount recipient definition grant
  refine ⟨_,.send ok post actual rfl grant,actual,post,_,_,rfl,recipient,definition,grant,?_⟩
  rcases s with ⟨f,d,scope⟩
  intro eq policy
  change scope = .global at eq
  subst scope
  obtain ⟨src,dst,_⟩ := Native.Launchpad.plan_keys policy prep
  exact ⟨src,dst⟩

theorem transfer {a s t q w u} (ok : (Transfer.exec a s t q).run w = .ok ((),u)) :
    ∃ row, Executed w.ledger a row u.ledger ∧ (Transfer.exec a s t q).trace w = row.trace := by
  obtain ⟨row,issued,actual,_⟩ := movement ok
  exact ⟨row,issued,actual⟩

theorem send {a s t q w u e} (ok : (Transfer.exec a s t q).run w = .ok ((),u))
    (_posting : Posting (Transfer.exec a s t q) w u ⟨[],e,[]⟩)
    (events : (Transfer.exec a s t q).trace w = [e]) : Executed w.ledger a ⟨[],e,[]⟩ u.ledger := by
  obtain ⟨⟨pre,op,post⟩,run,actual⟩ := transfer ok
  have same := actual.symm.trans events
  simp [Segment.trace, List.append_eq_singleton_iff] at same
  obtain ⟨rfl,rfl,rfl⟩ := same
  exact run

end SoraSwap.NativeActors

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeActors.Executed.grant, `SoraSwap.NativeActors.identify,
      `SoraSwap.NativeActors.authorized, `SoraSwap.NativeActors.transfer, `SoraSwap.NativeActors.send] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked actual native handler actor, positive charge, routing and privilege"
