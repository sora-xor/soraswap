/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Routing

/-!
Separate the native authorization for a non-owner debit from a stricter
policy requiring the subject to hold a token for the precise debited key.
Transfers check a resolved source. Burns check the submitted source. The
two keys coincide along successful global C10 routes. Token membership
alone neither records its grantor nor proves consent to a particular call.
-/
namespace SoraSwap.NativeC10Delegation
open Iroha (AccountId AssetKey LedgerEvent Perm)
open Iroha.Isi.Asset
open Iroha.Isi.Asset.Numeric (tokenKey sourceAuthority supplyAuthority)
open NativeProgram (Call Store Step)
open NativeDirect (Row)
open NativeWallet (paid)
open NativeC10Routing (rules dispatch usable)

def token (k : AssetKey) : LedgerEvent → Option Perm
  | .move src _ _ => if k = src then some ⟨"CanTransferAsset",tokenKey k⟩ else none
  | .burn src _ => if k = src then some ⟨"CanBurnAsset",tokenKey k⟩ else none
  | _ => none

def Exact (w : Store) (actor : AccountId) (k : AssetKey) (event : LedgerEvent) : Bool :=
  (token k event).any (w.numeric.authz.holds actor)

variable {w v : Store} {c : Call} {r : Row} {actor : AccountId}
  {k request : AssetKey} {event : LedgerEvent}

theorem exact_iff : Exact w actor k event = true ↔
    ∃ p, token k event = some p ∧
      (p ∈ w.numeric.authz.direct actor ∨
       ∃ role ∈ w.numeric.authz.roles actor, ∃ ps,
         w.numeric.authz.rolePerms role = some ps ∧ p ∈ ps) := by
  simp only [Exact,Option.any_eq_true,Iroha.Authz.holds,Bool.or_eq_true,List.contains_iff_mem,
    List.any_eq_true]
  refine exists_congr fun p => and_congr_right fun _ => or_congr_right ?_
  refine exists_congr fun role => and_congr_right fun _ => ?_
  cases w.numeric.authz.rolePerms role <;> simp

def Alternative (w : Store) (actor : AccountId) (k : AssetKey) : LedgerEvent → Prop
  | .move .. =>
    w.numeric.authz.holds actor ⟨"CanTransferAssetWithDefinition",[k.definition.id]⟩ = true
  | .burn .. =>
    w.numeric.fam.maintenance.controls.genesis = true ∨
    w.numeric.fam.maintenance.controls.owner k.definition = some actor ∨
    w.numeric.authz.holds actor ⟨"CanBurnAssetWithDefinition",[k.definition.id]⟩ = true
  | _ => False

def submitted : Call → Option AssetKey
  | .transfer _ src .. | .burn _ src _ => some src
  | _ => none

/-- Keep the checked key separate until the routing policy fixes its scope. -/
def Basis (w : Store) (actor : AccountId) (k request : AssetKey) : LedgerEvent → Prop
  | .move src dst q => k = src ∧ 0 < q ∧
    ∃ checked, Routing.resolve w.numeric.fam.routing w.numeric.ledger request = .ok checked ∧
      checked.account = k.account ∧ checked.definition = k.definition ∧
      (Native.FixedScope w.numeric.fam.routing request → checked = k) ∧
      sourceAuthority w.numeric actor checked = true ∧
      (w.numeric.authz.holds actor ⟨"CanTransferAsset",tokenKey checked⟩ = true ∨
        Alternative w actor k (.move src dst q))
  | .burn src q => k = src ∧ 0 < q ∧
    Routing.resolve w.numeric.fam.routing w.numeric.ledger request = .ok k ∧
    supplyAuthority w.numeric actor request false = true ∧
    (w.numeric.authz.holds actor ⟨"CanBurnAsset",tokenKey request⟩ = true ∨
      Alternative w actor k (.burn src q))
  | _ => False

def Delegated (w : Store) (actor : AccountId) (k : AssetKey) (event : LedgerEvent) : Prop :=
  actor ≠ k.account ∧ ∃ request, Basis w actor k request event

theorem byStep (step : Step w c r v) (charge : 0 < paid k r.segment.operation)
    (diff : r.actor ≠ k.account) :
    ∃ request, submitted c = some request ∧ Basis w r.actor k request r.segment.operation := by
  have h := step.binds
  rw [step.actor] at diff ⊢
  cases c <;> cases op : r.segment.operation <;> rw [op] at h charge <;>
    simp only [NativeProgram.Binds] at h <;> try contradiction
  all_goals try simp [paid] at charge
  case transfer.move a req t q src dst amount =>
    obtain ⟨rfl,_,_,grant,_⟩ := h
    split at charge
    case isFalse => contradiction
    rename_i same
    subst src
    have rights := (Native.Principal.privilege grant).resolve_left diff
    obtain ⟨p,route,acc,defn,either⟩ := rights
    obtain ⟨_,_,_,checked,found,allowed,stable⟩ := grant
    have same : checked = p := Except.ok.inj (found.symm.trans route)
    subst checked
    exact ⟨req,rfl,rfl,charge,p,route,acc,defn,stable,allowed,either⟩
  case burn.burn a req q src amount =>
    obtain ⟨rfl,route,allowed⟩ := h
    split at charge
    case isFalse => contradiction
    rename_i same
    subst src
    obtain ⟨acc,defn⟩ := Routing.resolve_preserves_identity route
    have grant : Native.Principal.Authorized k ⟨w.numeric,a,req,q,true⟩ :=
      ⟨Nat.ne_of_gt charge,acc.symm,defn.symm,route,allowed⟩
    refine ⟨req,rfl,rfl,charge,route,allowed,?_⟩
    rcases (Native.Principal.privilege grant).resolve_left diff with gen | own | held | broad
    · exact .inr (.inl gen)
    · exact .inr (.inr (.inl own))
    · exact .inl held
    · exact .inr (.inr (.inr broad))

theorem delegated (step : Step w c r v) (charge : 0 < paid k r.segment.operation)
    (diff : r.actor ≠ k.account) : Delegated w r.actor k r.segment.operation := by
  obtain ⟨req,_,basis⟩ := byStep step charge diff
  exact ⟨diff,req,basis⟩

theorem resolved (route : Routing.resolve w.numeric.fam.routing w.numeric.ledger request = .ok k)
    (global : rules w k.definition = false) : k = request := by
  by_cases implicitKey : request.scope = .global
  · rw [(Routing.resolve_preserves_identity route).2] at global
    rcases request with ⟨a,d,s⟩
    change s = .global at implicitKey
    subst s
    exact Native.Launchpad.globalKey global route
  · exact Native.explicit_scope route implicitKey

theorem required (h : Delegated w actor k event) (global : rules w k.definition = false) :
    Exact w actor k event = true ∨ Alternative w actor k event := by
  obtain ⟨_,req,basis⟩ := h
  cases event <;> simp only [Basis] at basis <;> try contradiction
  case move =>
    obtain ⟨rfl,_,checked,route,_,defn,stable,_,rights⟩ := basis
    have same : checked = k := stable (.inr (.inl (by
      rw [← (Routing.resolve_preserves_identity route).2,defn]
      exact global)))
    subst checked
    simpa only [Exact,token,ite_true,Option.any_some] using rights
  case burn =>
    obtain ⟨rfl,_,route,_,rights⟩ := basis
    rw [← resolved route global] at rights
    simpa only [Exact,token,ite_true,Option.any_some] using rights

/-- Exact direct and role grants suffice for the corresponding native
authority check for a live actor. Other handler conditions remain separate. -/
theorem transfer {dst q} (live : w.numeric.ledger.account actor = true)
    (h : Exact w actor k (.move k dst q) = true) :
    sourceAuthority w.numeric actor k = true := by
  obtain ⟨p,eq,held⟩ := exact_iff.mp h
  simp [token] at eq
  subst p
  rcases held with mem | ⟨role,inside,ps,lookup,mem⟩
  · simp [sourceAuthority,live,mem]
  · simp only [sourceAuthority,Bool.or_eq_true,List.any_eq_true]
    refine .inr ⟨role,inside,?_⟩
    simp [lookup,mem]

theorem burn {q} (live : w.numeric.ledger.account actor = true)
    (h : Exact w actor k (.burn k q) = true) :
    supplyAuthority w.numeric actor k false = true := by
  simp only [Exact,token,ite_true,Option.any_some] at h
  simp [supplyAuthority,h,live]

variable {n : Nat} {m : NativeScale.Layout n} {domains : NativeC10Routing.Domains}
  {e : CodeC10HostQueue.Effect n}

theorem routed (hit : dispatch m domains e = some c)
    (active : usable m (rules w) e.instruction) (step : Step w c r v)
    (charge : 0 < paid k r.segment.operation) :
    k.scope = .global ∧ rules w k.definition = false ∧ submitted c = some k := by
  have same := NativeC10Routing.principal hit active step
  rcases e with ⟨origin,instr⟩
  cases instr with
  | register | mint =>
    rw [← Option.some.inj same] at charge
    contradiction
  | move a i j q scope =>
    cases scope <;> cases hit
    rw [← Option.some.inj same] at charge
    simp only [paid] at charge
    split at charge
    · subst k
      exact ⟨rfl,by rw [NativeC10Routing.keyEq]; exact active,rfl⟩
    · contradiction
  | burn a i q =>
    cases hit
    rw [← Option.some.inj same] at charge
    simp only [paid] at charge
    split at charge
    · subst k
      exact ⟨rfl,by rw [NativeC10Routing.keyEq]; exact active,rfl⟩
    · contradiction
  | define | remove | other => contradiction

theorem dispatched (hit : dispatch m domains e = some c)
    (active : usable m (rules w) e.instruction) (step : Step w c r v)
    (charge : 0 < paid k r.segment.operation) (diff : r.actor ≠ k.account) :
    k.scope = .global ∧ submitted c = some k ∧ Basis w r.actor k k r.segment.operation ∧
      (Exact w r.actor k r.segment.operation = true ∨ Alternative w r.actor k r.segment.operation) := by
  obtain ⟨scope,global,actual⟩ := routed hit active step charge
  obtain ⟨req,id,basis⟩ := byStep step charge diff
  cases Option.some.inj (actual.symm.trans id)
  exact ⟨scope,actual,basis,required (delegated step charge diff) global⟩

end SoraSwap.NativeC10Delegation
