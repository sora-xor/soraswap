/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Host
import NativePolicy

/-!
Pass the retained subject and instruction directly to the typed handler
program. The resolver interprets the domain pointer's public name.
Routing depends on each live handler world, and registration installs
global routing before subsequent calls to the same definition.
-/
namespace SoraSwap.NativeC10Routing
open Iroha (AccountId AssetDefId LedgerEvent)
open Iroha.Isi.Asset
open Iroha.Isi.Asset.Numeric
open Iroha.Isi.Registry
open CodeC10HostQueue (Instruction Effect)
open NativeC10Host (key event)
open NativeScale (Layout)
open NativeDirect (Row)
open NativeProgram (Call Store Step perform)
open Native.AdmissionFrame (settle_routing observe_routing apply_routing)

abbrev Domains := String → Option LifecycleDefinition.Domain

variable {n : Nat}
def actor (e : Effect n) : AccountId := ⟨e.origin.authority⟩

def registration (d : AssetDefId) (home : LifecycleDefinition.Domain) :
    LifecycleDefinition.Input :=
  ⟨d,"SALE",none,none,⟨some 28⟩,1,none,[],false,some home⟩

def dispatch (m : Layout n) (domains : Domains) (e : Effect n) : Option Call :=
  match e.instruction with
  | .register a home => (domains home).map fun dom =>
      .register (actor e) (registration (m.id a) dom) none
  | .mint a i q => some (.mint (actor e) (key m a i) q)
  | .burn a i q => some (.burn (actor e) (key m a i) q)
  | .move a i j q .global => some (.transfer (actor e) (key m a i) (m.key a j).account q)
  | _ => none

abbrev Policy := AssetDefId → Bool

def rules (w : Store) : Policy := w.numeric.fam.routing.restricted

def usable (m : Layout n) (policy : Policy) : Instruction n → Prop
  | .register .. => True
  | .mint a .. | .burn a .. | .move a _ _ _ .global => policy (m.id a) = false
  | _ => False

def update (m : Layout n) (policy : Policy) : Instruction n → Policy
  | .register a _ => Iroha.Isi.Asset.replace policy (m.id a) false
  | _ => policy

variable {m : Layout n} {domains : Domains} {e : Effect n} {c : Call}
  {w u v : Store} {row : Row}

theorem transfer {a s t q first last}
    (h : (Transfer.exec a s t q).run first = .ok ((),last)) :
    last.fam.routing = first.fam.routing := by
  obtain ⟨_,_,_,_,_,prep,_,body⟩ := (Transfer.ok ..).mp h
  obtain ⟨_,_,_,_,_,receive,_,src,dst,_⟩ := prep
  obtain ⟨_,_,_,_,_,_,ok,rfl⟩ := body
  exact (apply_routing ok).trans ((settle_routing dst).trans
    ((settle_routing src).trans (Native.admission_routing receive)))

theorem burn {a k q first last}
    (h : (Burn.exec a k q).run first = .ok ((),last)) :
    last.fam.routing = first.fam.routing := by
  obtain ⟨_,_,_,_,_,_,_,_,_,settle,_,_,seen⟩ := (Burn.ok ..).mp h
  have eq := settle_routing settle
  exact (observe_routing seen).trans eq

theorem numeric {x : Except Iroha.Err (Unit × W)}
    (h : NativeProgram.numericResult w x = .ok u) :
    ∃ y, x = .ok ((),y) ∧ u = {w with numeric := y} := by
  cases x with
  | error => contradiction
  | ok pair =>
    obtain ⟨⟨⟩,y⟩ := pair
    cases h
    exact ⟨y,rfl,rfl⟩

theorem unchanged (h : perform w c = .ok u) :
    rules u = match c with
      | .register _ i _ => replace (rules w) i.id i.partitioned
      | _ => rules w := by
  cases c with
  | transfer =>
    obtain ⟨_,ok,rfl⟩ := numeric h
    exact congrArg Routing.State.restricted (transfer ok)
  | burn =>
    obtain ⟨_,ok,rfl⟩ := numeric h
    exact congrArg Routing.State.restricted (burn ok)
  | mint =>
    obtain ⟨_,ok,rfl⟩ := numeric h
    exact congrArg Routing.State.restricted (Native.Launchpad.mint_routing ok)
  | register a i space =>
    simp only [perform] at h
    cases spec : NativeRegistration.readSpec (NativeRegistration.specWord i.spec) <;>
      cases raw : NativeRegistration.readMint i.mintability <;>
      rw [spec,raw] at h <;> try contradiction
    cases run : (LifecycleDefinition.register a i space).run w.view with
    | error err => rw [run] at h; contradiction
    | ok pair =>
      obtain ⟨⟨⟩,out⟩ := pair
      rw [run] at h
      cases h
      rfl

theorem properties (hit : dispatch m domains e = some c) :
    c.actor = actor e ∧ c.standard = true ∧
    (∀ {w u}, perform w c = .ok u → rules u = update m (rules w) e.instruction) := by
  rcases e with ⟨origin,instr⟩
  cases instr with
  | register a home =>
    simp only [dispatch,Option.map_eq_some_iff] at hit
    obtain ⟨dom,_,rfl⟩ := hit
    refine ⟨rfl,?_,fun h => unchanged h⟩
    change decide (NativeRegistration.readMint 1 = some .once) = true
    decide +kernel
  | move a i j q scope =>
    cases scope <;> cases hit
    exact ⟨rfl,rfl,fun h => unchanged h⟩
  | mint | burn => cases hit; exact ⟨rfl,rfl,fun h => unchanged h⟩
  | define | remove | other => contradiction

theorem keyEq (m : Layout n) (a : Ledger.Asset) (i : Fin n) :
    key m a i = ⟨(m.key a i).account,m.id a,.global⟩ := by simp [key,m.definition]

/-- Both endpoints come from the plan that executed. Account identity
alone would allow a different scope with the same owner. -/
theorem payment {a src dst d q}
    (ok : Step w (.transfer a ⟨src,d,.global⟩ dst q) row u)
    (global : rules w d = false) :
    row.segment.operation = .move ⟨src,d,.global⟩ ⟨dst,d,.global⟩ q := by
  have b := ok.binds
  cases op : row.segment.operation <;> rw [op] at b <;> try contradiction
  obtain ⟨rfl,_,_,_,routed⟩ := b
  obtain ⟨rfl,rfl⟩ := routed rfl global
  rfl

theorem principal (hit : dispatch m domains e = some c)
    (active : usable m (rules w) e.instruction) (ok : Step w c row u) :
    event m e.instruction = some row.segment.operation := by
  rcases e with ⟨origin,instr⟩
  cases instr with
  | register a home =>
    simp only [dispatch,Option.map_eq_some_iff] at hit
    obtain ⟨dom,_,rfl⟩ := hit
    have b := ok.binds
    cases op : row.segment.operation <;> rw [op] at b <;> try contradiction
    obtain ⟨rfl,rfl,_⟩ := b
    rfl
  | move a i j q scope =>
    cases scope <;> cases hit
    simp only [keyEq] at ok
    exact by rw [event,keyEq,keyEq,payment ok active]
  | mint a i q =>
    cases hit
    have b := ok.binds
    rw [keyEq] at b
    cases op : row.segment.operation <;> rw [op] at b <;> try contradiction
    obtain ⟨rfl,route,_⟩ := b
    rw [event,keyEq,Native.Launchpad.globalKey active route]
  | burn a i q =>
    cases hit
    have b := ok.binds
    rw [keyEq] at b
    cases op : row.segment.operation <;> rw [op] at b <;> try contradiction
    obtain ⟨rfl,route,_⟩ := b
    rw [event,keyEq,Native.Launchpad.globalKey active route]
  | define | remove | other => contradiction

end SoraSwap.NativeC10Routing
