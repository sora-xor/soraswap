/- SPDX-License-Identifier: Apache-2.0 -/
import NativeDirect
import NativeMintFrame
import NativeRegistration

/-!
Run successive handlers on the preceding result, carrying the numeric
family, authorization state, shared ledger and registry state. Registration
is the one point where two typed Iroha families meet. The adapter below
is a model of that handoff. World construction from Rust is external.
-/
namespace SoraSwap.NativeProgram

open Iroha (AccountId AssetDefId AssetKey LedgerEvent Err World)
open Iroha.Isi.Asset
open Iroha.Isi.Asset.Numeric (W Mintability remaining)
open Iroha.Isi.Asset.Numeric.MintCache (Coherent)
open Iroha.Isi.Registry
open NativeDirect (Row History segments)
open NativeEffects (Segment trace principal)
open NativeRegistration (readSpec specWord readMint)

structure Store where
  numeric : W
  registry : LifecycleDefinition.State

def Store.view (w : Store) : World LifecycleDefinition.State :=
  ⟨w.numeric.ledger,w.numeric.authz,w.registry⟩

def Store.left (w : Store) (d : AssetDefId) := remaining (w.numeric.fam.mintability d)

def Store.consistent (w : Store) := Coherent w.numeric.fam

inductive Call where
  | transfer (actor : AccountId) (src : AssetKey) (dst : AccountId) (quantity : Nat)
  | mint (actor : AccountId) (key : AssetKey) (quantity : Nat)
  | burn (actor : AccountId) (key : AssetKey) (quantity : Nat)
  | register (actor : AccountId) (input : LifecycleDefinition.Input) (space : Option Nat)

def Call.actor : Call → AccountId
  | .transfer a .. | .mint a .. | .burn a .. | .register a .. => a

/-- Only Once is the SoraSwap registration action. Limited(1) is a
    different encoded grant even though its initial count is also one. -/
def Call.standard : Call → Bool
  | .register _ i _ => decide (readMint i.mintability = some .once)
  | _ => true

def Call.grant : Call → Option Mintability
  | .register _ i _ => readMint i.mintability
  | _ => none

def Call.capacity (c : Call) : Option Nat := c.grant.bind remaining

/-- Preserve all previous numeric tables except the new definition's
    policy, control owner, routing and initial privacy mode. Refresh the
    policy cache by the same coherent store used during minting. -/
def install (w : Store) (registered : World LifecycleDefinition.State)
    (a : AccountId) (i : LifecycleDefinition.Input) (p : Mintability) : Store :=
  let old := w.numeric.fam
  let policy := Numeric.MintCache.store old i.id p
  let controls := {old.maintenance.controls with
    owner := replace old.maintenance.controls.owner i.id (some a)}
  let r := old.routing
  let routing := {r with
    restricted := replace r.restricted i.id i.partitioned
    domainHome := replace r.domainHome i.id i.domain
    directHome := replace r.directHome i.id
      ((registered.fam.homes i.id).map fun x => (x.1, ⟨x.2⟩))
    liveIncarnation := replace r.liveIncarnation i.id (registered.fam.incarnations i.id)}
  let family := {policy with
    maintenance := {old.maintenance with controls := controls}
    routing := routing
    privacy := replace old.privacy i.id ⟨.transparent,none⟩}
  ⟨⟨registered.ledger,registered.authz,family⟩,registered.fam⟩

def numericResult (w : Store) : Except Err (Unit × W) → Except Err Store
  | .error e => .error e
  | .ok (_,u) => .ok {w with numeric := u}

def perform (w : Store) : Call → Except Err Store
  | .transfer a s t q => numericResult w ((Numeric.Transfer.exec a s t q).run w.numeric)
  | .mint a k q => numericResult w ((Numeric.Mint.exec a k q).run w.numeric)
  | .burn a k q => numericResult w ((Numeric.Burn.exec a k q).run w.numeric)
  | .register a i space =>
    match readSpec (specWord i.spec), readMint i.mintability with
    | some _, some policy =>
      match (LifecycleDefinition.register a i space).run w.view with
      | .error e => .error e
      | .ok (_,v) => .ok (install w v a i policy)
    | _, _ => .error .malformed

def writes (w : Store) : Call → List LedgerEvent
  | .transfer a s t q => (Numeric.Transfer.exec a s t q).trace w.numeric
  | .mint a k q => (Numeric.Mint.exec a k q).trace w.numeric
  | .burn a k q => (Numeric.Burn.exec a k q).trace w.numeric
  | .register a i space => (LifecycleDefinition.register a i space).trace w.view

/-- The live definition changes only on registration and successful mint. -/
def Evolves (d : AssetDefId) (grant : Option Mintability)
    (before after : Mintability) : LedgerEvent → Prop
  | .define id _ => if id = d then some after = grant else after = before
  | .mint dst _ => if dst.definition = d then Numeric.consume before = .ok after else after = before
  | _ => after = before

/-- Establish authority on the actual entry world, including all preceding
    numeric state and the current authorization tables. -/
def Binds (w : Store) : Call → LedgerEvent → Prop
  | .transfer a s t q, .move src dst amount =>
    q = amount ∧ dst.account = t ∧ dst.definition = s.definition ∧
      Native.Principal.Authorized src ⟨w.numeric,a,s,q,false⟩ ∧
      (s.scope = .global → w.numeric.fam.routing.restricted s.definition = false →
        src = s ∧ dst = ⟨t,s.definition,.global⟩)
  | .mint a k q, .mint dst amount =>
    q = amount ∧ Routing.resolve w.numeric.fam.routing w.numeric.ledger k = .ok dst ∧
      Numeric.supplyAuthority w.numeric a k true = true
  | .burn a k q, .burn src amount =>
    q = amount ∧ Routing.resolve w.numeric.fam.routing w.numeric.ledger k = .ok src ∧
      Numeric.supplyAuthority w.numeric a k false = true
  | .register a i space, .define id spec =>
    i.id = id ∧ i.spec = spec ∧ LifecycleDefinition.accepted w.view a i space
  | _, _ => False

open NativeHandlerSegments (Posting)

def Posted (w u : Store) (row : Segment) : Call → Prop
  | .transfer a s t q => Posting (Numeric.Transfer.exec a s t q) w.numeric u.numeric row
  | .mint a k q => Posting (Numeric.Mint.exec a k q) w.numeric u.numeric row
  | .burn a k q => Posting (Numeric.Burn.exec a k q) w.numeric u.numeric row
  | .register a i space => Posting (LifecycleDefinition.register a i space) w.view u.view row

structure Step (w : Store) (c : Call) (r : Row) (u : Store) : Prop where
  ok : perform w c = .ok u
  actor : r.actor = c.actor
  issued : NativeActors.Executed w.numeric.ledger r.actor r.segment u.numeric.ledger
  posting : Posted w u r.segment c
  binds : Binds w c r.segment.operation
  actual : writes w c = r.segment.trace
  consistent : u.consistent
  policy : ∀ d, Evolves d c.grant (w.numeric.fam.mintability d)
    (u.numeric.fam.mintability d) r.segment.operation
  registered : ∀ d spec, r.segment.operation = .define d spec → ∃ a i space, c = .register a i space
  fresh : ∀ d spec, r.segment.operation = .define d spec →
    w.numeric.ledger.spec d = none ∧ u.numeric.ledger.spec d = some spec

variable {w u v : Store} {c : Call} {r : Row} {d : AssetDefId}

private theorem numeric {x : Except Err (Unit × W)} (ok : numericResult w x = .ok u) :
    ∃ y, x = .ok ((),y) ∧ u = {w with numeric := y} := by
  cases x with
  | error => contradiction
  | ok pair =>
    obtain ⟨⟨⟩,y⟩ := pair
    cases ok
    exact ⟨y,rfl,rfl⟩

theorem register_step {a i space} (ok : perform w (.register a i space) = .ok u)
    (start : w.consistent) : Step w (.register a i space) ⟨a,⟨[],.define i.id i.spec,[]⟩⟩ u := by
  simp only [perform] at ok
  cases spec : readSpec (specWord i.spec) <;> cases raw : readMint i.mintability <;>
    rw [spec,raw] at ok <;> try contradiction
  rename_i chosen policy
  cases run : (LifecycleDefinition.register a i space).run w.view with
  | error err => rw [run] at ok; contradiction
  | ok pair =>
    obtain ⟨⟨⟩,out⟩ := pair
    rw [run] at ok
    cases ok
    have actual := NativeHandlerSegments.trace_register run
    have post := ((LifecycleDefinition.register_ok ..).mp run).1
    refine ⟨?_,rfl,?_,?_,⟨rfl,rfl,post⟩,actual,?_,?_,fun _ _ _ => ⟨a,i,space,rfl⟩,?_⟩
    · simp only [perform,spec,raw,run]
    · cases space with
      | none =>
        exact .register run
          (.register post (LifecycleDefinition.ordinary_authority run)) actual rfl
      | some id =>
        exact .registerSpace run
          (.registerSpace post (LifecycleDefinition.direct_authority run)) actual rfl
    · cases space with
      | none => exact Posting.register post (LifecycleDefinition.ordinary_authority run)
      | some => exact Posting.registerSpace post (LifecycleDefinition.direct_authority run)
    · have h := Numeric.MintCache.store_coherent start i.id policy
      exact ⟨h.map,h.slot⟩
    · intro key
      change Evolves key _ _ _ (.define i.id i.spec)
      simp only [Evolves,install,Numeric.MintCache.store,replace,Call.grant,raw]
      by_cases same : i.id = key <;> simp [same,Ne.symm]
    · intro key val eq
      cases eq
      cases space with
      | none => exact LifecycleDefinition.ordinary_installs run
      | some id =>
        obtain ⟨absent,installed,_⟩ := LifecycleDefinition.direct_installs run
        exact ⟨absent,installed⟩

theorem step (ok : perform w c = .ok u) (start : w.consistent) :
    ∃ row : Row, Step w c row u := by
  cases c with
  | register => exact ⟨_,register_step ok start⟩
  | transfer a s t q =>
    obtain ⟨y,run,rfl⟩ := numeric (x := (Numeric.Transfer.exec a s t q).run w.numeric) ok
    obtain ⟨row,grant,actual,post,src,dst,op,dest,asset,authorized,routing⟩ := NativeActors.movement run
    obtain ⟨valid,same⟩ := NativeMintFrame.transfer run start
    refine ⟨⟨a,row⟩,ok,rfl,grant,post,?_,actual,valid,?_,?_,?_⟩
    · change Binds _ _ row.operation
      rw [op]
      exact ⟨rfl,dest,asset,authorized,routing⟩
    · intro d
      change Evolves d _ _ _ row.operation
      rw [op]
      exact same d
    all_goals
      intro d spec eq
      change row.operation = _ at eq
      rw [op] at eq
      contradiction
  | burn a k q =>
    obtain ⟨y,run,rfl⟩ := numeric (x := (Numeric.Burn.exec a k q).run w.numeric) ok
    obtain ⟨auth,_,_,src,b,_,_,route,_,settled,_⟩ := Native.burn_target run
    have post := NativeHandlerSegments.Posting.burn (q := q) (u := y) auth route settled
    have actual := NativeHandlerSegments.trace_burn run route
    obtain ⟨valid,same⟩ := NativeMintFrame.burn run start
    refine ⟨⟨a,⟨(Numeric.settle src).trace w.numeric,.burn src q,[]⟩⟩,ok,rfl,
      .burn run post actual rfl route auth,post,
      ⟨rfl,route,auth⟩,actual,valid,same,?_,?_⟩
    all_goals intro d spec eq; cases eq
  | mint a k q =>
    obtain ⟨y,run,rfl⟩ := numeric (x := (Numeric.Mint.exec a k q).run w.numeric) ok
    obtain ⟨auth,pos,_,_,n,pair,b,pre,adm,token,ready,settled,_,defn,route,_⟩ :=
      Native.mint_target run
    have post := NativeHandlerSegments.Posting.mint (u := y) pre adm token ready settled auth pos route
    have actual := NativeHandlerSegments.trace_mint run pre adm token ready settled
    obtain ⟨valid,same⟩ := NativeMintFrame.mint run start
    refine ⟨⟨a,NativeHandlerSegments.mintRow a k q w.numeric n pair.1⟩,ok,rfl,
      .mint run post actual rfl,post,⟨rfl,route,auth⟩,actual,valid,?_,?_,?_⟩
    · intro d
      change Evolves d _ _ _ (.mint pair.1 q)
      simp only [Evolves,defn]
      exact same d
    all_goals intro d spec eq; cases eq

def run (w : Store) : List Call → Except Err Store
  | [] => .ok w
  | c :: cs =>
    match perform w c with
    | .ok x => run x cs
    | .error e => .error e

inductive Executes : Store → List Call → List Row → Store → Prop
  | empty (w : Store) : Executes w [] [] w
  | cons {w u v c r cs rs} (first : Step w c r u) (tail : Executes u cs rs v) :
      Executes w (c :: cs) (r :: rs) v

variable {cs ts : List Call} {rs ss : List Row}

theorem project (start : w.consistent) (ok : run w cs = .ok v) : ∃ rows, Executes w cs rows v := by
  induction cs generalizing w with
  | nil => cases ok; exact ⟨[],.empty _⟩
  | cons c cs ih =>
    rw [run] at ok
    cases h : perform w c with
    | error => rw [h] at ok; contradiction
    | ok u =>
      rw [h] at ok
      obtain ⟨row,first⟩ := step h start
      obtain ⟨rows,tail⟩ := ih first.consistent ok
      exact ⟨_,.cons first tail⟩

theorem Executes.history (h : Executes w cs rs v) : History w.numeric.ledger rs v.numeric.ledger := by
  induction h with
  | empty => exact .empty _
  | cons first _ ih => exact .cons first.issued ih

end SoraSwap.NativeProgram
