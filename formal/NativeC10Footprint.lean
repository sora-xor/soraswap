/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Registered

/-!
The public decision reads only the registered addresses on the submitted
trails, their incidence in the alias relation, exact catalog slots, account
presence and the outcomes of the relevant grants. Other records may vary.
-/
namespace SoraSwap.NativeC10Footprint
open NativeC10Registry (Context State world address instanceAt artifact)
open NativeC10Identity (World Snapshot inspect aliasValid Aliases access)
open NativeC10Manifest (Key)
open NativeC10Selection (endpoint)
open NativeOwnerRules (Encoding)
open CodeC10Policy (Loaded)

structure Slot (a b : NativeC10Manifest.Catalog) (k : Key) : Prop where
  baseline : a.baseline k = b.baseline k
  profile : a.profile k = b.profile k
  registered : a.registered k = b.registered k
  stored : a.stored k = b.stored k

def Grant (s : State) (x : Snapshot) :=
  match x.auth with
  | .anyone => true
  | .permission n => decide (NativeC10Grants.lookup s.grants x.caller
      (.instanceGrant x.address n) = some true)
  | .runtimeLifecycle => decide (NativeC10Grants.lookup s.grants x.caller
      (.lifecycle x.address x.entry) = some true)

structure Same (ctx : Context) (a b : State) (x : Snapshot) : Prop where
  transaction : a.transaction = b.transaction
  currentSpace : a.currentSpace = b.currentSpace
  records : a.records x.address = b.records x.address
  active : a.active x.address = b.active x.address
  marker : a.markers x.address = b.markers x.address
  reverse : a.reverse x.address = b.reverse x.address
  byAddress : ∀ label, (label,x.address) ∈ a.aliases ↔ (label,x.address) ∈ b.aliases
  byName : ∀ label, x.name = some label → ∀ addr, (label,addr) ∈ a.aliases ↔ (label,addr) ∈ b.aliases
  presence : ∀ r, a.records x.address = some r → a.present r.subject = b.present r.subject
  grant : Grant a x = Grant b x
  slot : ∀ d, address ctx a x.address = some d → Slot a.catalog b.catalog ⟨d,x.code⟩

variable {ctx : Context} {a b : State} {x : Snapshot}
  {files : List Loaded} {codes : List Nat} {enc : Encoding}

theorem Same.resolve (eq : Same ctx a b x) :
    address ctx a x.address = address ctx b x.address := by
  have same (space : UInt64) : NativeC10Registry.inScope ctx a space =
      NativeC10Registry.inScope ctx b space := by
    cases h : ctx.root with
    | none => simp [NativeC10Registry.inScope,h]
    | some r => cases r <;> simp [NativeC10Registry.inScope,h,eq.transaction,eq.currentSpace]
  simp only [address,guard,same]

theorem Same.manifest (eq : Same ctx a b x) :
    artifact files codes ctx a x.address x.code = artifact files codes ctx b x.address x.code := by
  unfold artifact
  rw [← eq.resolve]
  cases hit : address ctx a x.address with
  | none => rfl
  | some d =>
    have slot := eq.slot d hit
    simp only [Option.bind_eq_bind,Option.bind_some,NativeC10Manifest.lookup,
      slot.baseline,slot.profile,slot.registered,slot.stored]

theorem Same.aliases (eq : Same ctx a b x) :
    aliasValid (world files codes ctx enc a) x = aliasValid (world files codes ctx enc b) x := by
  rw [Bool.eq_iff_iff,NativeC10Identity.aliases,NativeC10Identity.aliases]
  have byName : (∀ label, x.name = some label → ∀ addr, (label,addr) ∈ a.aliases → addr = x.address) ↔
      (∀ label, x.name = some label → ∀ addr, (label,addr) ∈ b.aliases → addr = x.address) :=
    ⟨fun h l ok d m => h l ok d ((eq.byName l ok d).mpr m),
      fun h l ok d m => h l ok d ((eq.byName l ok d).mp m)⟩
  simp only [Aliases,world,byName,eq.reverse,eq.byAddress]

theorem Same.account (eq : Same ctx a b x) :
    instanceAt ctx enc a x.address = instanceAt ctx enc b x.address := by
  unfold instanceAt
  rw [← eq.records]
  cases hit : a.records x.address with
  | none => rfl
  | some r =>
    simp only [Option.bind_eq_bind,Option.bind_some,guard,NativeC10Lifecycle.check,eq.presence r hit,eq.active]
    congr 2

theorem Same.check (eq : Same ctx a b x) (catalog : NativeC10Identity.Catalog) (nested : Bool) :
    inspect catalog (world files codes ctx enc a) nested x =
      inspect catalog (world files codes ctx enc b) nested x := by
  have grants : access (world files codes ctx enc a) x = access (world files codes ctx enc b) x := by
    have g := eq.grant
    cases h : x.auth <;> simp only [Grant,access,world,h] at g ⊢ <;> exact g
  have aliasEq := Same.aliases (files := files) (codes := codes) (enc := enc) eq
  simp only [inspect,guard,grants,aliasEq]
  simp only [world,← eq.account,eq.active,eq.manifest]
  cases hit : instanceAt ctx enc a x.address with
  | none => rfl
  | some binding =>
    obtain ⟨r,seen,_,rfl⟩ := NativeC10Registry.record hit
    simp only [Option.bind_eq_bind,Option.bind_some,NativeC10Lifecycle.binding,eq.presence r seen]
    congr 2

theorem Same.method (eq : Same ctx a b x) :
    endpoint (world files codes ctx enc a) x = endpoint (world files codes ctx enc b) x := by
  simp only [endpoint,world,eq.manifest]

open NativeC10Authority (Invocation path rootValid valid)
open NativeC10Chain (walk)
open NativeC10Admission (pending launch)
open NativeC10Route (Site)
open CodeC10HostQueue (Stamp)

def Trail (ctx : Context) (a b : State) (i : Invocation) (s : Stamp) :=
  ∀ xs, path i s = some xs → ∀ x ∈ xs, Same ctx a b x

variable {i : Invocation} {s : Stamp}

theorem Same.root (eq : Same ctx a b i.root) :
    rootValid i (world files codes ctx enc a) = rootValid i (world files codes ctx enc b) := by
  rw [rootValid,rootValid,eq.check]

theorem chain {xs : List Snapshot} (same : ∀ x ∈ xs, Same ctx a b x)
    (catalog : NativeC10Identity.Catalog) (caller : Iroha.AccountId) (nested : Bool) :
    walk catalog (world files codes ctx enc a) nested caller xs =
      walk catalog (world files codes ctx enc b) nested caller xs := by
  induction xs generalizing caller nested with
  | nil => rfl
  | cons y ys ih =>
    have here := same y List.mem_cons_self
    have tail := ih (fun z hz => same z (List.mem_cons_of_mem _ hz))
    simp only [walk,here.check,tail]

theorem Trail.live (eq : Trail ctx a b i s) :
    valid i (world files codes ctx enc a) s = valid i (world files codes ctx enc b) s := by
  cases found : path i s with
  | none => simp [valid,found]
  | some xs => simp only [valid,found,Option.any_some,chain (eq xs found)]

theorem Trail.initial (eq : Trail ctx a b i s) :
    launch files codes ctx enc i a s = launch files codes ctx enc i b s := by
  cases found : path i s with
  | none => simp [launch,found]
  | some xs =>
    rw [Bool.eq_iff_iff]
    simp only [launch,found,Option.any_some,List.all_eq_true]
    apply forall_congr' fun y => forall_congr' fun mem => ?_
    have here := eq xs found y mem
    simp only [pending,world,here.manifest,here.marker]

theorem Trail.signer (eq : Trail ctx a b i s) (root : Same ctx a b i.root)
    (e : NativeC10Gate.Evidence) (j : Nat) :
    NativeC10Gate.gate i e j (world files codes ctx enc a) s =
      NativeC10Gate.gate i e j (world files codes ctx enc b) s := by
  have requests : NativeC10Requests.matchesRoot i (world files codes ctx enc a) =
      NativeC10Requests.matchesRoot i (world files codes ctx enc b) := by
    funext x
    simp only [NativeC10Requests.matchesRoot,root.method]
  cases found : path i s with
  | none => simp [NativeC10Gate.gate,requests,found]
  | some xs =>
    cases hit : xs.getLast? with
    | none => simp [NativeC10Gate.gate,requests,found,hit]
    | some leaf =>
      have mem : leaf ∈ xs := by
        obtain ⟨pre,rfl⟩ := List.getLast?_eq_some_iff.mp hit
        simp
      have here := eq xs found leaf mem
      simp only [NativeC10Gate.gate,requests,found,Option.any_some,hit,here.method]

theorem route (table : CodeC10Dispatch.Table) {xs : List Snapshot}
    (same : ∀ x ∈ xs, Same ctx a b x) (sites : List Site) :
    NativeC10Route.check files table (world files codes ctx enc a) xs sites =
      NativeC10Route.check files table (world files codes ctx enc b) xs sites := by
  induction sites generalizing xs with
  | nil => cases xs with
    | nil => rfl
    | cons y ys => cases ys <;> rfl
  | cons item rest ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      cases ys with
      | nil => rfl
      | cons z zs =>
        have one := same y List.mem_cons_self
        have two := same z (by simp)
        have tail := ih (xs := z :: zs) (fun v h => same v (List.mem_cons_of_mem _ h))
        simp only [NativeC10Route.check,one.method,two.method,tail]

theorem Trail.sites (eq : Trail ctx a b i s) (table : CodeC10Dispatch.Table)
    (captures : List (List Site)) (j : Nat) :
    NativeC10Route.gate files table i captures j (world files codes ctx enc a) s =
      NativeC10Route.gate files table i captures j (world files codes ctx enc b) s := by
  cases found : path i s with
  | none => simp [NativeC10Route.gate,found]
  | some xs => simp only [NativeC10Route.gate,found,Option.any_some,route table (eq xs found)]

end SoraSwap.NativeC10Footprint
