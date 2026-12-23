/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Controller

/-!
A receipt needs an answer about the actual signer's membership, rather
than a copy of every historical multisig controller. Vary the controller
histories and verification functions, keeping the indicated answers fixed.
-/
namespace SoraSwap.NativeC10ControllerPrivacy
open NativeC10Controller (History Evidence tagged policy)
open NativeC10Registry (Context State Capture address observe world)
open NativeC10Manifest (Key Manifest)
open CodeC10Policy (Loaded)
open NativeOwnerRules (Encoding)
open NativeC10Publisher (trust)
open CodeC10Registry (Verified)

def member (h : History) (k : Key) (id key : SigningFiles.Bytes) :=
  ∃ keys, h.members k id = some keys ∧ key ∈ keys

structure Same (a b : History) (k : Key) (m : Manifest) : Prop where
  account : a.account k = b.account k
  signer : ∀ pk sig, m.provenance = some ⟨tagged pk,sig⟩ → sig.length = 64 →
    a.verifyEd pk.val m.body.complete sig = b.verifyEd pk.val m.body.complete sig
  allowed : ∀ id, a.account k = some id → id.head? = some 12 →
    ∀ sig, m.provenance = some sig → (member a k id sig.key ↔ member b k id sig.key)

variable {a b : History} {k : Key} {m : Manifest} {enc : Encoding}
  {files : List Loaded} {codes : List Nat} {ctx : Context} {st : State}

theorem Same.symm (h : Same a b k m) : Same b a k m := by
  refine ⟨h.account.symm,fun pk sig hit size => (h.signer pk sig hit size).symm,?_⟩
  intro id read cls sig selected
  exact (h.allowed id (h.account.trans read) cls sig selected).symm

theorem Same.transfer (h : Same a b k m) (proof : Evidence a k m) : Evidence b k m := by
  obtain ⟨id,pk,sig,read,valid,hit,size,signed,permit⟩ := proof.issued
  refine ⟨id,pk,sig,h.account.symm.trans read,valid,hit,size,
    (h.signer pk sig hit size).symm.trans signed,?_⟩
  rcases permit with single|⟨multi,accepted⟩
  · exact Or.inl single
  · exact Or.inr ⟨multi,(h.allowed id read multi _ hit).mp accepted⟩

theorem Same.signature (ok : Verified files codes) (h : Same a b k m) (cap : a.limit = b.limit) :
    NativeC10Manifest.verify (trust files codes (policy enc a)) k m =
      NativeC10Manifest.verify (trust files codes (policy enc b)) k m := by
  rw [Bool.eq_iff_iff,NativeC10Controller.verify ok,NativeC10Controller.verify ok,cap]
  exact and_congr_right fun _ => ⟨h.transfer,h.symm.transfer⟩

def context (files : List Loaded) (codes : List Nat) (ctx : Context) (enc : Encoding)
    (h : History) := { ctx with publication := trust files codes (policy enc h) }

structure Agree (a b : History) (ctx : Context) (st : State) : Prop where
  profile : a.profile = b.profile
  cap : a.limit = b.limit
  resolved : ∀ name d, address ctx st name = some d → ∀ code m,
    st.catalog.registered ⟨d,code⟩ = some m → Same a b ⟨d,code⟩ m

theorem Agree.views (ok : Verified files codes) (h : Agree a b ctx st) :
    world files codes (context files codes ctx enc a) enc st =
    world files codes (context files codes ctx enc b) enc st := by
  have fields : NativeC10Registry.artifact files codes (context files codes ctx enc a) st =
      NativeC10Registry.artifact files codes (context files codes ctx enc b) st := by
    funext name code
    have addr (v : History) : address (context files codes ctx enc v) st name =
        address ctx st name := rfl
    have profile (v : History) : (context files codes ctx enc v).publication.c10Profile =
        v.profile := rfl
    simp only [NativeC10Registry.artifact,addr]
    cases known : address ctx st name with
    | none => rfl
    | some space =>
      simp only [Option.bind_eq_bind,Option.bind_some,NativeC10Manifest.lookup,profile,h.profile]
      cases read : st.catalog.registered ⟨space,code⟩ with
      | none => rfl
      | some record =>
        have same := (h.resolved name space known code record read).signature (enc := enc) ok h.cap
        simp only [Option.bind_some,context,same]
        rfl
  unfold world
  rw [fields]
  rfl

variable {n : Nat} {states : Capture} {i : NativeC10Authority.Invocation}
  {scale : NativeScale.Layout n} {d : NativeC10Routing.Domains} {w : NativeProgram.Store}
  {table : CodeC10Dispatch.Table} {protect : Iroha.AccountId → Bool}
  {limit : Iroha.AssetKey → Nat} {tr : NativeC10Privacy.View n} {query : Option CodeC10Queue.Catalog}
  {fees : CodeC10HostQueue.Pricing n} {s : CodeC10HostQueue.State n}
  {names : CodePublicFrame.Names n} {lit : CodeC10Exposure.Literals}
  {attempts : Nat} {captures : List (List NativeC10Route.Site)} {p : NativeC10Verification.Public n}
  {data : NativeC10Gate.Evidence} {network : SigningFiles.Bytes}

theorem observations (ok : Verified files codes)
    (same : ∀ j store, Agree a b ctx (states j store)) :
    observe files codes (context files codes ctx enc a) enc states =
    observe files codes (context files codes ctx enc b) enc states := by
  funext j store
  exact (same j store).views ok

theorem decision (ok : Verified files codes)
    (same : ∀ j store, Agree a b ctx (states j store)) :
    NativeC10Registered.verify files codes table (context files codes ctx enc a) states
      i enc scale protect limit d w network query fees s names lit attempts captures p data tr =
    NativeC10Registered.verify files codes table (context files codes ctx enc b) states
      i enc scale protect limit d w network query fees s names lit attempts captures p data tr := by
  have start := (same 0 w).views (enc := enc) ok
  have pending : NativeC10Admission.pending files codes (context files codes ctx enc a) enc i (states 0 w) =
      NativeC10Admission.pending files codes (context files codes ctx enc b) enc i (states 0 w) := by
    funext snap
    simp only [NativeC10Admission.pending,start]
  simp only [NativeC10Registered.verify,NativeC10Admission.launch,pending,observations (enc := enc) ok same]
  rfl

theorem completion (ok : Verified files codes)
    (same : ∀ j store, Agree a b ctx (states j store))
    (storage : NativeC10Hook.Storage) (result : NativeC10Completion.Outcome)
    (rows : List (CodeC10HostQueue.Effect n)) :
    NativeC10Hook.commit i (observe files codes (context files codes ctx enc a) enc states)
      states storage scale d w result rows =
    NativeC10Hook.commit i (observe files codes (context files codes ctx enc b) enc states)
      states storage scale d w result rows := by
  rw [observations ok same]

end SoraSwap.NativeC10ControllerPrivacy
