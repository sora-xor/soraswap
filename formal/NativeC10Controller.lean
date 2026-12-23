/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Unpublished

/-!
An Ed25519 specialization for publisher accounts. Use tagged public-key
bytes at this boundary, and pass only the public payload to the verifier.
The historical submitting account and its multisig member list are inputs.
No private signing material is needed here.
-/
namespace SoraSwap.NativeC10Controller
open SigningFiles (Bytes)
open Iroha (AccountId)
open NativeOwnerRules (Encoding owner)
open NativeC10Publisher (Policy Published)
open NativeC10Manifest (Controller Manifest Key Attestation)
open NativeC10Address (subject)
open I105.Projection (valid)

/-- Public verification key payload. -/
abbrev Public := { raw : Bytes // raw.length = 32 }

def tagged (pk : Public) : Bytes := [0xed,1,32] ++ pk.val

def decode : Bytes → Option Public
  | 0xed :: 1 :: 32 :: raw => if h : raw.length = 32 then some ⟨raw,h⟩ else none
  | _ => none

theorem decoded {raw : Bytes} {pk : Public} : decode raw = some pk ↔ raw = tagged pk := by
  constructor
  · intro ok
    unfold decode at ok
    split at ok
    · split at ok
      · cases Option.some.inj ok
        rfl
      · contradiction
    · contradiction
  · rintro rfl
    simp [decode,tagged,pk.property]

structure History where
  limit : Nat
  profile : Bytes
  account : Key → Option Bytes
  members : Key → Bytes → Option (List Bytes)
  verifyEd : Bytes → Bytes → Bytes → Bool

def controller (h : History) (k : Key) (id : Bytes) : Option Controller :=
  if id.head? = some 4 then some .single
  else if id.head? = some 12 then (h.members k id).map Controller.multisig
  else none

def policy (enc : Encoding) (h : History) : Policy where
  limit := h.limit
  c10Profile := h.profile
  publisher k := do
    let id ← h.account k
    guard (valid id)
    return enc.name id
  controller k account := do
    let id ← h.account k
    guard (valid id && decide (account = enc.name id))
    controller h k id
  binds account raw := (decode raw).any fun pk => decide (owner enc pk = account)
  verify raw msg sig := (decode raw).any fun pk =>
    decide (sig.length = 64) && h.verifyEd pk.val msg sig

def Authorized (h : History) (k : Key) (id : Bytes) (pk : Public) :=
  id = AccountHeader.identifier pk.val ∨
  (id.head? = some 12 ∧ ∃ keys, h.members k id = some keys ∧ tagged pk ∈ keys)

structure Evidence (h : History) (k : Key) (m : Manifest) : Prop where
  issued : ∃ id pk sig, h.account k = some id ∧ valid id = true ∧
    m.provenance = some ⟨tagged pk,sig⟩ ∧ sig.length = 64 ∧
    h.verifyEd pk.val m.body.complete sig = true ∧ Authorized h k id pk

variable {h : History} {k : Key} {m : Manifest} {enc : Encoding} {id : Bytes} {pk : Public}
  {account : AccountId} {raw msg sig : Bytes}

theorem checked : (policy enc h).verify raw msg sig = true ↔
    ∃ pk, raw = tagged pk ∧ sig.length = 64 ∧ h.verifyEd pk.val msg sig = true := by
  simp only [policy,Option.any_eq_true,decoded,Bool.and_eq_true,decide_eq_true_eq]

theorem submitter : (policy enc h).publisher k = some account ↔
    ∃ id, h.account k = some id ∧ valid id = true ∧ enc.name id = account := by
  simp [policy,Option.bind_eq_some_iff,guard]

theorem bound (seen : valid id = true) :
    (policy enc h).binds (enc.name id) (tagged pk) = true ↔ id = AccountHeader.identifier pk.val := by
  have read : decode (tagged pk) = some pk := decoded.mpr rfl
  simp only [policy,read,Option.any_some,owner]
  exact ⟨fun eq => enc.injective seen (I105.ed_valid _) (of_decide_eq_true eq).symm,
    fun eq => decide_eq_true (congrArg enc.name eq.symm)⟩

variable {files : List CodeC10Policy.Loaded} {codes : List Nat}

theorem authorized (seen : valid id = true) (source : h.account k = some id) :
    NativeC10Manifest.authorized (NativeC10Publisher.trust files codes (policy enc h))
      k (enc.name id) (tagged pk) = true ↔ Authorized h k id pk := by
  have current : (policy enc h).controller k (enc.name id) = controller h k id := by
    simp [policy,source,seen,guard]
  change (match (policy enc h).controller k (enc.name id) with
    | some .single => (policy enc h).binds (enc.name id) (tagged pk)
    | some (.multisig members) => decide (tagged pk ∈ members)
    | _ => false) = true ↔ _
  rw [current]
  by_cases single : id.head? = some 4
  · simp [controller,single,Authorized,bound seen]
  · have no : id ≠ AccountHeader.identifier pk.val := by
      intro same
      apply single
      rw [same]
      rfl
    by_cases multi : id.head? = some 12
    · cases eq : h.members k id <;> simp [controller,multi,eq,Authorized,no]
    · simp [controller,single,multi,Authorized,no]

theorem verify (ok : CodeC10Registry.Verified files codes) :
    NativeC10Manifest.verify (NativeC10Publisher.trust files codes (policy enc h)) k m = true ↔
      NativeC10Publisher.Encoded files h.limit m.body m.body.complete ∧ Evidence h k m := by
  simp only [NativeC10Manifest.verify,Option.any_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨who,whoFound,att,found,allowed,message,framed,validSig⟩
    obtain ⟨id,source,seen,rfl⟩ := submitter.mp whoFound
    obtain ⟨pk,tag,size,good⟩ := (checked (enc := enc) (h := h)).mp validSig
    have body := (NativeC10Publisher.exact ok).mp framed
    rw [tag] at allowed
    have auth := (authorized seen source).mp allowed
    rw [body.message] at good
    exact ⟨by rw [← body.message]; exact body,⟨id,pk,att.signature,source,seen,
      by rw [found,← tag],size,good,auth⟩⟩
  · rintro ⟨body,⟨id,pk,signature,source,seen,found,size,good,auth⟩⟩
    exact ⟨enc.name id,submitter.mpr ⟨id,source,seen,rfl⟩,⟨tagged pk,signature⟩,found,
      (authorized seen source).mpr auth,m.body.complete,(NativeC10Publisher.exact ok).mpr body,
      (checked (enc := enc) (h := h)).mpr ⟨pk,rfl,size,good⟩⟩

theorem accepted {file : CodeC10Policy.Loaded} {table : CodeC10Selectors.Table}
    (signed : Published (policy enc h) k m file table) : Evidence h k m := by
  obtain ⟨who,att,whoFound,found,validSig,permitted⟩ := signed.evidence
  obtain ⟨id,source,seen,rfl⟩ := submitter.mp whoFound
  obtain ⟨pk,tag,size,good⟩ := checked.mp validSig
  have allowed : NativeC10Manifest.authorized (NativeC10Publisher.trust [] [] (policy enc h))
      k (enc.name id) (tagged pk) = true := by
    rw [← tag]
    rcases permitted with ⟨c,bind⟩|⟨keys,c,member⟩
    · simp only [NativeC10Manifest.authorized,NativeC10Publisher.trust,c,bind]
    · simp only [NativeC10Manifest.authorized,NativeC10Publisher.trust,c,member,decide_true]
  exact ⟨id,pk,att.signature,source,seen,by rw [found,← tag],
    size,good,(authorized seen source).mp allowed⟩

theorem separate (proof : Evidence h k m) (source : h.account k = some id)
    (name : String) (enc : Encoding) : enc.name id ≠ subject enc name := by
  obtain ⟨_,pk,_,selected,seen,_,_,_,member⟩ := proof.issued
  cases Option.some.inj (selected.symm.trans source)
  intro eq
  have same := enc.injective seen (NativeC10Address.protocol name) eq
  have tag := congrArg List.head? same
  change _ = some (20 : UInt8) at tag
  rcases member with own|⟨multi,_⟩
  · rw [own] at tag
    change some (4 : UInt8) = some 20 at tag
    contradiction
  · rw [multi] at tag
    contradiction

open NativeC10Registry (Context State observe Capture)
open NativeC10Identity (Snapshot)
open NativeC10Authority (Invocation path)
open CodeC10HostQueue (Effect)
open NativeC10Hook (commit Storage)
open NativeC10Handlers (Handled)
open NativeProgram (Store Call perform)
open NativeC10Routing (Domains dispatch)

variable {ctx : Context} {st : State} {snap : Snapshot} {j : UInt64}
  {f : CodeC10Policy.Loaded}

theorem issuer (proof : NativeC10Provenance.Seal (policy enc h) files ctx st snap j f m) :
    Evidence h ⟨j,snap.code⟩ m ∧
    ∀ id, h.account ⟨j,snap.code⟩ = some id → ∀ address, enc.name id ≠ subject enc address := by
  obtain ⟨_,_,_,_,signed,_⟩ := proof.method
  have issued := accepted signed
  exact ⟨issued,fun _ source address => separate issued source address enc⟩

theorem refused (ok : CodeC10Registry.Verified files codes)
    (fixed : ctx.publication = NativeC10Publisher.trust files codes (policy enc h))
    (decoded : NativeC10Address.dataspace snap.address = some j.toNat)
    (registered : st.catalog.registered ⟨j,snap.code⟩ = some m)
    (failed : ¬ Evidence h ⟨j,snap.code⟩ m) : NativeC10Refusal.Refused ctx st snap := by
  refine .corrupt decoded (.inr (.inr (.inr (.inr (.inl ⟨m,registered,?_⟩)))))
  rw [fixed]
  apply Bool.eq_false_iff.mpr
  intro pass
  exact failed ((verify ok).mp pass).2

variable {n : Nat} {states : Capture} {i : Invocation} {p : Storage}
  {bundle : List AssetAccess.Entry} {table : CodeC10Dispatch.Table}
  {scale : NativeScale.Layout n} {d : Domains} {w x y : Store}
  {pre tail : List (Effect n)} {e : Effect n}
  {c : Call} {cs : List Call} {rs : List NativeDirect.Row}

/-- A missing or disallowed publisher at any post-state aborts the hook.
This holds for either membership path, even if the signature predicate
returns true and every preceding native handler succeeded. -/
theorem rollback (coverage : CodeC10Coverage.Verified files bundle table)
    (ok : CodeC10Registry.Verified files codes)
    (fixed : ctx.publication = NativeC10Publisher.trust files codes (policy enc h))
    (selectors : CodeC10Selectors.Verified files bundle i.catalog)
    (before : Handled scale d w pre cs rs x)
    (hit : dispatch scale d e = some c) (success : perform x c = .ok y)
    {parents children} (found : path i e.origin = some (parents ++ snap :: children))
    (decoded : NativeC10Address.dataspace snap.address = some j.toNat)
    (current : (states (pre.length+1) y).catalog.registered ⟨j,snap.code⟩ = some m)
    (failed : ¬ Evidence h ⟨j,snap.code⟩ m) (result : NativeC10Completion.Outcome) :
    commit i (observe files codes ctx enc states) states p scale d w result (pre ++ e :: tail) =
      (w,p.markers 0 w,none) := by
  apply NativeC10Unpublished.revoked before hit success
  intro authorized
  obtain ⟨_,_,live,_⟩ := (authorized.linked found).position
  exact NativeC10Refusal.incompatible (refused ok fixed decoded current failed)
    (NativeC10Registry.attested coverage ok selectors live)

end SoraSwap.NativeC10Controller
