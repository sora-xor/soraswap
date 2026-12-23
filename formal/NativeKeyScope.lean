/- SPDX-License-Identifier: Apache-2.0 -/
import NativeFocus

/-!
Only tags on the supplied invocations select routing inputs. Verification
keys and permit lookups are needed only for nonempty posted calls. Keep
the history and host decision fixed, including refusals and empty calls.
-/
namespace SoraSwap.NativeKeyScope
open NativeInput (Notice)
open NativeDisclosure (Verification Receipt restrict)
open NativeFocus (used sufficient payment_key)
open NativeCompact (produce)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open MultiSigner (Directory)
open EffectAudit (Permits message permitted)
open AssetPath (Rule)
open Iroha (AccountId)

variable {n : Nat} {table : List Rule} {host : Bool} {cfg cfg' : Verification}
  {users users' : Directory} {allow allow' : Permits n} {chain : UInt16}
  {enc : Encoding} {protect : AccountId → Bool} {m : Layout n} {x : Receipt n}

theorem replay_eq {ns : List (Notice n)}
    (routing : ∀ k, used ns k = true → cfg.sha k = cfg'.sha k ∧
      cfg.fields k = cfg'.fields k ∧ users k = users' k)
    (payments : ∀ c ∈ ns.filterMap Notice.payment, ∀ k req, c.tag = some (k,req) →
      cfg.verification k = cfg'.verification k ∧ allow k req.val = allow' k req.val) :
    NativeInput.replay cfg.sha cfg.fields users ns (restrict cfg chain enc protect m allow) =
    NativeInput.replay cfg'.sha cfg'.fields users' ns (restrict cfg' chain enc protect m allow') := by
  have each (c) (mem : c ∈ ns.filterMap Notice.payment) :
      message cfg.sha c = message cfg'.sha c ∧
      permitted cfg.sha (ns.map Notice.timing) (restrict cfg chain enc protect m allow) c =
      permitted cfg'.sha (ns.map Notice.timing) (restrict cfg' chain enc protect m allow') c := by
    unfold message permitted
    cases tag : c.tag with
    | none => exact ⟨rfl,rfl⟩
    | some pair =>
      obtain ⟨k,req⟩ := pair
      obtain ⟨hash,decode,_⟩ := routing k (payment_key (sufficient ns) mem tag)
      obtain ⟨key,grant⟩ := payments c mem k req tag
      have equal : (SpendAudit.consistent cfg.sha k req.val : SignerAudit.Input n → Bool) =
          SpendAudit.consistent cfg'.sha k req.val := by
        funext y
        cases y <;> simp only [SpendAudit.consistent,hash]
      simp only [Option.map_some,hash,equal,restrict,key,grant,decode,true_and]
      rfl
  have order : (ns.filterMap Notice.payment).map (message cfg.sha) =
      (ns.filterMap Notice.payment).map (message cfg'.sha) :=
    List.map_congr_left fun c mem => (each c mem).1
  simp only [NativeInput.replay,SignerAudit.replay_scope (sufficient ns) routing,order]
  apply congrArg (Bool.and _)
  rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
  exact forall_congr' fun c => forall_congr' fun mem => by rw [(each c mem).2]

theorem produce_scope
    (routing : ∀ k, used x.notices k = true → cfg.sha k = cfg'.sha k ∧
      cfg.fields k = cfg'.fields k ∧ users k = users' k)
    (payments : ∀ c ∈ x.notices.filterMap Notice.payment, ∀ k req, c.tag = some (k,req) →
      cfg.verification k = cfg'.verification k ∧ allow k req.val = allow' k req.val) :
    produce table host cfg users allow chain enc protect m x =
      produce table host cfg' users' allow' chain enc protect m x := by
  simp only [produce,NativeCompact.screen,replay_eq routing payments]
  rfl

theorem produce_eq (same : ∀ k, used x.notices k = true →
    cfg.sha k = cfg'.sha k ∧ cfg.fields k = cfg'.fields k ∧ cfg.verification k = cfg'.verification k ∧
    users k = users' k ∧ allow k = allow' k) :
    produce table host cfg users allow chain enc protect m x =
      produce table host cfg' users' allow' chain enc protect m x := by
  apply produce_scope
  · intro k yes
    obtain ⟨hash,decode,_,user,_⟩ := same k yes
    exact ⟨hash,decode,user⟩
  · intro c mem k req tag
    obtain ⟨_,_,key,_,grant⟩ := same k (payment_key (sufficient x.notices) mem tag)
    exact ⟨key,congrFun grant req.val⟩

end SoraSwap.NativeKeyScope
