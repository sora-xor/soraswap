/- SPDX-License-Identifier: Apache-2.0 -/
import NativeCompact

/-!
Discard releases and exposure notices for keys that no invocation uses.
Retain all invocations, including failed attempts and empty calls. The
result holds on failures as well as successful decisions.
-/
namespace SoraSwap.NativeFocus

open SignerAudit (Input Hashes Decoders retain tagCovered)
open NativeInput (Notice)
open NativeDisclosure (Receipt Verification)
open NativeScale (Layout)
open MultiSigner (Directory)
open NativeOwnerRules (Encoding)
open NativeCompact (produce)
open AssetPath (Rule)
open EffectAudit (Permits)
open Iroha (AccountId)

variable {n : Nat} {keep : Nat → Bool} {ns : List (Notice n)}
  {x : MultiSigner.Call n} {k : Nat} {req : CanonicalRequest.Accepted}

def select (keep : Nat → Bool) (ns : List (Notice n)) :=
  ns.filter (retain keep ∘ Notice.timing)

def Scope (keep : Nat → Bool) (ns : List (Notice n)) : Prop :=
  (ns.map Notice.timing).all (tagCovered keep) = true

theorem payments (keep : Nat → Bool) (ns : List (Notice n)) :
    (select keep ns).filterMap Notice.payment = ns.filterMap Notice.payment := by
  rw [select,List.filterMap_filter]
  congr 1
  funext y
  cases y with
  | release j _ _ | exposure j =>
    cases h : keep j <;> simp [Notice.timing,Notice.payment,retain,h]
  | invoke => rfl

theorem empty (table : List Rule) (keep : Nat → Bool) (ns : List (Notice n)) :
    NativePath.emptyCheck table (select keep ns) = NativePath.emptyCheck table ns := by
  rw [select,NativePath.emptyCheck,List.all_filter]
  apply List.all_congr rfl
  intro y
  cases y <;> simp [Notice.timing,retain]

theorem payment_key (scope : Scope keep ns) (mem : x ∈ ns.filterMap Notice.payment)
    (tag : x.tag = some (k,req)) : keep k = true := by
  obtain ⟨y,seen,e⟩ := List.mem_filterMap.mp mem
  have selected := List.all_eq_true.mp scope _ (List.mem_map_of_mem seen)
  cases y with
  | invoke entry t ops =>
    simp only [Notice.payment] at e
    split at e
    · contradiction
    obtain rfl := Option.some.inj e
    simp only at tag
    simp [Notice.timing,tagCovered,tag] at selected
    exact selected
  | _ => contradiction

theorem flags (sha : Hashes) (ys : List (Input n)) (active : keep k = true)
    (r : CanonicalRequest.Request) :
    (ys.filter (retain keep)).all (SpendAudit.unexposed k) = ys.all (SpendAudit.unexposed k) ∧
    (ys.filter (retain keep)).all (SpendAudit.consistent sha k r) =
      ys.all (SpendAudit.consistent sha k r) := by
  constructor <;> rw [List.all_filter] <;> apply List.all_congr rfl <;> intro y
  all_goals
    cases y with
    | invoke => simp [retain]
    | release j _ _ | exposure j =>
      by_cases eq : j = k <;>
        simp [SpendAudit.unexposed,SpendAudit.consistent,retain,eq,active]

theorem permitted (sha : Hashes) (allow : Permits n) (scope : Scope keep ns)
    (mem : x ∈ ns.filterMap Notice.payment) :
    EffectAudit.permitted sha ((ns.map Notice.timing).filter (retain keep)) allow x =
      EffectAudit.permitted sha (ns.map Notice.timing) allow x := by
  unfold EffectAudit.permitted
  cases tag : x.tag with
  | none => rfl
  | some pair =>
    obtain ⟨k,r⟩ := pair
    have ok := flags sha (ns.map Notice.timing) (payment_key scope mem tag) r.val
    dsimp only
    rw [ok.1,ok.2]

theorem replay (sha : Hashes) (fields : Decoders) (users : Directory) (allow : Permits n)
    (scope : Scope keep ns) :
    NativeInput.replay sha fields users (select keep ns) allow =
      NativeInput.replay sha fields users ns allow := by
  have timing : (select keep ns).map Notice.timing = (ns.map Notice.timing).filter (retain keep) :=
    List.filter_map.symm
  simp only [NativeInput.replay,payments,timing,SignerAudit.filter_replay sha fields users _ _ scope]
  apply congrArg (Bool.and _)
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true,List.all_eq_true]
  exact ⟨fun h a mem => (permitted sha allow scope mem).symm.trans (h a mem),
    fun h a mem => (permitted sha allow scope mem).trans (h a mem)⟩

def reduce (keep : Nat → Bool) (x : Receipt n) : Receipt n :=
  { x with notices := select keep x.notices }

theorem unchanged (table : List Rule) (host : Bool) (cfg : Verification) (users : Directory)
    (allow : Permits n) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (x : Receipt n) (scope : Scope keep x.notices) :
    produce table host cfg users allow chain enc protect m (reduce keep x) =
      produce table host cfg users allow chain enc protect m x := by
  have same : NativePath.posted (select keep x.notices) = NativePath.posted x.notices := by
    rw [NativePath.posted_payments,NativePath.posted_payments,payments]
  simp only [produce,NativeCompact.screen,NativeCompact.group,NativeCompact.physical,
    NativeCompact.calls,reduce,same,empty,replay _ _ _ _ scope]
  rfl

def used (ns : List (Notice n)) (k : Nat) : Bool :=
  ns.any fun y => match y with
    | .invoke _ (some (j,_)) _ => decide (j = k)
    | _ => false

theorem sufficient (ns : List (Notice n)) : Scope (used ns) ns := by
  apply List.all_eq_true.mpr
  intro x seen
  obtain ⟨y,mem,rfl⟩ := List.mem_map.mp seen
  cases y with
  | invoke e tag ops =>
    cases tag with
    | none => rfl
    | some pair =>
      obtain ⟨k,req⟩ := pair
      exact List.any_eq_true.mpr ⟨.invoke e (some (k,req)) ops,mem,decide_eq_true rfl⟩
  | _ => rfl

/-- Select the necessary signer inputs using only the tags on invocations.
    Filtering a partial history before later invocations arrive is outside
    this fixed-history result. -/
def minimize (x : Receipt n) := reduce (used x.notices) x

def Checked (table : List Rule) : Prop :=
  ∀ {n : Nat} (host : Bool) (cfg : Verification) (users : Directory)
    (allow : Permits n) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (x : Receipt n),
    produce table host cfg users allow chain enc protect m (minimize x) =
      produce table host cfg users allow chain enc protect m x

theorem verified (table : List Rule) : Checked table := by
  intro n host cfg users allow chain enc protect m x
  exact unchanged table host cfg users allow chain enc protect m x (sufficient x.notices)

theorem independent {table : List Rule} {host : Bool} {cfg : Verification} {users : Directory}
    {allow : Permits n} {chain : UInt16} {enc : Encoding} {protect : AccountId → Bool}
    {m : Layout n} {x y : Receipt n} (same : minimize x = minimize y) :
    produce table host cfg users allow chain enc protect m x =
      produce table host cfg users allow chain enc protect m y := by
  rw [← verified table host cfg users allow chain enc protect m x,same,verified table]

end SoraSwap.NativeFocus
