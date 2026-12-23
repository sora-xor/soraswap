/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SpendAudit
import SoraSwap.AssetReplay

/-!
Check complete ordered principal effects against an independent permit
function. Each nonempty committed batch consumes one signing message,
across every asset, wallet and operation kind. The restricted input still
includes sensitive request bodies and admission functions.
-/
namespace SoraSwap.EffectAudit

open MultiSigner (Call Step Directory events ledger journal)
open SignerAudit (Input Hashes Decoders inputs)
open CanonicalRequest (Request Accepted signed)
open SignerTimeline (Population Before)
open Ledger (State Op)

deriving instance DecidableEq for Ledger.Action
deriving instance DecidableEq for Ledger.Op

variable {n : Nat} {p : Population}

abbrev Permits (n : Nat) := Nat → Request → Option (List (Op n))

/-- Empty successes and failed invocations consume nothing. In particular
    a failure after a valid first instruction restores the entire state. -/
def batches (s : State n) : List (Input n) → List (Call n)
  | [] => []
  | .invoke x :: rest =>
    match Ledger.run x.inv.auth s x.inv.ops with
    | none => batches s rest
    | some t => if x.inv.ops.isEmpty then batches t rest else x :: batches t rest
  | _ :: rest => batches s rest

def message (sha : Hashes) (x : Call n) :=
  x.tag.map fun (k,req) => (k,signed (sha k) req.val)

def permitted (sha : Hashes) (ys : List (Input n)) (allow : Permits n) (x : Call n) : Bool :=
  match x.tag with
  | none => false
  | some (k,req) =>
    ys.all (SpendAudit.unexposed k) &&
    ys.all (SpendAudit.consistent sha k req.val) &&
    decide (allow k req.val = some x.inv.ops)

def replay (sha : Hashes) (fields : Decoders) (users : Directory) (s : State n)
    (ys : List (Input n)) (allow : Permits n) : Bool :=
  let bs := batches s ys
  SignerAudit.replay sha fields users ys && decide (bs.map (message sha)).Nodup &&
    bs.all (permitted sha ys allow)

def accept (users : Directory) (s : State n) (xs : List (Step p n)) (allow : Permits n) :=
  replay p.sha p.fields users s (inputs xs) allow

/-- Reconstruct the expected journal using the tags and public names
    of committed calls, taking every instruction from the permit table. -/
def expected (allow : Permits n) (bs : List (Call n)) : AssetHistory.Journal n :=
  bs.flatMap fun x =>
    let approved := x.tag.bind fun (k,req) => allow k req.val
    (approved.getD []).map (x.inv.entry, ·)

variable {users : Directory} {s t : State n} {xs l r : List (Step p n)}
  {x : Call n} {allow : Permits n} {k : Nat} {req : Accepted}

private theorem accepted (ok : accept users s xs allow = true) :
    MultiSigner.Timed users xs ∧
    ((batches s (inputs xs)).map (message p.sha)).Nodup ∧
    ∀ y ∈ batches s (inputs xs), permitted p.sha (inputs xs) allow y = true := by
  simpa only [accept,replay,Bool.and_eq_true,SignerAudit.replay_eq,SignerAudit.accept_iff,
    decide_eq_true_eq,List.all_eq_true,and_assoc] using ok

private theorem issued (pass : permitted p.sha (inputs xs) allow x = true) :
    ∃ k req, x.tag = some (k,req) ∧ allow k req.val = some x.inv.ops ∧
      (∀ e ∈ events xs, SpendAudit.protectedKey k e = true) ∧
      (∀ e ∈ events xs, SpendAudit.matchesRequest k req.val e = true) := by
  cases tag : x.tag with
  | none => simp [permitted,tag] at pass
  | some pair =>
    obtain ⟨j,q⟩ := pair
    simp only [permitted,tag,SpendAudit.unexposed_eq,SpendAudit.consistent_eq,
      Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at pass
    exact ⟨j,q,rfl,pass.2,pass.1⟩

private theorem actual (s : State n) (xs : List (Step p n)) :
    (batches s (inputs xs)).flatMap (fun y => y.inv.ops.map (y.inv.entry, ·)) =
    (journal s xs).map MultiSigner.Row.drop := by
  induction xs generalizing s with
  | nil => rfl
  | cons step ys ih =>
    cases step with
    | observe e =>
      cases e with
      | send j evt => cases evt <;> exact ih s
      | _ => exact ih s
    | invoke x =>
      change (batches s (.invoke x :: inputs ys)).flatMap _ = _
      simp only [batches,journal]
      cases res : Ledger.run x.inv.auth s x.inv.ops with
      | none => exact ih s
      | some t =>
        by_cases empty : x.inv.ops = []
        · simp [empty,ih]
        · simp [empty,ih,Function.comp_def,MultiSigner.Row.drop]

theorem authorized (ok : accept users s xs allow = true) :
    expected allow (batches s (inputs xs)) = AssetHistory.journal s (MultiSigner.invocations xs) := by
  rw [← MultiSigner.forget,← actual]
  unfold expected
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro y seen
  obtain ⟨j,q,tag,h,_⟩ := issued ((accepted ok).2.2 y seen)
  simp [tag,h]

/-- Prefix and suffix see the same grant decisions as the full run.
    A failed invocation gives the suffix its original entry state. -/
theorem append (s : State n) (l r : List (Step p n)) :
    batches s (inputs (l ++ r)) =
      batches s (inputs l) ++ batches (ledger s l) (inputs r) := by
  induction l generalizing s with
  | nil => rfl
  | cons y l ih =>
    cases y with
    | observe e =>
      cases e with
      | send j event => cases event <;> exact ih s
      | _ => exact ih s
    | invoke x =>
      change batches s (.invoke x :: inputs (l ++ r)) =
        batches s (.invoke x :: inputs l) ++
          batches (ledger (Ledger.commit x.inv.auth s x.inv.ops) l) (inputs r)
      simp only [batches,Ledger.commit]
      cases res : Ledger.run x.inv.auth s x.inv.ops with
      | none => exact ih s
      | some t =>
        cases x.inv.ops.isEmpty <;> simp [ih]

theorem atCall (ok : accept users s xs allow = true)
    (split : xs = l ++ .invoke x :: r)
    (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t)
    (active : x.inv.ops ≠ []) :
    ∃ k req, x.tag = some (k,req) ∧ allow k req.val = some x.inv.ops ∧
      SpendAudit.Origin k l req ∧ ∀ j, ¬ Before (events xs) j (.key k) := by
  have mem : x ∈ batches s (inputs xs) := by
    rw [split,append]
    apply List.mem_append_right
    change x ∈ batches (ledger s l) (.invoke x :: inputs r)
    simp [batches,ran,active]
  obtain ⟨valid,_,all⟩ := accepted ok
  obtain ⟨id,q,tag,permit,safe,matchAll⟩ := issued (all x mem)
  refine ⟨id,q,tag,permit,SpendAudit.originOf valid safe matchAll split tag,?_⟩
  intro j known
  have leak := (SignerTimeline.credentials (events xs) j id 0).1.mp known
  have bad := safe _ (List.take_subset _ _ leak)
  simp [SpendAudit.protectedKey] at bad

/-- No two different committed nonempty invocations can use the same
    credential and signing message, even on disjoint assets or wallets. -/
theorem distinct (ok : accept users s xs allow = true)
    {front middle back : List (Call n)} {y : Call n}
    (split : batches s (inputs xs) = front ++ x :: middle ++ y :: back) :
    message p.sha x ≠ message p.sha y := by
  have unique := (accepted ok).2.1
  rw [split,List.map_append,List.map_append] at unique
  exact (List.nodup_append.mp unique).2.2 _
    (List.mem_append_right _ (by simp)) _ (by simp)

theorem accept_prefix (ok : accept users s (l ++ r) allow = true) :
    accept users s l allow = true := by
  obtain ⟨valid,unique,checks⟩ := accepted ok
  rw [append,List.map_append] at unique
  rw [append] at checks
  simp only [accept,replay,Bool.and_eq_true,decide_eq_true_eq,SignerAudit.replay_eq,
    SignerAudit.accept_iff,List.all_eq_true]
  refine ⟨⟨?_,(List.nodup_append.mp unique).1⟩,?_⟩
  · intro before y after split
    apply valid before y (after ++ r)
    rw [split,List.append_assoc,List.cons_append]
  · intro y mem
    have pass := checks y (List.mem_append_left _ mem)
    rw [show inputs (l ++ r) = inputs l ++ inputs r by simp [inputs]] at pass
    cases tag : y.tag with
    | none => simp [permitted,tag] at pass
    | some pair =>
      obtain ⟨j,q⟩ := pair
      simp only [permitted,tag,List.all_append,Bool.and_eq_true] at pass ⊢
      exact ⟨⟨pass.1.1.1,pass.1.2.1⟩,pass.2⟩

structure Verified (entries : List AssetAccess.Entry) (users : Directory) (s : State n)
    (xs : List (Step p n)) (allow : Permits n) : Prop where
  recorded : MultiSigner.Recorded entries users s xs
  unique : ((batches s (inputs xs)).map (message p.sha)).Nodup
  origin : ∀ l x r t, xs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t → x.inv.ops ≠ [] →
    ∃ k req, x.tag = some (k,req) ∧ allow k req.val = some x.inv.ops ∧
      SpendAudit.Origin k l req ∧ ∀ j, ¬ Before (events xs) j (.key k)
  ordered : expected allow (batches s (inputs xs)) = (journal s xs).map MultiSigner.Row.drop
  closing : AssetReplay.replay s (expected allow (batches s (inputs xs))) = some (ledger s xs)
  backing : Ledger.Backed s → Ledger.Backed (ledger s xs)
  accounts : ∀ a, AssetHistory.Reconciled a s (ledger s xs) (expected allow (batches s (inputs xs)))

theorem sound {entries : List AssetAccess.Entry} (approved : AssetAccess.approved entries)
    (mapped : AssetTrace.Mapped entries (MultiSigner.invocations xs))
    (ok : accept users s xs allow = true) : Verified entries users s xs allow := by
  have exactOps := authorized ok
  have closing : AssetReplay.replay s (expected allow (batches s (inputs xs))) =
      some (ledger s xs) := by
    rw [exactOps]
    exact AssetReplay.reconstruct _ _
  obtain ⟨backed,reconciled⟩ := AssetReplay.reconciles closing
  exact ⟨MultiSigner.recorded approved mapped (accepted ok).1,(accepted ok).2.1,
    fun _ _ _ _ => atCall ok,exactOps.trans (MultiSigner.forget s xs).symm,
    closing,backed,reconciled⟩

theorem independent {q : Population} {ys : List (Step q n)}
    (hashes : p.sha = q.sha) (fields : p.fields = q.fields)
    (observed : inputs xs = inputs ys) :
    accept users s xs allow = accept users s ys allow := by
  rw [accept,accept,hashes,fields,observed]

def Checked (entries : List AssetAccess.Entry) : Prop :=
  ∀ {n : Nat} {p : Population} (users : Directory) (s : State n)
    (xs : List (Step p n)) (allow : Permits n),
    AssetTrace.Mapped entries (MultiSigner.invocations xs) →
    accept users s xs allow = true → ∀ l r, xs = l ++ r → Verified entries users s l allow

theorem checked {entries : List AssetAccess.Entry} (approved : AssetAccess.approved entries) :
    Checked entries := by
  intro n p users s xs allow mapped ok l r split
  subst xs
  apply sound approved _ (accept_prefix ok)
  intro x mem
  apply mapped x
  simp only [MultiSigner.invocations,List.filterMap_append]
  exact List.mem_append_left _ mem

end SoraSwap.EffectAudit
