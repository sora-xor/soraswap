/- SPDX-License-Identifier: Apache-2.0 -/
import NativePolicy

/-!
Data needed by the signed offline decision, assuming a trusted local
projection of host execution. Failed invocations still participate in
the signer timeline. Their uncommitted operations never enter permits.
-/
namespace SoraSwap.NativeInput

open CanonicalRequest (Request)
open MultiSigner (Call Tag Directory)
open SignerAudit (Hashes Decoders Input)
open EffectAudit (Permits batches message permitted)
open AssetAccess (Entry)

inductive Notice (n : Nat) where
  | release (k : Nat) (r : Request) (browser : Bool)
  | exposure (k : Nat)
  | invoke (e : Entry) (tag : Option Tag) (posted : List (Ledger.Op n))

variable {n : Nat} {s : Ledger.State n} {ys : List (Input n)}

def capture (s : Ledger.State n) : List (Input n) → List (Notice n)
  | [] => []
  | .release k r browser :: rest => .release k r browser :: capture s rest
  | .exposure k :: rest => .exposure k :: capture s rest
  | .invoke x :: rest =>
    match Ledger.run x.inv.auth s x.inv.ops with
    | none => .invoke x.inv.entry x.tag [] :: capture s rest
    | some t => .invoke x.inv.entry x.tag x.inv.ops :: capture t rest

/-- Only the tag and entry of each invocation are used for timing. -/
def Notice.timing : Notice n → Input n
  | .release k r browser => .release k r browser
  | .exposure k => .exposure k
  | .invoke e tag _ => .invoke ⟨⟨e,fun _ _ => false,[]⟩,tag⟩

def Notice.payment : Notice n → Option (Call n)
  | .invoke e tag ops =>
    if ops.isEmpty then none else some ⟨⟨e,fun _ _ => false,ops⟩,tag⟩
  | _ => none

def eraseAdmission (x : Call n) : Call n := ⟨⟨x.inv.entry,fun _ _ => false,x.inv.ops⟩,x.tag⟩

theorem payments (s : Ledger.State n) (ys : List (Input n)) :
    (capture s ys).filterMap Notice.payment = (batches s ys).map eraseAdmission := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | invoke x =>
      rw [capture,batches]
      cases Ledger.run x.inv.auth s x.inv.ops with
      | none => exact ih s
      | some t =>
        cases h : x.inv.ops.isEmpty <;>
          simp only [List.filterMap_cons,Notice.payment,h,Bool.false_eq_true,ite_false,ite_true,
            List.map_cons,eraseAdmission,ih t]
    | _ => exact ih s

theorem timeline {α : Type} (f : Input n → Option α)
    (uses : ∀ x : Call n, f (.invoke ⟨⟨x.inv.entry,fun _ _ => false,[]⟩,x.tag⟩) = f (.invoke x))
    (s : Ledger.State n) (ys : List (Input n)) :
    ((capture s ys).map Notice.timing).filterMap f = ys.filterMap f := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | invoke x =>
      rw [capture]
      cases Ledger.run x.inv.auth s x.inv.ops <;>
        simp only [List.map_cons,List.filterMap_cons,Notice.timing,uses,ih]
    | _ => simp only [capture,List.map_cons,List.filterMap_cons,Notice.timing,ih]

theorem timing (sha : Hashes) (fields : Decoders) (users : Directory)
    (s : Ledger.State n) (ys : List (Input n)) :
    SignerAudit.replay sha fields users ((capture s ys).map Notice.timing) =
      SignerAudit.replay sha fields users ys := by
  unfold SignerAudit.replay
  congr 1
  · congr 1
    exact timeline _ (fun _ => rfl) s ys
  · funext k
    congr 2
    exact timeline _ (fun _ => rfl) s ys

theorem flags (f : Input n → Bool) (uses : ∀ x : Call n, f (.invoke x) = true)
    (s : Ledger.State n) (ys : List (Input n)) :
    ((capture s ys).map Notice.timing).all f = ys.all f := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | invoke x =>
      rw [capture]
      cases Ledger.run x.inv.auth s x.inv.ops <;>
        simp only [List.map_cons,List.all_cons,Notice.timing,uses,ih]
    | _ => simp only [capture,List.map_cons,List.all_cons,Notice.timing,ih]

theorem permit (sha : Hashes) (allow : Permits n) (s : Ledger.State n) (ys : List (Input n))
    (x : Call n) :
    permitted sha ((capture s ys).map Notice.timing) allow (eraseAdmission x) =
      permitted sha ys allow x := by
  unfold permitted
  simp only [eraseAdmission]
  cases x.tag with
  | none => rfl
  | some pair =>
    obtain ⟨k,r⟩ := pair
    dsimp only
    rw [flags (SpendAudit.unexposed k) (fun _ => rfl),flags (SpendAudit.consistent sha k r.val)
      (fun _ => rfl)]
    rfl

def replay (sha : Hashes) (fields : Decoders) (users : Directory)
    (notices : List (Notice n)) (allow : Permits n) : Bool :=
  let bs := notices.filterMap Notice.payment
  let inputs := notices.map Notice.timing
  SignerAudit.replay sha fields users inputs && decide (bs.map (message sha)).Nodup &&
    bs.all (permitted sha inputs allow)

def journal (allow : Permits n) (ns : List (Notice n)) :=
  EffectAudit.expected allow (ns.filterMap Notice.payment)

theorem replay_eq (sha : Hashes) (fields : Decoders) (users : Directory)
    (s : Ledger.State n) (ys : List (Input n)) (allow : Permits n) :
    replay sha fields users (capture s ys) allow = EffectAudit.replay sha fields users s ys allow := by
  simp only [replay,EffectAudit.replay,timing,payments,List.map_map,List.all_map]
  have eq : (permitted sha ((capture s ys).map Notice.timing) allow) ∘ eraseAdmission =
      permitted sha ys allow := funext (permit sha allow s ys)
  rw [eq]
  rfl

theorem journal_eq (allow : Permits n) (s : Ledger.State n) (ys : List (Input n)) :
    journal allow (capture s ys) = EffectAudit.expected allow (batches s ys) := by
  rw [journal,payments]
  unfold EffectAudit.expected
  rw [List.flatMap_map]
  rfl

/-- Neither a failed operation list nor a change in its admission
    function is visible once the same tagged invocation has failed. -/
theorem failure (x y : Call n) (sameEntry : x.inv.entry = y.inv.entry) (sameTag : x.tag = y.tag)
    (first : Ledger.run x.inv.auth s x.inv.ops = none)
    (second : Ledger.run y.inv.auth s y.inv.ops = none) :
    capture s (.invoke x :: ys) = capture s (.invoke y :: ys) := by
  rw [capture,capture,first,second,sameEntry,sameTag]

end SoraSwap.NativeInput
