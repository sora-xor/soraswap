/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StateCell
import SoraSwap.StateOpening

/-!
Authenticate one complete, initialized n3x scalar snapshot. Require
the declared schema, exact path order, presence and typed projection
at every location under one signed instance address.
-/
namespace SoraSwap.CodeC10HubLayout
open StatePoint (Proof Store read commitment)
open StateRoot (Bytes Word)
open StateCell (Codec Slot base project)
open StateJournal (Image verified opening ConflictAt)
open AssetValues (Value)
open AssetABI (Kind)

abbrev Field := String × Kind
def owner := "n3x.n3x_hub"

def fields : List Field :=
  [("HubInitialized",.integer),("HubOwner",.account),
   ("UsdtAsset",.asset),("UsdcAsset",.asset),("KusdAsset",.asset),("N3xAsset",.asset),
   ("VaultAccount",.account),("BasketUsdt",.quantity),("BasketUsdc",.quantity),
   ("BasketKusd",.quantity),("TotalN3x",.quantity),("MintFeeBps",.integer),
   ("RedeemFeeBps",.integer),("MintFeesAccrued",.quantity),("RedeemFeesAccrued",.quantity),
   ("FeeReserveUsdt",.quantity),("FeeReserveUsdc",.quantity),("FeeReserveKusd",.quantity),
   ("TargetUsdtBps",.integer),("TargetUsdcBps",.integer),("TargetKusdBps",.integer),
   ("TargetToleranceBps",.integer)]

def slot (f : Field) : Slot := ⟨⟨f.1,none,.scalar f.2⟩,0,"",f.2⟩

theorem declared :
    fields.length = 22 ∧ fields.map slot = StateCell.slots owner ∧
    (fields.map Prod.fst).Nodup ∧
    (fields.all fun f => decide (StateCell.select owner f.1 none = some (slot f))) = true := by
  decide +kernel

def paths (address : String) := fields.map fun f => base address f.1

def cells (c : Codec) (address : String) (db : Image) : List Field → Option (List Value)
  | [] => some []
  | f::fs => do
    let raw ← db (base address f.1)
    let v ← project c (slot f) raw
    return v :: (← cells c address db fs)

def sparse (ps : List Proof) : Image := fun path => (opening ps path).join

def load (c : Codec) (address : String) (root : Word) (ps : List Proof) := do
  guard (ps.map Proof.path = paths address ∧ (paths address).Nodup ∧ verified root ps)
  cells c address (sparse ps) fields

structure Trust (db : Store) (ps : List Proof) : Prop where
  fits : StatePoint.size db < 2^64
  safe : ¬ ConflictAt db ps

variable {c : Codec} {address : String} {ps : List Proof} {db : Store} {fs : List Field}
  {xs : List Value} {s u : Image}

theorem preserve (ok : cells c address s fs = some xs)
    (eq : ∀ f ∈ fs, ∀ raw, s (base address f.1) = some raw → u (base address f.1) = some raw) :
    cells c address u fs = some xs := by
  induction fs generalizing xs with
  | nil => exact ok
  | cons f fs ih =>
    simp only [cells,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨bytes,h,v,p,ys,tail,rfl⟩ := ok
    have more := ih tail (fun f mem => eq f (List.mem_cons_of_mem _ mem))
    simp [cells,eq f List.mem_cons_self bytes h,p,more]

theorem entries (ok : cells c address s fs = some xs) :
    ∀ f ∈ fs, ∃ v ∈ xs, ∃ raw, s (base address f.1) = some raw ∧
      project c (slot f) raw = some v := by
  induction fs generalizing xs with
  | nil => simp
  | cons f fs ih =>
    simp only [cells,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨bytes,h,v,p,ys,tail,rfl⟩ := ok
    intro g mem
    rcases List.mem_cons.mp mem with rfl|more
    · exact ⟨v,List.mem_cons_self,bytes,h,p⟩
    · obtain ⟨w,seen,rhs⟩ := ih tail g more
      exact ⟨w,List.mem_cons_of_mem _ seen,rhs⟩

structure Bound (c : Codec) (address : String) (db : Store) (ps : List Proof)
    (xs : List Value) : Prop where
  order : ps.map Proof.path = paths address
  unique : (ps.map Proof.path).Nodup
  count : ps.length = 22
  present : ∀ f ∈ fields, ∃ raw, sparse ps (base address f.1) = some raw ∧
    read db (base address f.1) = some raw
  decoded : cells c address (read db) fields = some xs

theorem bound (trust : Trust db ps) (ok : load c address (commitment db) ps = some xs) :
    Bound c address db ps xs := by
  simp only [load,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,accept,done⟩ := ok
  simp [guard] at accept
  obtain ⟨order,unique,checked⟩ := accept
  have actual (path : Bytes) (v : Bytes) (hit : sparse ps path = some v) :
      read db path = some v := by
    apply StateJournal.opened trust.fits checked trust.safe
    unfold sparse at hit
    cases h : opening ps path <;> simp [h] at hit ⊢
    exact hit
  have count := congrArg List.length order
  simp only [paths,List.length_map,declared.1] at count
  refine ⟨order,order.symm ▸ unique,count,?_,preserve done (fun f _ => actual _)⟩
  intro f mem
  obtain ⟨_,_,raw,hit,_⟩ := entries done f mem
  exact ⟨raw,hit,actual _ _ hit⟩

end SoraSwap.CodeC10HubLayout
