/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SiteCandidates
import SoraSwap.SiteInventory
import SoraSwap.PathInventory

/-!
A single surviving payment list is enough to recover the price without
being told which projected branch ran. Reject an empty set and any
conflicting answers. A valid empty payment list is a distinct result.
-/
namespace SoraSwap.SiteAgreement
open SiteCandidates (Context candidates forget price)
open CanonicalRequest (Request)
open AssetIntent (Ticket)
open AssetPath (Site Rule kinds)
open Ledger (Op)
open SourceBatch (Inputs predict)

variable {n : Nat} {e : Context n} {env : Inputs n} {k : Nat} {q : Request}
  {ops other : List (Op n)} {t : Ticket} {r : Rule} {u v : List Site}
  {shape : List AssetAccess.Op}

def single {α : Type} : List α → Option α
  | [x] => some x
  | _ => none

theorem single_iff {α : Type} {xs : List α} {x : α} (nd : xs.Nodup) :
    single xs = some x ↔ x ∈ xs ∧ ∀ y ∈ xs, y = x := by
  cases xs with
  | nil => simp [single]
  | cons a more =>
    cases more with
    | nil => simp [single,eq_comm]
    | cons b tail =>
      have diff : a ≠ b := fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])
      simp only [single,reduceCtorEq,false_iff]
      exact fun h => diff ((h.2 a List.mem_cons_self).trans
        (h.2 b (List.mem_cons_of_mem _ List.mem_cons_self)).symm)

def recover (e : Context n) (k : Nat) (q : Request) :=
  single (candidates e k q)

def matching (e : Context n) (k : Nat) (q : Request) (shape : List AssetAccess.Op) :=
  (candidates e k q).filter fun xs => decide (kinds xs = shape)

def reconstruct (e : Context n) (k : Nat) (q : Request) (shape : List AssetAccess.Op) :=
  single (matching e k q shape)

theorem recover_iff :
    recover e k q = some ops ↔
      (∃ input : Inputs n, forget input = e ∧ predict input k q = some ops) ∧
      ∀ input : Inputs n, forget input = e → ∀ xs, predict input k q = some xs → xs = ops := by
  rw [recover,single_iff (SiteCandidates.distinct ..),SiteCandidates.range]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro all input rfl xs ok
    exact all xs (SiteCandidates.included ok)
  intro all xs mem
  obtain ⟨input,eq,ok⟩ := SiteCandidates.range.mp mem
  exact all input eq xs ok

theorem matching_iff :
    ops ∈ matching e k q shape ↔ kinds ops = shape ∧
      ∃ input : Inputs n, forget input = e ∧ predict input k q = some ops := by
  rw [matching,List.mem_filter,decide_eq_true_eq,SiteCandidates.range,and_comm]

theorem reconstruct_iff :
    reconstruct e k q shape = some ops ↔
      (kinds ops = shape ∧ ∃ input : Inputs n, forget input = e ∧ predict input k q = some ops) ∧
      ∀ input : Inputs n, forget input = e → ∀ xs, predict input k q = some xs →
        kinds xs = shape → xs = ops := by
  have nd : (matching e k q shape).Nodup :=
    (SiteCandidates.distinct ..).sublist List.filter_sublist
  rw [reconstruct,single_iff nd,matching_iff]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro all input eq xs ok same
    exact all xs (matching_iff.mpr ⟨same,input,eq,ok⟩)
  intro all xs mem
  obtain ⟨same,input,eq,ok⟩ := matching_iff.mp mem
  exact all input eq xs ok same

/-- Given one successful prediction, abstaining on its shape is
    equivalent to the existence of a *different* successful price. -/
theorem conflict (ok : predict env k q = some ops) :
    reconstruct (forget env) k q (kinds ops) = none ↔
      ∃ input : Inputs n, forget input = forget env ∧
        ∃ xs, predict input k q = some xs ∧ kinds xs = kinds ops ∧ xs ≠ ops := by
  have agree : reconstruct (forget env) k q (kinds ops) = some ops ↔
      ∀ input : Inputs n, forget input = forget env → ∀ xs, predict input k q = some xs →
        kinds xs = kinds ops → xs = ops :=
    reconstruct_iff.trans (and_iff_right ⟨rfl,env,rfl,ok⟩)
  have fixed : ∀ xs, reconstruct (forget env) k q (kinds ops) = some xs → xs = ops :=
    fun _ h => ((reconstruct_iff.mp h).2 env rfl _ ok rfl).symm
  constructor
  · intro none
    have no := mt agree.mpr (by rw [none]; simp)
    apply Classical.byContradiction
    intro absent
    apply no
    intro input eq xs hit same
    exact Classical.byContradiction fun diff => absent ⟨input,eq,xs,hit,same,diff⟩
  rintro ⟨input,eq,xs,hit,same,diff⟩
  cases answer : reconstruct (forget env) k q (kinds ops) with
  | none => rfl
  | some result =>
    obtain rfl := fixed _ answer
    exact (diff (agree.mp answer input eq _ hit same)).elim

def quoted (root : String) :=
  root == AmountRoute.root || (SwapIntent.route root).isSome || (N3xIntent.route root).isSome

theorem price_fixed (known : quoted t.signature.root = true) (e : Context n) (u v : List Site) :
    price e t u = price e t v := by
  simp only [price,SourceBatch.quote,Context.atWord]
  split
  · rfl
  rename_i other
  cases swap : SwapIntent.route t.signature.root with
  | some r => rfl
  | none =>
    cases hub : N3xIntent.route t.signature.root with
    | some r => rfl
    | none => simp [quoted,other,swap,hub] at known

theorem quoted_recovery (parsed : SourceValidity.Parsed env k q ops t r)
    (known : quoted t.signature.root = true) : recover (forget env) k q = some ops := by
  have ok := SourceValidity.iff_parsed.mpr ⟨t,r,parsed⟩
  apply (single_iff (SiteCandidates.distinct ..)).mpr
  refine ⟨SiteCandidates.included ok,?_⟩
  intro xs mem
  obtain ⟨w,hit⟩ := SiteCandidates.exact.mp mem
  obtain ⟨ticket,_,seen⟩ := SourceValidity.iff_parsed.mp hit
  have eq : ticket = t := Option.some.inj (seen.restored.symm.trans parsed.restored)
  subst ticket
  exact Option.some.inj (seen.priced.symm.trans
    ((price_fixed known (forget env) w (env.model.word t)).trans
      ((SiteCandidates.price_eq env t).trans parsed.priced)))

def disputed (root : String) (shape : List AssetAccess.Op) :=
  !quoted root && SiteInventory.ambiguous.any fun r => decide (r.1 = root ∧ r.2.1 = shape)

def review (root : String) :=
  !quoted root && SiteInventory.ambiguous.any fun r => decide (r.1 = root)

theorem coverage :
    (PathInventory.writers.filter fun row => !review row.1).length = 72 ∧
    (PathInventory.writers.filter fun row => review row.1).length = 15 ∧
    (PathInventory.writers.filter fun row => quoted row.1).length = 10 := by
  decide +kernel

theorem flagged {root : String} (hit : disputed root shape = true) : review root = true := by
  obtain ⟨ordinary,spec⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨row,inside,checks⟩ := List.any_eq_true.mp spec
  exact Bool.and_eq_true_iff.mpr ⟨ordinary,List.any_eq_true.mpr
    ⟨row,inside,decide_eq_true (of_decide_eq_true checks).1⟩⟩

end SoraSwap.SiteAgreement
