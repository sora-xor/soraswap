/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetAlignment

/-! Two executions can differ arbitrarily on indexed observations outside
    the reviewed tickets, addresses and positions. Public configuration,
    identifiers and scales are fixed. Neither acceptance nor rejection of
    a review reveals those other observations. -/
namespace SoraSwap.AmountPrivacy
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open AssetPath (Rule Site)
open AssetBinding (Binding)
open AssetAlignment (alignFrom review)
open AssetPermit (Approval)
open AssetFrame (Frame)

variable {n : Nat} {ρ τ : Resolution n} {t : Ticket} {i : Nat} {ss : List Site}
  {fs : List AssetBinding.Function}

/-- Copy only the two position-indexed observation tables. -/
def replace (ρ τ : Resolution n) : Resolution n :=
  { ρ with storage := { ρ.storage with
      observed := τ.storage.observed
      amountAt := τ.storage.amountAt } }

def Agrees (ρ τ : Resolution n) (t : Ticket) (i : Nat) : Prop :=
  (∀ name key, ρ.storage.amountAt t t.address name key i = τ.storage.amountAt t t.address name key i) ∧
  (∀ name, ρ.storage.observed t t.address name i = τ.storage.observed t t.address name i)

theorem context (ρ τ : Resolution n) (t : Ticket) (f : Frame) :
    AssetFrame.context ρ t f = AssetFrame.context (replace ρ τ) t f := by
  suffices ∀ cs ctx owner, AssetFrame.follow ρ.storage ctx owner cs =
      AssetFrame.follow (replace ρ τ).storage ctx owner cs from this _ _ _
  intro cs
  induction cs with
  | nil => intros; rfl
  | cons c cs ih =>
    intro ctx owner
    simp only [AssetFrame.follow,ih]
    rfl

theorem principal (same : Agrees ρ τ t i) (src : AssetPrincipal.Source) :
    AssetPrincipal.read ρ t i src = AssetPrincipal.read (replace ρ τ) t i src := by
  cases src with
  | argument _ ty => cases ty <;> rfl
  | signer => rfl
  | scalar f s =>
    simp only [AssetPrincipal.read,AssetState.read,context ρ τ t f]
    rfl
  | choice f c =>
    simp only [AssetPrincipal.read,AssetChoice.read,AssetFrame.address,context ρ τ t f]
    rfl
  | mapped f r =>
    have key : MapRead.lookupKey ρ t t.address i r.key =
        MapRead.lookupKey (replace ρ τ) t t.address i r.key := by
      cases r.key <;> first | rfl | exact same.2 _
    simp only [AssetPrincipal.read,MapRead.evaluate,context ρ τ t f,key]
    rfl

theorem line (same : Agrees ρ τ t i) (b : Binding) (o : Ledger.Op n) :
    AssetPrincipal.check ρ t b i o = AssetPrincipal.check (replace ρ τ) t b i o ∧
    AmountBinding.check ρ t b i o = AmountBinding.check (replace ρ τ) t b i o := by
  exact ⟨by simp only [AssetPrincipal.check,principal same],
    AmountBinding.check_congr (τ := replace ρ τ) rfl same.1 same.2⟩

theorem aligned (ops : List (Ledger.Op n))
    (same : ∀ j, i ≤ j → j < i + ss.length → Agrees ρ τ t j) :
    alignFrom fs ρ t i ss ops = alignFrom fs (replace ρ τ) t i ss ops := by
  induction ss generalizing i ops with
  | nil => cases ops <;> rfl
  | cons s ss ih =>
    cases ops with
    | nil => rfl
    | cons o ops =>
      have here := same i (by omega) (by simp)
      have tail := ih (i := i+1) ops (fun j l h => same j (by omega) (by simp; omega))
      have args (b : Binding) :
          AssetOperands.check ρ t b o = AssetOperands.check (replace ρ τ) t b o := by rfl
      simp only [alignFrom,args,fun b => (line here b o).1,fun b => (line here b o).2,tail]

variable {network : CanonicalRequest.Bytes} {users : MultiSigner.Directory}
  {sigs : List AssetABI.Signature} {table : List Rule} {word : Ticket → List Site}

theorem align (same : ∀ j, j < ss.length → Agrees ρ τ t j) :
    AssetAlignment.align fs ρ t ss = AssetAlignment.align fs (replace ρ τ) t ss := by
  funext ops
  unfold AssetAlignment.align
  have consistent : AmountConsistency.accepts fs ρ t ss ops =
      AmountConsistency.accepts fs (replace ρ τ) t ss ops :=
    AmountConsistency.accepts_congr rfl rfl rfl rfl (fun _ => rfl) (fun j h => (same j h).1)
  rw [consistent]
  exact congrArg (fun b => b && _ && _) (aligned ops (fun j _ h => same j (by simpa using h)))

theorem decision {a : Approval n}
    (same : ∀ j, j < (word a.ticket).length → Agrees ρ τ a.ticket j) :
    review network users sigs ρ table fs word a =
    review network users sigs (replace ρ τ) table fs word a := by
  have compile : AssetPermit.compile network users sigs ρ a =
      AssetPermit.compile network users sigs (replace ρ τ) a := by rfl
  simp only [review,compile,align same]

theorem book {xs : List (Approval n)}
    (same : ∀ a ∈ xs, ∀ j, j < (word a.ticket).length → Agrees ρ τ a.ticket j) :
    xs.all (review network users sigs ρ table fs word) =
    xs.all (review network users sigs (replace ρ τ) table fs word) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.all_cons,List.all_cons,decision (same a List.mem_cons_self),
      ih (fun b hb => same b (List.mem_cons_of_mem _ hb))]

end SoraSwap.AmountPrivacy
