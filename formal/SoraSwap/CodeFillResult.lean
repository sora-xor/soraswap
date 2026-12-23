/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFillRun

/-!
A single unusable fee row anywhere in the list prevents publication.
For a funded swap all rows run, in order, and their final effect equals
the bin and fee update. The proof allows repeated keys in the list.
-/
namespace SoraSwap.CodeFillResult
open CodeImage (File)
open CodeFillImage (Verified)
open CodeFillRun (Result process execute prepend)
open CodeFillCredit (Ready step)
open FillReader (reads Reg)
open FillHeap (Allocated Represents Heap)
open SwapExecution (Write)
open SwapFees (Inventory)

def addresses (b : Nat) : Nat → Nat → List Nat
  | _,0 => []
  | i,n+1 => reads b i ++ addresses b (i+1) n

def expected (d : Bool) (b i : Nat) (k : Int) (s : Inventory) (ws : List Write) : Result :=
  ⟨FillBuffer.cursor k ws,fun j => SwapFees.replay d j ws (s j),ws,addresses b i ws.length⟩

def Funded (d : Bool) (s : Inventory) (ws : List Write) := ∀ w ∈ ws, Ready d w s

variable {d : Bool} {s u : Inventory} {ws : List Write} {w : Write}
  {f : File} {b : Nat} {r : Reg} {m : Heap} {z : Result}

theorem stable (ok : step d w s = some u) : Funded d u ws ↔ Funded d s ws := by
  simp only [Funded,Ready,(CodeFillCredit.preserved ok _ _).1]

theorem post (b i : Nat) (k : Int) (ok : step d w s = some u) :
    prepend w (reads b i) (expected d b (i+1) w.key u ws) = expected d b i k s (w::ws) := by
  obtain ⟨_,rfl⟩ := CodeFillCredit.success.mp ok
  rfl

theorem exact (b i : Nat) (k : Int) : process d b i k s ws = some z ↔
    Funded d s ws ∧ z = expected d b i k s ws := by
  induction ws generalizing i k s z with
  | nil => simp [process,Funded,expected,eq_comm,addresses,FillBuffer.cursor,SwapFees.replay]
  | cons first tail ih =>
    have funds : Funded d s (first::tail) ↔ Ready d first s ∧ Funded d s tail := by
      simp [Funded]
    rw [process,funds]
    constructor
    · intro run
      obtain ⟨v,one,next⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨last,rest,done⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨all,rfl⟩ := (ih _ _).mp rest
      exact ⟨⟨(CodeFillCredit.success.mp one).1,(stable one).mp all⟩,
        (Option.some.inj done).symm.trans (post _ _ _ one)⟩
    · rintro ⟨⟨live,other⟩,rfl⟩
      have one := CodeFillCredit.refines live
      have rest := (ih (i+1) first.key).mpr ⟨(stable one).mpr other,rfl⟩
      simp only [one,Option.bind_eq_bind,Option.bind_some,rest,post _ _ k one]
      rfl

theorem accepted (ok : Verified f) (region : Allocated b) (ptr : r 6 = .raw b)
    (rep : Represents b m ws) (k : Int) :
    execute f d m r k s = some z ↔ Funded d s ws ∧ z = expected d b 0 k s ws := by
  rw [CodeFillRun.readback ok region ptr rep,CodeFillResult.exact]

theorem denied (ok : Verified f) (region : Allocated b) (ptr : r 6 = .raw b)
    (rep : Represents b m ws) (k : Int) :
    execute f d m r k s = none ↔ ∃ w ∈ ws, w.fee ≠ 0 ∧ (s w.key d).total = 0 := by
  constructor
  · intro fail
    have missing : ¬ Funded d s ws := by
      intro funds
      have ok' := (accepted ok region ptr rep k).mpr ⟨funds,rfl⟩
      rw [fail] at ok'
      contradiction
    simpa [Funded,Ready] using missing
  · rintro ⟨w,hit,fee,zero⟩
    cases paid : execute f d m r k s with
    | none => rfl
    | some z =>
      have charged := ((accepted ok region ptr rep k).mp paid).1 w hit
      simp [Ready,fee,zero] at charged

end SoraSwap.CodeFillResult
