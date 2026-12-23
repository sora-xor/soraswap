/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSale

/-!
Factor the two asset instructions through three fields of the entry
table, the factory account read and the three fixed registration words.
The same asset must appear in both frames. A successful execution of
the registration alone need not imply that the mint is reached.
-/
namespace SoraSwap.CodeSaleIssue
open CodeImage (Root text)
open CodePassage (History)
open CodePolicy (Loaded)
open CodeOrigins (Bound)
open CodeSale (registration issuance window afterRegister Verified)
open CodeSaleFlow (Origin)
open CodeSaleWords (Field Changes index replay)
open CodeDelivery (Preserves observe)
open CodeSelection (Algebra)
open CodePublish (Primitives)

variable {α β γ : Type} {x : Loaded} {root : Root} {prior stack : List Nat}
  {entry : Nat}

/-- The table and the later factory read have independent interpretations.
    The initial contents of every possible spill slot are unconstrained. -/
structure Run (α β : Type) where
  input : Algebra α
  later : Algebra α
  cells : Nat → α
  change : Changes α
  register : Primitives α
  mint : Primitives α
  view : α → β

def field (r : Run α β) (k : Field) :=
  r.input.load (r.input.reg 10) (8 * index k)

def account (r : Run α β) :=
  r.later.load (r.later.unpack (r.later.literal 33) (r.later.read (r.later.literal 32))) 8

def atSite (x : Loaded) (r : Run α β) (before : List Nat) : Algebra α :=
  { r.later with reg := (replay (text x.file) r.input r.cells r.change before).reg }

def registrationArgs (r : Run α β) :=
  [field r .asset, r.register.literal 99, r.register.number 29,
    r.register.number 1, field r .domain].map r.view

def mintArgs (r : Run α β) :=
  [account r,field r .asset,field r .supply].map r.view

def projected (r : Run α β) := (registrationArgs r,mintArgs r)

def observed (x : Loaded) (before : List Nat) (r : Run α β) :=
  (observe x.file registration (atSite x r before) r.register r.view,
   observe x.file issuance (atSite x r (afterRegister before)) r.mint r.view)

def Keeps (x : Loaded) (before : List Nat) (r : Run α β) :=
  Preserves registration (atSite x r before) r.register r.view ∧
    Preserves issuance (atSite x r (afterRegister before)) r.mint r.view

theorem register (reg : Bound x registration)
    (seen : Origin (text x.file) entry ⟨4549,stack⟩ prior)
    (r : Run α β) (keep : Preserves registration (atSite x r prior) r.register r.view) :
    observe x.file registration (atSite x r prior) r.register r.view =
      some (registrationArgs r) := by
  have domain : (atSite x r prior).reg 23 = field r .domain :=
    seen.2.2.2 α r.input r.cells r.change .domain _ rfl
  have asset : (atSite x r prior).reg 9 = field r .asset :=
    seen.2.2.2 α r.input r.cells r.change .asset _ rfl
  obtain ⟨regs,prep,vals⟩ := reg.delivery.selection.operands _ (atSite x r prior)
  have result := CodeIsolation.delivered (x := x) (a := ⟨r.register,regs,r.view⟩)
    reg.delivery.publication (by unfold CodeIsolation.Keeps; dsimp; rw [vals]; exact keep)
  simp only [observe,CodeDelivery.release,prep,Option.bind_eq_bind,Option.bind_some]
  change [regs 9,regs 23] = [(atSite x r prior).reg 9,(atSite x r prior).reg 23] at vals
  rw [domain,asset] at vals
  obtain ⟨id,rest⟩ := List.cons.inj vals
  exact result.trans (by simp [registrationArgs,CodePublish.original,registration,
    CodePolicy.number,id,(List.cons.inj rest).1])

theorem mint (site : Bound x issuance)
    (seen : Origin (text x.file) entry ⟨4563,stack⟩ prior)
    (r : Run α β) (keep : Preserves issuance (atSite x r prior) r.mint r.view) :
    observe x.file issuance (atSite x r prior) r.mint r.view =
      some (mintArgs r) := by
  have supply : (atSite x r prior).reg 6 = field r .supply :=
    seen.2.2.2 α r.input r.cells r.change .supply _ rfl
  have asset : (atSite x r prior).reg 9 = field r .asset :=
    seen.2.2.2 α r.input r.cells r.change .asset _ rfl
  obtain ⟨regs,prep,vals⟩ := site.delivery.selection.operands _ (atSite x r prior)
  have result := CodeIsolation.delivered (x := x) (a := ⟨r.mint,regs,r.view⟩)
    site.delivery.publication (by unfold CodeIsolation.Keeps; dsimp; rw [vals]; exact keep)
  simp only [observe,CodeDelivery.release,prep,Option.bind_eq_bind,Option.bind_some]
  change [regs 10,regs 11,regs 12] =
    [account r,(atSite x r prior).reg 9,(atSite x r prior).reg 6] at vals
  rw [supply,asset] at vals
  exact result.trans (by change some ([regs 10,regs 11,regs 12].map r.view) = _; rw [vals]; rfl)

/-- If the physical mint is reached, the history includes the physical
    registration with no other call between them. The interpreter may
    change every otherwise unspecified host or register result. -/
theorem issued (ok : Verified x) (reg : Bound x registration) (site : Bound x issuance)
    (member : root ∈ x.directory)
    (path : History (text x.file) (root.address / 4) ⟨issuance.pc,stack⟩ prior) :
    ∃ before, prior = window issuance (afterRegister before) ∧ root.method = CodeSale.method ∧
      History (text x.file) (root.address / 4) ⟨registration.pc,[]⟩ (window registration before) ∧
      ∀ (α β : Type) (r : Run α β), Keeps x before r →
        observed x before r = (some (registrationArgs r),some (mintArgs r)) := by
  obtain ⟨before,_,_,split,name,history,first,second⟩ := CodeSale.sequence ok reg site member path
  exact ⟨before,split,name,history,fun _ _ r keep =>
    Prod.ext (register reg first r keep.1) (mint site second r keep.2)⟩

/-- A run may have an arbitrary entry environment, intermediate writes,
    spill slots and later state. The pair of frames reveals exactly the
    interpreted selected words, including the registration constants. -/
def Complete (x : Loaded) (before : List Nat) (r : Run α β) :=
  Keeps x before r ∧ ∃ root ∈ x.directory, ∃ stack,
    History (text x.file) (root.address / 4) ⟨issuance.pc,stack⟩
      (window issuance (afterRegister before))

theorem complete (ok : Verified x) (reg : Bound x registration) (site : Bound x issuance)
    (r : Run α β) (seen : Complete x prior r) :
    observed x prior r = (some (registrationArgs r),some (mintArgs r)) := by
  obtain ⟨keep,root,member,_,path⟩ := seen
  obtain ⟨before,eq,_,_,delivery⟩ := issued ok reg site member path
  simp only [window,afterRegister,List.append_cancel_left_eq,List.cons.injEq,true_and] at eq
  exact eq.symm ▸ delivery α β r (eq ▸ keep)

theorem exposure {other : List Nat} (ok : Verified x) (reg : Bound x registration)
    (site : Bound x issuance) (r : Run α β) (s : Run γ β)
    (left : Complete x prior r) (right : Complete x other s) :
    observed x prior r = observed x other s ↔ projected r = projected s := by
  rw [complete ok reg site r left,complete ok reg site s right]
  simp [projected]

end SoraSwap.CodeSaleIssue
