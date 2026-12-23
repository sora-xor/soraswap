/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFrames
import SoraSwap.CodeUser

/-!
The four private calls between the N3x authority reads and the writes.
Their destinations, spill code and local edges are checked on the same
bytes as the alias proof. The caller may choose any initial register
contents and arbitrary changes consistent with isolated cell reads.
-/
namespace SoraSwap.CodeReturns
open CodeFlow (Text instruction fetch)
open CodeAlias (group Machine bank)
open CodePolicy (Loaded number)
open CodeImage (text Root)
open CodePassage (History previous)
open CodeUser (Plan Matches aliases normalized pending)
open CodeOrigin (start stop term)
open CodeDelivery (Reads Sale Preserves observe expected)
open CodeSelection (Algebra eval)

def plans (r d : Nat) : CodeSpill.Plan :=
  match d with
  | 63 => if r = 23 then ⟨63,99,99,66,96,31,24⟩ else ⟨63,99,99,0,0,0,0⟩
  | 2821 => ⟨2821,3073,3073,2833,3068,31,88⟩
  | 2038 => ⟨2038,2532,2481,2050,2474,27,136⟩
  | _ => ⟨0,0,0,0,0,0,0⟩

def reviewed (x : Loaded) (p : Plan) := group x p.capture p.reg p.stops

def calls (t : Text) (g : CodeAlias.Group) :=
  g.calls.all fun pair =>
    let (i,d) := pair
    let plan := plans g.alias d
    decide (instruction t i = .call d) && !CodeAlias.writes (fetch t i) g.alias &&
      plan.entry == d && CodeSpill.check t plan g.alias

/-- The large deposit helper forms the same auxiliary base for each
    access, using a literal 256 and ADD r27, r31, r26. -/
def bases (x : Loaded) :=
  let t := text x.file
  CodeBinding.scalar x.file 15 == some 256 &&
    fetch t 2049 == 0x311b0780 && fetch t 2473 == 0x30071b80 &&
    [2047,2471].all fun j => fetch t j == 0x351a000f && fetch t (j+1) == 0x011b1f1a

def check (x : Loaded) :=
  (x.file.owner != "n3x.n3x_hub" || bases x) &&
    (CodeUser.plans x.file.owner).all fun p => calls (text x.file) (reviewed x p)

structure All (files : List Loaded) : Prop where
  groups : ∀ x ∈ files, ∀ p ∈ CodeUser.plans x.file.owner,
    CodeFrames.Checked (text x.file) (reviewed x p) (plans p.reg)
  offset : ∀ x ∈ files, x.file.owner = "n3x.n3x_hub" → bases x = true

variable {files : List Loaded} {x : Loaded} {c : CodeCatalog.Card}
  {r : Root} {stack xs : List Nat} {p : Plan}

theorem verified (h : files.all check = true) : All files := by
  simp only [List.all_eq_true,check,Bool.and_eq_true] at h
  constructor
  · intro y mem q found
    have ok := (h y mem).2 q found
    simp only [calls,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      Bool.not_eq_true',beq_iff_eq] at ok
    constructor
    · intro i d registered
      have test := ok (i,d) registered
      exact ⟨test.1.2,CodeSpill.checked test.2⟩
    · exact fun i d registered => (ok (i,d) registered).1.1
  · intro y mem owner
    simpa [owner] using (h y mem).1

def Isolated {α : Type} (x : Loaded) (p : Plan) (m : Machine α) (before : List Nat) :=
  CodeFrames.Reads (text x.file) (reviewed x p) (plans p.reg) m before

theorem authority {α : Type} (ok : All files) (member : x ∈ files) (hit : Matches x c p)
    (root : r ∈ x.directory)
    (path : History (text x.file) (r.address / 4) ⟨start c,stack⟩ xs)
    {m : Machine α} (cells : Isolated x p m xs) :
    bank (text x.file) m xs p.reg = m.authority := by
  have prior := CodeFrames.history (ok.groups x member p hit.reviewed) path cells
  exact (CodeUser.selection hit root path).2 α m prior.1

/-- Specialize delivery to the physical alias sites without a return
    equation. The host and register interpretation remain explicit. -/
theorem site (ok : All files) (users : CodeUser.All files) (member : x ∈ files)
    (bound : CodeOrigins.Bound x c) (uses : aliases c ≠ []) (root : r ∈ x.directory)
    (path : History (text x.file) (r.address / 4) ⟨c.pc,stack⟩ xs) :
    ∃ p before saved, Matches x c p ∧
      xs = previous c.pc (CodePublish.width (number c.op)) ++
        (previous (stop c) c.count ++ before) ∧
      History (text x.file) (r.address / 4) ⟨start c,saved⟩ before ∧
      ∀ (α β : Type) (m : Machine α) (a : Algebra α) (pub : CodePublish.Primitives α)
        (view : α → β) (source : String → β),
        Isolated x p m before →
        a.reg = bank (text x.file) m before → a.authority = m.authority →
        Reads x.file a view (normalized source) →
        (∀ arg ∈ pending c, view (eval a (term arg.2)) = source arg.1) →
        Sale c pub view (normalized source) → Preserves c a pub view →
        observe x.file c a pub view = some (expected c (view a.zero) (normalized source)) := by
  obtain ⟨q,before,stk,hit,split,prior,_,deliver⟩ :=
    CodeUser.site users member bound uses root path
  refine ⟨q,before,stk,hit,split,prior,?_⟩
  intro α β m a pub view source cells
  exact deliver α β m a pub view source
    (CodeFrames.history (ok.groups x member q hit.reviewed) prior cells).1

end SoraSwap.CodeReturns
