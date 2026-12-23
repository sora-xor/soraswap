/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeReturns

/-!
There is a compatible isolated-cell interpretation for every finite
history, every initial register bank and every host authority. We need
only adjust the designated register on its own load instructions.
-/
namespace SoraSwap.CodeCells
open CodeFlow (Text fetch)
open CodeAlias (Machine Group update writes bank)
open CodeFrames (frames Reads Chosen Plans)
open CodeSpill (loadWord Frame)

variable {α : Type} {m n : Machine α} {t : Text} {ps : Plans}
  {g : Group} {i length : Nat} {xs : List Nat}

structure Prefix (m n : Machine α) (length : Nat) : Prop where
  initial : m.reg = n.reg
  authority : m.authority = n.authority
  change : ∀ k < length, m.change k = n.change k

theorem Prefix.shrink (h : Prefix m n (length+1)) : Prefix m n length :=
  ⟨h.initial,h.authority,fun k lt => h.change k (by omega)⟩

theorem register (h : Prefix m n xs.length) : bank t m xs = bank t n xs := by
  induction xs with
  | nil => exact h.initial
  | cons k prior ih =>
    funext r
    simp only [bank,update,ih h.shrink,h.authority,h.change prior.length (by simp)]

theorem stack (h : Prefix m n xs.length) : frames t g ps m xs = frames t g ps n xs := by
  induction xs with
  | nil => rfl
  | cons k prior ih =>
    rw [frames,frames,ih h.shrink,register (xs := prior) h.shrink]

theorem reads (h : Prefix m n xs.length) (ok : Reads t g ps m xs) : Reads t g ps n xs := by
  induction xs with
  | nil => trivial
  | cons k prior ih =>
    refine ⟨ih h.shrink ok.1,?_⟩
    intro f fs eq mem _ atPC load v cell
    rw [← register h]
    exact ok.2 f fs ((stack (xs := prior) h.shrink).trans eq) mem atPC load v cell

def target (t : Text) (g : Group) (ps : Plans) (i : Nat) : List (Frame α) → Option α
  | [] => none
  | f :: _ =>
    let p := ps f.tag.target
    if (f.tag.site,f.tag.target) ∈ g.calls ∧ i = p.load ∧ fetch t i = loadWord p g.alias
    then f.cell else none

def set (m : Machine α) (r length i : Nat) (v : Option α) : Machine α :=
  { m with change := fun k pc regs j =>
      if k = length ∧ pc = i ∧ j = r then v.getD (m.change k pc regs j)
      else m.change k pc regs j }

theorem unmodified (r : Nat) (v : Option α) : Prefix m (set m r length i v) length := by
  refine ⟨rfl,rfl,?_⟩
  intro k lt
  simp [set,Nat.ne_of_lt lt]

def Loads (g : Group) (ps : Plans) := ∀ d,
  let w := loadWord (ps d) g.alias
  w >>> 24 = 0x30 ∧ writes w g.alias = true

/-- All changes away from an LD64 into the tracked register agree
    pointwise with the originally supplied machine. -/
def Extends (t : Text) (g : Group) (m n : Machine α) :=
  m.reg = n.reg ∧ m.authority = n.authority ∧
  ∀ k pc regs j, (j ≠ g.alias ∨ (fetch t pc) >>> 24 ≠ 0x30) →
    n.change k pc regs j = m.change k pc regs j

theorem realize (ok : Loads g ps) (m : Machine α) (ys : List Nat) :
    ∃ n, Extends t g m n ∧ Reads t g ps n ys := by
  induction ys with
  | nil => exact ⟨m,⟨rfl,rfl,fun _ _ _ _ _ => rfl⟩,trivial⟩
  | cons pc prior ih =>
    obtain ⟨base,ext,old⟩ := ih
    let fs := frames t g ps base prior
    let v := target t g ps pc fs
    let n := set base g.alias prior.length pc v
    have same : Prefix base n prior.length := unmodified _ _
    refine ⟨n,⟨ext.1,ext.2.1,?_⟩,reads same old,?_⟩
    · intro k j regs r away
      rw [← ext.2.2 k j regs r away]
      simp only [n,set]
      split
      · rename_i hit
        obtain ⟨_,rfl,rfl⟩ := hit
        have tag := away.resolve_left (by simp)
        have miss : v = none := by
          unfold v
          cases fs with
          | nil => rfl
          | cons f rest =>
            rw [target]
            split
            · rename_i matching
              exact False.elim (tag (matching.2.2 ▸ (ok f.tag.target).1))
            · rfl
        rw [miss]; rfl
      · rfl
    · intro f tail current tracked _ hit load word value
      have frame : fs = f :: tail := (stack same).trans current
      have chosen : v = some word := by
        unfold v
        rw [frame,target]
        exact (ite_eq_left_iff.mpr (fun h => False.elim (h ⟨tracked,hit,load⟩))).trans value
      have tag : fetch t pc >>> 24 = 0x30 := by rw [load]; exact (ok f.tag.target).1
      have write : writes (fetch t pc) g.alias = true := by rw [load]; exact (ok f.tag.target).2
      have host : fetch t pc ≠ 0x600000a4 := by
        intro eq
        rw [eq] at tag
        contradiction
      simp [bank,update,write,host,tag,n,set,chosen]

theorem supported (valid : g.alias = 8 ∨ g.alias = 23) :
    Loads g (CodeReturns.plans g.alias) := by
  intro d
  dsimp only
  rcases valid with h | h <;> rw [h] <;> unfold CodeReturns.plans <;> split <;> decide

theorem realizedAuthority {files : List CodePolicy.Loaded} {x : CodePolicy.Loaded}
    {c : CodeCatalog.Card} {p : CodeUser.Plan} {r : CodeImage.Root} {saved : List Nat}
    (ok : CodeReturns.All files) (member : x ∈ files) (hit : CodeUser.Matches x c p)
    (root : r ∈ x.directory)
    (path : CodePassage.History (CodeImage.text x.file) (r.address / 4)
      ⟨CodeOrigin.start c,saved⟩ xs) (m : Machine α) :
    ∃ n, Extends (CodeImage.text x.file) (CodeReturns.reviewed x p) m n ∧
      CodeReturns.Isolated x p n xs ∧ bank (CodeImage.text x.file) n xs p.reg = m.authority := by
  obtain ⟨n,ext,iso⟩ := realize (t := CodeImage.text x.file)
    (supported (g := CodeReturns.reviewed x p) hit.capture.register) m xs
  exact ⟨n,ext,iso,(CodeReturns.authority ok member hit root path iso).trans ext.2.1.symm⟩

end SoraSwap.CodeCells
