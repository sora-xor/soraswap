/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeAlias
import SoraSwap.CodeOrigins

/-!
N3x names the transaction authority "user" and the DLMM router names it
"trader". Check the matching source expressions, their word locations
and the histories reaching each physical site. All other incoming
expressions remain premises of the delivery theorem.
-/
namespace SoraSwap.CodeUser
open CodeAlias (Machine Restored bank group Seen)
open CodePolicy (Loaded number)
open CodeImage (Root text)
open CodeCatalog (Card Place book)
open CodeDelivery (residual Opening Reads Preserves Sale observe expected)
open CodeSelection (Algebra eval)
open CodeOrigin (start stop term)
open CodePassage (History previous)

structure Plan where
  method : String
  name : String
  capture : Nat
  reg : Nat
  stops : List Nat

def plans (owner : String) : List Plan :=
  match owner with
  | "n3x.n3x_hub" =>
    [⟨"burn_and_redeem","user",200,23,[251,276,315,354]⟩,
     ⟨"deposit_and_mint","user",829,8,[900,939,978,1012]⟩]
  | "dlmm.dlmm_router" => [⟨"route_swap_impl","trader",1537,8,[1544,1601,1651,1708]⟩]
  | _ => []

def aliasName (s : String) := s == "user" || s == "trader"
def aliases (c : Card) := c.args.filter fun arg => aliasName arg.1
def pending (c : Card) := (residual c).filter fun arg => !aliasName arg.1

def accepts (c : Card) (p : Plan) :=
  c.method == p.method && p.stops.contains (start c) &&
    decide (aliases c = [(p.name,.reg p.reg)])

def check (x : Loaded) :=
  let ps := plans x.file.owner
  (ps.all fun p => CodeAlias.check x p.capture p.reg p.stops) &&
    (CodeEntry.cards x).all fun c => (aliases c).isEmpty || ps.any (accepts c)

structure Matches (x : Loaded) (c : Card) (p : Plan) : Prop where
  reviewed : p ∈ plans x.file.owner
  method : c.method = p.method
  location : start c ∈ p.stops
  names : aliases c = [(p.name,.reg p.reg)]
  capture : CodeAlias.Verified x p.capture p.reg p.stops

def All (files : List Loaded) :=
  ∀ x ∈ files, ∀ c ∈ CodeEntry.cards x, aliases c ≠ [] → ∃ p, Matches x c p

variable {files : List Loaded} {x : Loaded} {c : Card} {p : Plan}
  {r : Root} {stack xs : List Nat}

theorem verified (h : files.all check = true) : All files := by
  intro y mem card inBook uses
  have test := List.all_eq_true.mp h y mem
  rw [check,Bool.and_eq_true] at test
  have row := List.all_eq_true.mp test.2 card inBook
  simp [uses,accepts] at row
  obtain ⟨plan,found,⟨method,atPC⟩,named⟩ := row
  exact ⟨plan,found,method,atPC,named,CodeAlias.verified (List.all_eq_true.mp test.1 plan found)⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem census :
    (book.filter (fun c => !(aliases c).isEmpty)).length = 12 ∧
    ((book.flatMap aliases).filter (fun arg => arg.1 == "user")).length = 8 ∧
    ((book.flatMap aliases).filter (fun arg => arg.1 == "trader")).length = 4 := by
  decide +kernel

variable {α β : Type} {a : Algebra α} {view : α → β} {source : String → β}

/-- Only the two reviewed names are interpreted as the host authority. -/
def normalized (source : String → β) (name : String) :=
  if aliasName name then source "context::authority()" else source name

def Captured (x : Loaded) (p : Plan) (xs : List Nat) :=
  let g := group x p.capture p.reg p.stops
  Seen g xs ∧ ∀ (α : Type) (m : Machine α), Restored (text x.file) g m xs →
    bank (text x.file) m xs p.reg = m.authority

theorem selection (ok : Matches x c p) (root : r ∈ x.directory)
    (path : History (text x.file) (r.address / 4) ⟨start c,stack⟩ xs) :
    Captured x p xs := by
  have trace := ok.capture.trace r root _ ok.location stack xs path
  exact ⟨trace.1,trace.2.1⟩

theorem router (owner : x.file.owner = "dlmm.dlmm_router")
    (seen : Captured x p xs) (m : Machine α) :
    bank (text x.file) m xs p.reg = m.authority := by
  exact seen.2 α m (CodeAlias.noCalls (by simp [group,owner]))

theorem opening (ok : Matches x c p) (aliasValue : a.reg p.reg = a.authority)
    (env : Reads x.file a view (normalized source))
    (other : ∀ arg ∈ pending c, view (eval a (term arg.2)) = source arg.1) :
    Opening c a view (normalized source) := by
  intro arg mem
  cases h : aliasName arg.1 with
  | true =>
    have pair : arg ∈ aliases c := List.mem_filter.mpr ⟨(List.mem_filter.mp mem).1,h⟩
    rw [ok.names,List.mem_singleton] at pair
    rw [normalized,ite_eq_left h,pair]
    change view (a.reg p.reg) = source "context::authority()"
    rw [aliasValue]
    exact env.authority
  | false =>
    simpa only [normalized,h,Bool.false_eq_true,↓reduceIte] using
      other arg (List.mem_filter.mpr ⟨mem,by simp [h]⟩)

/-- Follow one physical syscall back through both windows to its alias.
    The register and context interpretation used for selection must agree
    with that history. A preserved private return is needed only in N3x. -/
theorem site (all : All files) (member : x ∈ files) (bound : CodeOrigins.Bound x c)
    (uses : aliases c ≠ []) (root : r ∈ x.directory)
    (path : History (text x.file) (r.address / 4) ⟨c.pc,stack⟩ xs) :
    ∃ p before saved, Matches x c p ∧
      xs = previous c.pc (CodePublish.width (number c.op)) ++
        (previous (stop c) c.count ++ before) ∧
      History (text x.file) (r.address / 4) ⟨start c,saved⟩ before ∧ Captured x p before ∧
      ∀ (α β : Type) (m : Machine α) (a : Algebra α) (pub : CodePublish.Primitives α)
        (view : α → β) (source : String → β),
        Restored (text x.file) (group x p.capture p.reg p.stops) m before →
        a.reg = bank (text x.file) m before → a.authority = m.authority →
        Reads x.file a view (normalized source) →
        (∀ arg ∈ pending c, view (eval a (term arg.2)) = source arg.1) →
        Sale c pub view (normalized source) → Preserves c a pub view →
        observe x.file c a pub view = some (expected c (view a.zero) (normalized source)) := by
  obtain ⟨p,ok⟩ := all x member c bound.member uses
  obtain ⟨_,before,saved,cut,prior⟩ := bound.history r root _ xs rfl path
  have seen := selection ok root prior
  refine ⟨p,before,saved,ok,cut,prior,seen,?_⟩
  intro α β m a pub view source restored reg auth env other sale keep
  have word : a.reg p.reg = a.authority := by rw [reg,auth,seen.2 α m restored]
  exact CodeDelivery.delivered bound.delivery env (opening ok word env other) sale keep

end SoraSwap.CodeUser
