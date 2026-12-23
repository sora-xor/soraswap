/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10HubQuote

/-! Authenticate all n3x fields before and after one transaction.
The checker constructs the book from the signed instance's records. -/
namespace SoraSwap.CodeC10HubTransition
open CodeC10HubLayout (load Bound Trust cells)
open CodeC10HubBook (Access)
open CodeC10HubQuote (Quote Matched Posted check)
open AssetInstruction (Resolution)
open MultiSigner (Directory)
open Ledger (State Op Admit)
open AssetIntent (Ticket)
open StateCell (Codec)
open StatePoint (Store Proof read commitment)
open StateRoot (Word)
open AssetValues (Value)

structure Roots where
  before : Word
  after : Word

structure Evidence where
  before : List Proof
  after : List Proof

def roots (b e : Store) : Roots := ⟨commitment b,commitment e⟩
def Trusted (b e : Store) (ps : Evidence) :=
  Trust b ps.before ∧ Trust e ps.after

variable {n : Nat} {ρ : Resolution n} {users : Directory} {t : Ticket}
    {access : Access n} {auth : Admit n} {l z : State n} {b e : Store}
    {ops : List (Op n)} {q : Nat} {x : Quote n} {c : Codec} {ps : Evidence}

def verify (c : Codec) (roots : Roots) (ps : Evidence) (access : Access n)
    (ρ : Resolution n) (users : Directory) (t : Ticket) (auth : Admit n) (l : State n)
    (ops : List (Op n)) (q : Nat) : Option (Quote n) := do
  let previous ← load c t.address roots.before ps.before
  let current ← load c t.address roots.after ps.after
  check ρ users t access auth l previous ops q current

structure Opened (c : Codec) (b e : Store) (ps : Evidence) (access : Access n)
    (ρ : Resolution n) (users : Directory) (t : Ticket) (auth : Admit n) (l : State n)
    (ops : List (Op n)) (q : Nat) (x : Quote n) : Prop where
  initial : Bound c t.address b ps.before
    (CodeC10HubBook.values x.previous.names x.previous.terms x.previous.book)
  final : Bound c t.address e ps.after (CodeC10HubQuote.closing x)
  quote : Matched ρ users t access auth l
    (CodeC10HubBook.values x.previous.names x.previous.terms x.previous.book)
    ops q (CodeC10HubQuote.closing x) x

theorem opened (safe : Trusted b e ps)
    (ok : verify c (roots b e) ps access ρ users t auth l ops q = some x) :
    Opened c b e ps access ρ users t auth l ops q x := by
  simp only [verify,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨xs,left,ys,right,pass⟩ := ok
  have m := CodeC10HubQuote.matched pass
  cases m.initial
  cases m.complete
  exact ⟨CodeC10HubLayout.bound safe.1 left,CodeC10HubLayout.bound safe.2 right,m⟩

theorem settled (ok : Opened c b e ps access ρ users t auth l ops q x)
    (success : Ledger.run auth l ops = some z) :
    Posted x l z (CodeC10HubQuote.closing x) :=
  CodeC10HubQuote.posted ok.quote success

/-- Equality on the hub's own fields suffices for agreement. The two
trees may have unrelated leaves, sibling hashes and different roots. -/
theorem unique {b' e' : Store} {ps' : Evidence} {ops' : List (Op n)} {q' : Nat} {x' : Quote n}
    (first : verify c (roots b e) ps access ρ users t auth l ops q = some x)
    (second : verify c (roots b' e') ps' access ρ users t auth l ops' q' = some x')
    (left : Trusted b e ps) (right : Trusted b' e' ps')
    (same : ∀ path ∈ CodeC10HubLayout.paths t.address, read b path = read b' path) :
    x = x' ∧ ops = ops' ∧ q = q' ∧
    cells c t.address (read e) CodeC10HubLayout.fields =
      cells c t.address (read e') CodeC10HubLayout.fields := by
  have one := opened left first
  have two := opened right second
  have other := CodeC10HubLayout.preserve (u := read b') one.initial.decoded
    (fun f mem _ hit => (same _ (List.mem_map.mpr ⟨f,mem,rfl⟩)).symm.trans hit)
  have input := Option.some.inj (other.symm.trans two.initial.decoded)
  simp only [verify,bind,Option.bind_eq_some_iff] at first second
  obtain ⟨_,_,_,_,ok⟩ := first
  obtain ⟨_,_,_,_,ok'⟩ := second
  have h := CodeC10HubQuote.matched ok
  have h' := CodeC10HubQuote.matched ok'
  obtain ⟨calc₁,_⟩ := Option.filter_eq_some_iff.mp ok
  obtain ⟨calc₂,_⟩ := Option.filter_eq_some_iff.mp ok'
  rw [h.initial,input,← h'.initial] at calc₁
  cases Option.some.inj (calc₁.symm.trans calc₂)
  exact ⟨rfl,h.operations.symm.trans h'.operations,
    Option.some.inj (h.amount.symm.trans h'.amount),one.final.decoded.trans two.final.decoded.symm⟩

end SoraSwap.CodeC10HubTransition
