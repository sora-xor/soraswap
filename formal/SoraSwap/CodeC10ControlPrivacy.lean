/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ByteTrace

/-! Factor strict control through one decision per instruction. On successful
prefixes the return check is redundant in this representation. The replay
never needs an actual link, register value or bank once given these bits. -/
namespace SoraSwap.CodeC10ControlPrivacy
open CodeC10Image (File Root)
open CodeC10ControlStep (Bank execute vote fetchAt tick)
open CodeC10ByteTrace (Trail bank extend replayFrom replay beginAt)
open CodeC10Word (Inst)

def choose (f : File) (t : Trail) (b : Bank) : Bool :=
  (fetchAt f t.frame.pc).any (vote f t.frame (bank t b))

def advance (f : File) (t : Trail) (v : Bool) : Option Trail :=
  extend t ((fetchAt f t.frame.pc).bind (execute f t.frame v))

def record (f : File) : Trail → List Bank → List Bool
  | _,[] => []
  | t,b::bs =>
    let d := choose f t b
    d :: ((advance f t d).map fun next => record f next bs).getD []

def play (f : File) : Trail → List Bool → Option Trail
  | t,[] => some t
  | t,d::ds => (advance f t d).bind fun next => play f next ds

variable {f : File} {t u : Trail} {bs cs : List Bank}

theorem decision (f : File) (t : Trail) (b : Bank) :
    extend t (tick f t.frame (bank t b)) = advance f t (choose f t b) := by
  unfold advance choose tick
  cases fetchAt f t.frame.pc <;> rfl

theorem factor (f : File) (t : Trail) (bs : List Bank) :
    replayFrom f t bs = play f t (record f t bs) := by
  induction bs generalizing t with
  | nil => rfl
  | cons b bs ih =>
    simp only [replayFrom,decision,record,play]
    cases advance f t (choose f t b) with
    | none => rfl
    | some next => exact ih next

theorem noninterference (same : record f t bs = record f t cs) :
    replayFrom f t bs = replayFrom f t cs := by
  rw [factor,factor f t cs,same]

def branch (v : Option Inst) : Bool :=
  match v with
  | some (.branch ..) => true
  | _ => false

/-- The optional result records rejection. The list for a successful prefix
has a constant bit at each nonbranch, including every accepted return. -/
def directions (f : File) : Trail → List Bank → Option (List Bool)
  | _,[] => some []
  | t,b::bs =>
    let d := choose f t b
    (advance f t d).bind fun next =>
      (directions f next bs).map fun ds => (branch (fetchAt f t.frame.pc) && d)::ds

def follow (f : File) : Trail → List Bool → Option Trail
  | t,[] => some t
  | t,d::ds =>
    (advance f t (if branch (fetchAt f t.frame.pc) then d else true)).bind fun next =>
      follow f next ds

theorem redundant {d : Bool} (pass : advance f t d = some u)
    (fixed : branch (fetchAt f t.frame.pc) = false) : advance f t true = some u := by
  unfold advance at *
  cases hit : fetchAt f t.frame.pc with
  | none => rw [hit] at pass; contradiction
  | some inst =>
    rw [hit] at pass fixed
    cases inst with
    | branch => contradiction
    | immediate op dst src offset =>
      cases d
      · simp only [Option.bind_some,execute] at pass ⊢
        split at pass
        · split at pass <;> contradiction
        · rename_i no
          rw [ite_eq_right no]
          exact pass
      · exact pass
    | _ => exact pass

theorem control (f : File) (t : Trail) (bs : List Bank) :
    replayFrom f t bs = (directions f t bs).bind (follow f t) := by
  induction bs generalizing t with
  | nil => rfl
  | cons b bs ih =>
    simp only [replayFrom,decision,directions]
    cases ok : advance f t (choose f t b) with
    | none => rfl
    | some v =>
      rw [Option.bind_some,ih,Option.bind_some]
      cases directions f v bs with
      | none => rfl
      | some ds =>
        simp only [Option.map_some,Option.bind_some,follow]
        cases h : branch (fetchAt f t.frame.pc) with
        | true => simp [ok]
        | false => simp [redundant ok h]

theorem projection {r : Root} (same : directions f (beginAt f r) bs = directions f (beginAt f r) cs) :
    replay f r bs = replay f r cs := by
  unfold replay
  rw [control,control f _ cs,same]

/-- Visibility describes register observations supplied to this projection.
A pending link or the constant zero needs no public register observation. -/
def needs (t : Trail) (visible : Nat → Prop) (i : Nat) :=
  i = 0 ∨ (i = 1 ∧ t.link.isSome = true) ∨ visible i

def safeAt (t : Trail) (visible : Nat → Prop) : Option Inst → Prop
  | some (.branch _ x y _) => needs t visible x ∧ needs t visible y
  | some (.immediate op _ _ _) => op = 0x48 → needs t visible 1
  | _ => True

def Safe (f : File) (visible : Nat → Prop) : Trail → List Bank → Prop
  | _,[] => True
  | t,b::bs =>
    safeAt t visible (fetchAt f t.frame.pc) ∧
    ∀ next, advance f t (choose f t b) = some next → Safe f visible next bs

def Low (visible : Nat → Prop) (b c : Bank) := ∀ i, visible i → b i = c i

inductive Agree (visible : Nat → Prop) : List Bank → List Bank → Prop
  | nil : Agree visible [] []
  | cons {b c bs cs} : Low visible b c → Agree visible bs cs → Agree visible (b::bs) (c::cs)

variable {visible : Nat → Prop} {b c : Bank}

theorem read {i : Nat} (low : Low visible b c) (ok : needs t visible i) :
    CodeC10ControlStep.read (bank t b) i = CodeC10ControlStep.read (bank t c) i := by
  rcases ok with rfl|⟨rfl,h⟩|shown
  · rfl
  · cases h' : t.link with
    | none => rw [h'] at h; contradiction
    | some v => simp [CodeC10ControlStep.read,bank,h']
  · simp only [CodeC10ControlStep.read,bank,low i shown]

theorem stable (low : Low visible b c) (ok : safeAt t visible (fetchAt f t.frame.pc)) :
    choose f t b = choose f t c := by
  unfold choose
  cases h : fetchAt f t.frame.pc with
  | none => rfl
  | some inst =>
    rw [h] at ok
    cases inst with
    | branch =>
      simp only [safeAt] at ok
      simp only [Option.any_some,vote,read low ok.1,read low ok.2]
    | immediate op dst src off =>
      by_cases yes : op = 0x48
      · have seen : needs t visible 1 := ok yes
        subst op
        simp only [Option.any_some,vote]
        split <;> first | rfl | rw [read low seen] | contradiction
      · simp only [Option.any_some,vote]
        split <;> first | rfl | contradiction | (rename_i heq; cases heq; contradiction)
    | _ => rfl

theorem privateInputs (ok : Safe f visible t bs) (low : Agree visible bs cs) :
    record f t bs = record f t cs ∧ replayFrom f t bs = replayFrom f t cs := by
  suffices h : record f t bs = record f t cs from ⟨h,noninterference h⟩
  induction low generalizing t with
  | nil => rfl
  | @cons b c bs cs same _ ih =>
    rw [Safe] at ok
    simp only [record,← stable same ok.1]
    cases eq : advance f t (choose f t b) with
    | none => rfl
    | some next => exact congrArg (List.cons (choose f t b)) (ih (ok.2 next eq))

end SoraSwap.CodeC10ControlPrivacy
