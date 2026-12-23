/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xEntry
import SoraSwap.CodeC10N3xOperators
import SoraSwap.CodeC10N3xSpill

/-!
Executable replay of the two quote bodies. PCs are instruction offsets.
Ordinary steps, jumps and branches need no extra data. For an external
literal, service or private call the observation supplies the returned
handle or image. The proof below constrains those observations.
-/
namespace SoraSwap.CodeC10N3xMachine
open CodeC10Image (File text)
open CodeC10Control (instruction)
open CodeC10Memory (Word Image State Models lift exec setReg tick move)
open CodeC10N3xABI (read simple Op Checked)
open CodeC10N3xBody (Effect)
open CodeC10N3xLineage (Sources)
open CodeC10N3xPath (Node Edge)
open CodeC10N3xDynamic (sh)
open CodeC10N3xControl (Condition)
open CodeC10N3xOperators (Literal Service)
open CodeC10N3xOrdinary (Reads)
open CodeC10N3xSpill (Returns)
open CodeQuotePlan (Request)
open CodeQuoteEval (Inputs Call)

inductive Event where
  | localStep
  | literal (value : Word)
  | service (reply : Image)
  | resume (reply : Image)

def advance (f : File) (i : Nat) (z : Image) (event : Event) : Option (Nat × Image) :=
  match instruction (text f) i,event with
  | .next,.localStep =>
    match simple f i with
    | some op => some (i+1,tick z op)
    | none =>
      match read f i with
      | some (.immediate 0x23 d x 1) => some (i+1,move z d (z.reg x ^^^ 1))
      | _ => none
  | .next,.literal value =>
    match read f i with
    | some (.literal 0x34 d _) => some (i+1,move z d value)
    | _ => none
  | .jump j,.localStep => some (j,z)
  | .branch j,.localStep =>
    match read f i with
    | some (.branch 0x40 x 0 _) => some (if z.reg x = 0 then j else i+1,z)
    | some (.branch 0x41 x 0 _) => some (if z.reg x ≠ 0 then j else i+1,z)
    | _ => none
  | .host 4,_ => none
  | .host _,.service reply | .call _,.resume reply => some (i+1,reply)
  | _,_ => none

def run (f : File) (i : Nat) (z : Image) : List Event → Option (Nat × Image)
  | [] => some (i,z)
  | event :: rest => do
    let (j,t) ← advance f i z event
    run f j t rest

variable {f : File} {i j k : Nat} {z y : Image} {es : List Event} {event : Event}

theorem append (done : run f i z es = some (j,y)) (tail : List Event) :
    run f i z (es ++ tail) = run f j y tail := by
  induction es generalizing i z with
  | nil => cases done; rfl
  | cons event rest ih =>
    simp only [run,List.cons_append] at done ⊢
    obtain ⟨⟨pc,t⟩,first,later⟩ := Option.bind_eq_some_iff.mp done
    rw [first]
    exact ih later

inductive Action (f : File) (e : Inputs) (r : Request) (sub : Call) (b : Word)
    (decode : Word → Option Nat) (first : State) (p u : Node) (s : State) (z : Image) :
    Event → State → Image → Prop
  | plain {op : Op} :
      simple f p.pc = some op → Reads e r b decode first p s op → (exec s op).valid = true →
      Action f e r sub b decode first p u s z .localStep (exec s op) (tick z op)
  | negate {d x : Nat} :
      read f p.pc = some (.immediate 0x23 d x 1) →
      Action f e r sub b decode first p u s z .localStep
        (setReg s d (s.reg x ^^^ 1)) (move z d (z.reg x ^^^ 1))
  | literal {d k : Nat} {v : Word} :
      read f p.pc = some (.literal 0x34 d k) → Literal e r decode p k v →
      Action f e r sub b decode first p u s z (.literal v) (setReg s d v) (move z d v)
  | service {id : Nat} {reply : Image} :
      read f p.pc = some (.syscall id) → Service e r b decode p s (lift reply) id →
      Action f e r sub b decode first p u s z (.service reply) (lift reply) reply
  | jump {j : Nat} :
      instruction (text f) p.pc = .jump j →
      Action f e r sub b decode first p u s z .localStep s z
  | branch {j op x : Nat} {delta : Int} :
      instruction (text f) p.pc = .branch j → read f p.pc = some (.branch op x 0 delta) →
      Condition e r.args p s x →
      Action f e r sub b decode first p u s z .localStep s z
  | resume {j : Nat} {reply : Image} :
      instruction (text f) p.pc = .call j → Returns f e r sub b decode p u s (lift reply) j →
      Action f e r sub b decode first p u s z (.resume reply) (lift reply) reply

variable {e : Inputs} {r : Request} {sub : Call} {b : Word} {decode : Word → Option Nat}
  {first s t : State} {p u : Node}

theorem advanceStep (edge : Edge f (sh r.order) e sub r.args p u)
    (model : Models s z)
    (a : Action f e r sub b decode first p u s z event t y) :
    advance f p.pc z event = some (u.pc,y) := by
  cases a with
  | plain code =>
    have flow := CodeC10N3xEffects.fallsThrough code
    simp [advance,flow,code,CodeC10N3xControl.ordinary edge flow]
  | negate code =>
    have flow : instruction (text f) p.pc = .next := by
      unfold CodeC10N3xABI.read at code
      rw [instruction,CodeC10Control.control,code]
      rfl
    simp [advance,flow,code,simple,CodeC10N3xControl.ordinary edge flow]
  | literal code =>
    have flow : instruction (text f) p.pc = .next := by
      unfold CodeC10N3xABI.read at code
      rw [instruction,CodeC10Control.control,code]
      rfl
    simp [advance,flow,code,CodeC10N3xControl.ordinary edge flow]
  | @service id reply code granted =>
    have flow : instruction (text f) p.pc = .host id := by
      unfold CodeC10N3xABI.read at code
      rw [instruction,CodeC10Control.control,code]
      rfl
    obtain ⟨ne,next⟩ := CodeC10N3xControl.host edge flow
    simp [advance,flow,next]
  | jump flow => simp [advance,flow,CodeC10N3xControl.jump edge flow]
  | branch flow code agree =>
    rcases CodeC10N3xControl.branch edge code flow agree with ⟨rfl,pc⟩|⟨rfl,pc⟩ <;>
      simp [advance,flow,code,model.1,pc]
  | resume flow => simp [advance,flow,CodeC10N3xControl.resume edge flow]

theorem agrees (edge : Edge f (sh r.order) e sub r.args p u)
    (model : Models s z) (valid : s.valid = true)
    (a : Action f e r sub b decode first p u s z event t y) :
    Effect f r.order b p.pc s t ∧ Models t y ∧ Sources f e r b decode first p s u t := by
  cases a with
  | plain code reads ok =>
    obtain ⟨effect,next⟩ := CodeC10N3xEffects.modeled r.order b model code ok
    exact ⟨effect,next,CodeC10N3xOrdinary.sources code edge reads⟩
  | negate code =>
    exact ⟨CodeC10N3xEffects.xorOne _ _ code valid,⟨by simp [setReg,move,model.1],model.2⟩,
      CodeC10N3xOperators.negate code edge⟩
  | literal code lit =>
    exact ⟨CodeC10N3xEffects.literal _ _ _ code valid,⟨by simp [setReg,move,model.1],model.2⟩,
      CodeC10N3xOperators.literal code lit edge⟩
  | service code granted =>
    exact ⟨CodeC10N3xOperators.serviceEffect code granted,CodeC10Memory.lifted _,
      CodeC10N3xOperators.serviceSources code edge granted⟩
  | jump flow =>
    exact ⟨CodeC10N3xEffects.jump _ _ flow valid,model,CodeC10N3xOperators.control edge (.inl flow)⟩
  | branch flow =>
    exact ⟨CodeC10N3xEffects.branch _ _ flow valid,model,CodeC10N3xOperators.control edge (.inr flow)⟩
  | resume flow reply =>
    exact ⟨CodeC10N3xSpill.effect edge flow reply,CodeC10Memory.lifted _,
      CodeC10N3xSpill.sources edge flow reply⟩

end SoraSwap.CodeC10N3xMachine
