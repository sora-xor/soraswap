/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ReturnCheck
import SoraSwap.CodeC10CallAdmission

/-! Charges before executing a nested contract. Measure the binding
payload in the calling image, the whole callee artifact and the captured
argument envelopes. The one optional inline Boolean has a value schema
and a node, but contributes no pointer bytes. -/
namespace SoraSwap.CodeC10ReturnDispatch
open CodeC10ReturnCheck (Snapshot)
open CodeC10ReturnGas (childSpent Valid)
open CodeC10ChildTree (Env)
open CodeC10ChildLaunch (site charge)
open CodeC10ChildCapture (Tape)
open CodeC10ArgumentHeap (Cursor)
open CodeC10ChildSchema (Spec plan)
open CodeC10GuestHistory (Occurrence)
open CodeC10TargetRows (Call)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestIsolation (Same)
open CodeC10DeliveryPacket (state states)
open CodeC10Literals (payload)
open CompactField (vector pack)

def fields (s : Spec) := pack (vector (s.fields.map fun f => EntrySchema.leaf f.1 f.2))

def argumentSchema (s : Spec) := EntrySchema.frame .schema (fields s)

def argumentQuote (s : Spec) (ns : List Nat) :=
  if s.width = 0 then 0 else 32 + (argumentSchema s).length + (32+59+32)*s.width + ns.sum

def boundary (j k : Invocation) (c : Call) (s : Spec) (t : Tape) :=
  16 + (60 + (payload j.image.file c.index).length) + 64*k.image.file.size +
    argumentQuote s (t.rows.map List.length)

def observe (j : Invocation) (v : Occurrence) (cursor : Cursor) (a : Snapshot)
    (c : Call) (s : Spec) :=
  (state j v.cut).map fun st =>
    CodeC10CallAdmission.check j.image.file c s v cursor.heap a.target st.space

def fits (j k : Invocation) (v : Occurrence) (c : Call) (s : Spec) (t : Tape) (a : Snapshot) :=
  let g := a.gas
  g.limit = j.ctx.gas ∧ a.target.stackTop = CodeC10Guest.top j.ctx.gas ∧
    g.boundary = boundary j k c s t ∧ k.ctx.gas = g.reserved - g.boundary ∧
    charge t (v.regs 15).toNat ≤ childSpent g

instance (j k : Invocation) (v : Occurrence) (c : Call) (s : Spec) (t : Tape) (a : Snapshot) :
    Decidable (fits j k v c s t a) := by unfold fits; dsimp only; infer_instance

def check (env : Env) (j : Invocation) (v : Occurrence) (k : Invocation)
    (cursor : Cursor) (a : Snapshot) : Option Nat := do
  let c ← site env.files env.table j v
  let s ← plan c.site.name
  let t ← (observe j v cursor a c s).join
  guard (fits j k v c s t a)
  return k.ctx.gas - charge t (v.regs 15).toNat

variable {env : Env} {j k l d : Invocation} {v : Occurrence} {cursor : Cursor} {a : Snapshot} {start : Nat}

def Funded (env : Env) (j : Invocation) (v : Occurrence) (k : Invocation)
    (cursor : Cursor) (a : Snapshot) (start : Nat) :=
  ∃ c s st t, site env.files env.table j v = some c ∧ plan c.site.name = some s ∧
    state j v.cut = some st ∧
    CodeC10CallAdmission.Accepted j.image.file c s v cursor.heap a.target st.space t ∧
    fits j k v c s t a ∧
    a.gas.before = 76 + (payload j.image.file c.index).length + 64*k.image.file.size +
      argumentQuote s (t.rows.map List.length) + k.ctx.gas ∧
    charge t (v.regs 15).toNat + start = k.ctx.gas ∧ a.gas.remaining ≤ start

theorem funded (ok : check env j v k cursor a = some start) (valid : Valid a.gas) : Funded env j v k cursor a start := by
  simp only [check,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨c,found,s,selected,t,ports,_,fit,rfl⟩ := ok
  simp [guard] at fit
  have observed : (state j v.cut).bind (fun st =>
      CodeC10CallAdmission.check j.image.file c s v cursor.heap a.target st.space) = some t := by
    cases ran : state j v.cut <;> simp [observe,ran] at ports
    exact ports
  obtain ⟨st,ran,read⟩ := Option.bind_eq_some_iff.mp observed
  refine ⟨c,s,st,t,found,selected,ran,CodeC10CallAdmission.accepted read,fit,?_⟩
  unfold fits boundary childSpent at fit
  unfold Valid at valid
  dsimp only at fit
  omega

theorem stable (parent : Same j l) : observe j v = observe l v := by
  funext cursor a c s
  have file : j.image.file = l.image.file := by cases parent; rfl
  rw [observe,observe,file]
  exact CodeC10GuestPrivacy.project (states parent v.cut) (states parent.symm v.cut)
    (fun _ _ eq => CodeC10CallAdmission.unchanged eq.space)

theorem unchanged (parent : Same j l) (child : Same k d) :
    check env j v k cursor a = check env l v d cursor a := by
  rw [check,check,stable parent]
  cases parent
  cases child
  rfl

end SoraSwap.CodeC10ReturnDispatch
