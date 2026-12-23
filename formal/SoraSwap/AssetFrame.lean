/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetBindings
import SoraSwap.AssetInstruction

/-! Recover the frame where an operand was evaluated. Only forwarded
    expressions can be traced past an intervening formal parameter. -/
namespace SoraSwap.AssetOperands
open AssetBinding (Call)

def trace : List Call → String → Option String
  | [], text => some text
  | c :: cs, text => (trace cs text).bind fun k => c.args.lookup k

inductive Forwarded : List Call → String → String → Prop where
  | direct (k : String) : Forwarded [] k k
  | through {c : Call} {cs : List Call} {name k text : String} :
      c.args.lookup name = some k → Forwarded cs text name → Forwarded (c :: cs) text k

theorem trace_iff {cs : List Call} {text k : String} :
    trace cs text = some k ↔ Forwarded cs text k := by
  induction cs generalizing k with
  | nil =>
    constructor
    · intro h; cases h; exact .direct _
    · intro h; cases h; rfl
  | cons c cs ih =>
    rw [trace,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨_,rest,h⟩; exact .through h (ih.mp rest)
    · intro h; cases h with
      | through here rest => exact ⟨_,ih.mpr rest,here⟩

def writer (root : String) (calls : List Call) :=
  calls.foldl (fun _ c => c.target) root

end SoraSwap.AssetOperands

namespace SoraSwap.AssetFrame
open AssetBinding (Binding Call)
open AssetOperands (writer trace Forwarded trace_iff)
open AssetInstruction (Instances Resolution)
open AssetIntent (Ticket)

structure Frame where
  before : List Call
  owner : String
  name : String
  expr : String
  deriving DecidableEq

def position : List Call → String → List Call × String
  | [], text => ([],text)
  | c :: cs, text =>
    match trace (c :: cs) text with
    | some k => ([],k)
    | none =>
      let p := position cs text
      (c :: p.1,p.2)

def locate (b : Binding) (slot : String) : Option Frame := do
  let text ← b.write.args.lookup slot
  let (before,k) := position b.calls text
  let name := writer b.root before
  let owner ← AssetBindings.owners.lookup name
  return ⟨before,owner,name,k⟩

variable {n : Nat}

/-- A private helper preserves the current instance and its caller.
    An import must resolve a concrete address from the current instance. -/
structure Context where
  current : String
  caller : Option String
  deriving DecidableEq

def follow (db : Instances n) (ctx : Context) (owner : String) : List Call → Option Context
  | [] => some ctx
  | c :: cs => do
    let next ← AssetBindings.owners.lookup c.target
    if next = owner then follow db ctx owner cs
    else
      let target ← db.imported ctx.current next
      follow db ⟨target,some ctx.current⟩ next cs

def context (ρ : Resolution n) (t : Ticket) (f : Frame) : Option Context :=
  follow ρ.storage ⟨t.address,none⟩ t.contract f.before

def address (ρ : Resolution n) (t : Ticket) (f : Frame) : Option String :=
  (context ρ t f).map Context.current

theorem position_path (cs : List Call) (text : String) :
    ∃ after, cs = (position cs text).1 ++ after ∧ Forwarded after text (position cs text).2 := by
  induction cs with
  | nil => exact ⟨[],rfl,.direct _⟩
  | cons c cs ih =>
    rw [position]
    split
    · exact ⟨_,rfl,trace_iff.mp ‹_›⟩
    · obtain ⟨after,eq,path⟩ := ih
      exact ⟨after,congrArg (List.cons c) eq,path⟩

theorem located {b : Binding} {slot : String} {f : Frame}
    (ok : locate b slot = some f) :
    ∃ text after, b.write.args.lookup slot = some text ∧
      b.calls = f.before ++ after ∧ Forwarded after text f.expr ∧
      writer b.root f.before = f.name ∧ AssetBindings.owners.lookup f.name = some f.owner := by
  simp only [locate,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨text,mem,owner,hit,eq⟩ := ok
  cases eq
  obtain ⟨after,cut,path⟩ := position_path b.calls text
  exact ⟨text,after,mem,cut,path,rfl,hit⟩

inductive Route (db : Instances n) : Context → String → List Call → Context → Prop where
  | here {ctx owner} : Route db ctx owner [] ctx
  | helper {ctx owner c cs dst} : AssetBindings.owners.lookup c.target = some owner →
      Route db ctx owner cs dst → Route db ctx owner (c :: cs) dst
  | cross {ctx owner c cs next addr dst} : AssetBindings.owners.lookup c.target = some next →
      next ≠ owner → db.imported ctx.current next = some addr →
      Route db ⟨addr,some ctx.current⟩ next cs dst → Route db ctx owner (c :: cs) dst

theorem follow_iff {db : Instances n} {ctx dst : Context} {owner : String} {cs : List Call} :
    follow db ctx owner cs = some dst ↔ Route db ctx owner cs dst := by
  induction cs generalizing ctx owner with
  | nil =>
    constructor
    · intro eq; cases eq; exact .here
    · intro ok; cases ok; rfl
  | cons c cs ih =>
    rw [follow]
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨next,hit,tail⟩
      split at tail
      · subst next; exact .helper hit (ih.mp tail)
      · obtain ⟨a,bound,rest⟩ := Option.bind_eq_some_iff.mp tail
        exact .cross hit ‹_› bound (ih.mp rest)
    · intro ok
      cases ok with
      | helper hit rest => exact ⟨_,hit,by rw [ite_eq_left rfl]; exact ih.mpr rest⟩
      | cross hit diff bound rest =>
        exact ⟨_,hit,by rw [ite_eq_right diff]; exact Option.bind_eq_some_iff.mpr ⟨_,bound,ih.mpr rest⟩⟩

theorem arrived {ρ : Resolution n} {t : Ticket} {f : Frame} {addr : String}
    (ok : address ρ t f = some addr) :
    ∃ caller, Route ρ.storage ⟨t.address,none⟩ t.contract f.before ⟨addr,caller⟩ := by
  obtain ⟨⟨a,caller⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨caller,follow_iff.mp hit⟩

theorem missing_import {db : Instances n} {ctx : Context} {owner next : String}
    {c : Call} {cs : List Call} (edge : AssetBindings.owners.lookup c.target = some next)
    (diff : next ≠ owner) (absent : db.imported ctx.current next = none) :
    follow db ctx owner (c :: cs) = none := by
  simp [follow,edge,diff,absent]

end SoraSwap.AssetFrame
