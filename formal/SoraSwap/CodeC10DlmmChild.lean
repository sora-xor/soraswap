/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DlmmPayout
import SoraSwap.CodeC10ChildLaunch

/-!
A routed swap must reach a pool through a live dispatch in the parent's
execution. Read the two quantities from the installed child, then prove
they are exactly the scalars captured in the parent at that dispatch.
-/
namespace SoraSwap.CodeC10DlmmChild
open CodeC10GuestCalls (Invocation)
open CodeC10GuestHistory (Occurrence)
open CodeC10Guest (execute current)
open CodeC10ArgumentBrowser (Seed)
open CodeC10ChildSchema (trade plan)
open CodeC10ChildLaunch (Registry launch site Received Forwarded)
open CodeC10ChildInstall (restored)
open CodeC10ChildCapture (Tape Typed)
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open CodeC10DlmmRelease (method)
open CodePoolBundle (root)
open AssetAccess (Entry)
open NumericScalar (Scalar value)

structure Dispatch where
  index : Nat
  address : String
  seed : Seed

def arguments (k : Invocation) := do
  let st ← execute k.ctx k.root k.regs k.mem 0
  let x ← restored (current st) st.space.mem 0
  let y ← restored (current st) st.space.mem 1
  return (value x,value y)

def quantities (amount minimum : Nat) : AssetValues.Value × AssetValues.Value :=
  (.quantity amount,.quantity minimum)

def child (files : List Loaded) (bundle : List Entry) (table : Table)
    (resolve : Registry) (j : Invocation) (h : Dispatch) (side : Bool)
    (amount minimum : Nat) : Option Invocation := do
  let vs ← j.calls
  let v ← vs[h.index]?
  let c ← site files table j v
  guard (plan c.site.name = some trade)
  let k ← launch files bundle table resolve j v h.address h.seed
  guard (k.image.file.owner = CodePoolABI.owner ∧ k.root = root (method side true) ∧
    arguments k = some (quantities amount minimum))
  return k

variable {files : List Loaded} {bundle : List Entry} {table : Table}
    {resolve : Registry} {j k : Invocation} {h : Dispatch} {side : Bool}
    {amount minimum count : Nat} {t : Tape}

def Exact (t : Tape) (amount minimum : Nat) :=
  ∃ x y, t.numbers = [x,y] ∧ t.flag = none ∧
    NumericScalar.Valid x ∧ NumericScalar.Valid y ∧
    value x = .quantity amount ∧ value y = .quantity minimum

theorem received (typed : Typed trade t) (installed : Received k trade count t)
    (read : arguments k = some (quantities amount minimum)) : Exact t amount minimum := by
  obtain ⟨st,run,_,_,restore,_⟩ := installed
  have len := congrArg List.length typed.kinds
  simp only [List.length_map,trade,List.length_cons,List.length_nil] at len
  obtain ⟨x,y,rows⟩ : ∃ x y, t.numbers = [x,y] := by
    cases e : t.numbers with
    | nil => simp [e] at len
    | cons x xs =>
      cases xs with
      | nil => simp [e] at len
      | cons y ys =>
        have short : ys = [] := by simpa [e] using len
        subst ys
        exact ⟨x,y,rfl⟩
  have noFlag : t.flag = none := by
    have flag := typed.flag
    cases e : t.flag <;> simp [e,trade] at flag ⊢
  have a := restore 0 x (by rw [rows]; rfl)
  have b := restore 1 y (by rw [rows]; rfl)
  simp only [arguments,run,a,b,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def,Option.some.injEq,quantities,Prod.mk.injEq] at read
  exact ⟨x,y,rows,noFlag,typed.valid _ (by simp [rows]),typed.valid _ (by simp [rows]),read⟩

def Checked (files : List Loaded) (bundle : List Entry) (table : Table)
    (resolve : Registry) (j : Invocation) (h : Dispatch) (side : Bool)
    (amount minimum : Nat) (k : Invocation) :=
  k.image.file.owner = CodePoolABI.owner ∧ k.root = root (method side true) ∧
  arguments k = some (quantities amount minimum) ∧
  ∃ vs v, j.calls = some vs ∧ vs[h.index]? = some v ∧
    Forwarded files bundle table resolve j v h.address h.seed k ∧
    ∃ c d tape st, site files table j v = some c ∧
      CodeC10Chain.Destination j.image c k.image k.root ∧
      CodeC10Directory.lookup k.image.file (k.root.address/4) = some d ∧
      CodeC10ChildRequest.Live j v c h.address trade d.results tape st ∧
      CodeC10ChildLaunch.Started h.seed d.results tape k ∧
      Received k trade d.results tape ∧ Exact tape amount minimum

theorem checked (schemas : CodeC10ChildSchema.Verified files table)
    (chain : CodeC10Chain.Verified files bundle table)
    (ok : child files bundle table resolve j h side amount minimum = some k) :
    Checked files bundle table resolve j h side amount minimum k := by
  simp only [child,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨vs,ran,v,hit,c,pos,_,shape,k',go,_,pass,rfl⟩ := ok
  simp [guard] at pass shape
  have sent := CodeC10ChildLaunch.forwarded schemas chain ran (List.mem_of_getElem? hit) go
  obtain ⟨c',s,d,t,st,atSite,target,planned,_,descriptor,live,started,_,got⟩ := sent.handoff
  cases Option.some.inj (atSite.symm.trans pos)
  cases Option.some.inj (planned.symm.trans shape)
  exact ⟨pass.1,pass.2.1,pass.2.2,vs,v,ran,hit,sent,_,d,t,st,pos,target,descriptor,live,
    started,got,received live.arguments.toTyped got pass.2.2⟩

end SoraSwap.CodeC10DlmmChild
