/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10WriterHistory
import SoraSwap.DlmmVerify
import SoraSwap.CodeC10HubReturn

/-! Read exactly one public Quantity return per posted batch, in order,
using the recorded invocation, return-memory policy and signer policy. -/
namespace SoraSwap.NativeC10DlmmRead
open NativeC10Stream (Row)
open CodeC10ReturnAccess (Source)
open CodeC10HubReturn (result Returned)
open PostedHistory (Batch Policy)
open DlmmVerify (Observation)
open LiquidityPosted (Manager State)
open DlmmReturn (Notice)

variable {n : Nat} {b : Batch n} {a : Row} {src : Source}
    {bs : List (Batch n)} {rows : List Row} {sources : List Source}
    {os : List (Observation n)} {o : Observation n} {c : Manager n} {s z : State n}
    {rs : List (Notice n)}

/-- A row retains its own population size. Use its policy only when the
account domain matches the market. -/
def policy (n : Nat) (a : Row) : Option (Policy n) :=
  if h : a.n = n then some (h ▸ a.run.d) else none

def readOne (b : Batch n) (a : Row) (src : Source) : Option (Observation n) := do
  let d ← policy n a
  let q ← result a.codec src a.call.1
  return ⟨d,b,a.call.1.source.name,a.call.1.image.file.owner,q⟩

def readAll : List (Batch n) → List Row → List Source → Option (List (Observation n))
  | [],[],[] => some []
  | b :: bs,a :: rows,src :: sources => do
    let o ← readOne b a src
    return o :: (← readAll bs rows sources)
  | _,_,_ => none

def replay (c : Manager n) (s : State n) (bs : List (Batch n)) (rows : List Row)
    (sources : List Source) :=
  (readAll bs rows sources).bind (DlmmVerify.scan c s)

theorem observed (ok : readOne b a src = some o) :
    policy n a = some o.policy ∧ o.posted = b ∧ o.root = a.call.1.source.name ∧
    o.owner = a.call.1.image.file.owner ∧ Returned a.codec src a.call.1 o.result := by
  simp only [readOne,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
  obtain ⟨_,found,_,value,rfl⟩ := ok
  exact ⟨found,rfl,rfl,rfl,CodeC10HubReturn.returned value⟩

theorem cons :
    replay c s (b :: bs) (a :: rows) (src :: sources) = some (z,rs) ↔
    ∃ o m r tail, readOne b a src = some o ∧ DlmmVerify.one c s o = some (m,r) ∧
      replay c m bs rows sources = some (z,tail) ∧ rs = r :: tail := by
  simp only [replay,readAll,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq]
  constructor
  · rintro ⟨_,⟨o,hit,os,rest,rfl⟩,ok⟩
    obtain ⟨m,r,tail,first,last,eq⟩ := DlmmVerify.cons.mp ok
    exact ⟨o,m,r,tail,hit,first,⟨os,rest,last⟩,eq⟩
  · rintro ⟨o,m,r,tail,hit,first,⟨os,rest,last⟩,eq⟩
    exact ⟨_,⟨o,hit,os,rest,rfl⟩,DlmmVerify.cons.mpr ⟨m,r,tail,first,last,eq⟩⟩

theorem length (ok : readAll bs rows sources = some os) :
    bs.length = rows.length ∧ rows.length = sources.length ∧ os.map Observation.posted = bs := by
  induction bs generalizing rows sources os with
  | nil =>
    cases rows <;> cases sources <;> simp [readAll] at ok
    subst os
    exact ⟨rfl,rfl,rfl⟩
  | cons b bs ih =>
    cases rows with
    | nil => contradiction
    | cons a rows =>
      cases sources with
      | nil => contradiction
      | cons src sources =>
        simp only [readAll,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
        obtain ⟨_,first,_,rest,rfl⟩ := ok
        obtain ⟨eq,size,order⟩ := ih rest
        exact ⟨congrArg Nat.succ eq,congrArg Nat.succ size,by rw [List.map_cons,
          (observed first).2.1,order]⟩

theorem mismatch (wrong : bs.length ≠ rows.length ∨ rows.length ≠ sources.length) :
    replay c s bs rows sources = none := by
  unfold replay
  cases h : readAll bs rows sources with
  | none => rfl
  | some os =>
    obtain ⟨eq,size,_⟩ := length h
    exact (wrong.elim (· eq) (· size)).elim

end SoraSwap.NativeC10DlmmRead
