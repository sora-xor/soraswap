/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10HostQueue

/-!
Sequential production-host submission, compared with a specification over
journal operations, frame metadata and registration domains. A failed
batch has no successful suffix to commit. Interleaved nonprincipal host
calls must be accounted for separately.
-/
namespace SoraSwap.CodeC10HostBatch
open CodeC10HostQueue
open CodeC10HostFrame (Ready)
open CodeC10Events (Admitted service)
open CodeC10Queue (Catalog Valid push)
open CodeC10Retention (attempt)
open CodePublicFrame (reader)

variable {n : Nat}

def run (query : Option Catalog) (fees : Pricing n) :
    State n → List (Input n) → Option (State n × List Nat)
  | s, [] => some (s,[])
  | s, i :: tail => do
    let (t,g) ← submit query fees s i
    let (u,gs) ← run query fees t tail
    return (u,g::gs)

def effect (i : Input n) (o : Ledger.Op n) : Effect n :=
  ⟨stamp i.origin,issued o (home i.event)⟩

def effects (xs : List (Input n)) (os : List (Ledger.Op n)) := xs.zipWith effect os

def place (query : Option Catalog) (fees : Pricing n) (s : State n) (e : Effect n) :
    Option (State n × Nat) := do
  let o ← project e.instruction
  guard (allowed (world query s.queued) o)
  let gas ← fees.gas e.instruction
  let meter := attempt fees.limit s.meter (fees.size e.instruction)
  guard (!meter.refused)
  return (⟨push change s.queued e,meter⟩,gas)

def stage (query : Option Catalog) (fees : Pricing n) :
    State n → List (Effect n) → Option (State n × List Nat)
  | s, [] => some (s,[])
  | s, e :: tail => do
    let (t,g) ← place query fees s e
    let (u,gs) ← stage query fees t tail
    return (u,g::gs)

def prepared (ρ : AssetInstruction.Resolution n) (xs : List (Input n)) :=
  ∀ i ∈ xs, Ready i.decoder (reader ρ) i.event

variable {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {ρ : AssetInstruction.Resolution n}
  {xs : List (Input n)} {os : List (Ledger.Op n)} {es : List (Effect n)}
  {query : Option Catalog} {fees : Pricing n} {s t : State n}
  {e : Effect n} {gas : Nat} {gs : List Nat}

theorem placed :
    place query fees s e = some (t,gas) ↔
      (∃ o, project e.instruction = some o ∧ allowed (world query s.queued) o = true) ∧
      fees.gas e.instruction = some gas ∧
      (attempt fees.limit s.meter (fees.size e.instruction)).refused = false ∧
      t = ⟨push change s.queued e,attempt fees.limit s.meter (fees.size e.instruction)⟩ := by
  simp [place,guard,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨o,op,policy,_,quote,clean,eq,rfl⟩; exact ⟨⟨o,op,policy⟩,quote,clean,eq.symm⟩
  · rintro ⟨⟨o,op,policy⟩,quote,clean,rfl⟩; exact ⟨o,op,policy,_,quote,clean,rfl,rfl⟩

theorem ordered (h : stage query fees s es = some (t,gs)) (valid : Valid change s.queued) :
    Valid change t.queued ∧ t.queued.items = s.queued.items ++ es ∧ gs.length = es.length := by
  induction es generalizing s gs with
  | nil => simp [stage] at h; obtain ⟨rfl,rfl⟩ := h; simp [valid]
  | cons e es ih =>
    simp only [stage,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_,_,head,_,_,tail,rfl,rfl⟩ := h
    obtain ⟨_,_,_,rfl⟩ := placed.mp head
    obtain ⟨v,eq,len⟩ := ih tail (CodeC10Queue.pushed valid _)
    exact ⟨v,by simp [eq,push],by simp [len]⟩

theorem projects (recording : CodePublicLog.Recording ρ os ((xs.map Input.event).map service)) :
    (effects xs os).mapM (fun e => project e.instruction) = some os := by
  induction xs generalizing os with
  | nil => cases recording; rfl
  | cons i xs ih =>
    cases recording with
    | cons _ rest =>
      simp only [effects,List.zipWith_cons_cons,List.mapM_cons,effect,issue]
      have h := ih rest
      unfold effects at h
      rw [h]
      rfl

theorem same (ok : CodeC10Coverage.Verified files bundle table)
    (valid : Admitted files (xs.map Input.event)) (ready : prepared ρ xs)
    (recording : CodePublicLog.Recording ρ os ((xs.map Input.event).map service))
    (queue : Valid change s.queued) :
    run query fees s xs = stage query fees s (effects xs os) := by
  induction xs generalizing os s with
  | nil => cases recording; rfl
  | cons i xs ih =>
    cases recording with
    | @cons o f os fs head rest =>
      have eq : submit query fees s i = place query fees s (effect i o) := by
        rw [execution ok (valid _ List.mem_cons_self) (ready i List.mem_cons_self)
          (CodePublicFrame.read head).1 queue]
        simp only [place,effect,issue,Option.bind_eq_bind,Option.bind_some]
        cases h : allowed (world query s.queued) o <;> rfl
      simp only [run,effects,List.zipWith_cons_cons,stage,eq]
      cases hp : place query fees s (effect i o) with
      | none => rfl
      | some pair =>
        obtain ⟨u,g⟩ := pair
        obtain ⟨_,_,_,rfl⟩ := placed.mp hp
        simp only [Option.bind_eq_bind,Option.bind_some]
        rw [ih (fun x h => valid x (List.mem_cons_of_mem _ h))
          (fun j h => ready j (List.mem_cons_of_mem _ h)) rest (CodeC10Queue.pushed queue _)]
        rfl

end SoraSwap.CodeC10HostBatch
