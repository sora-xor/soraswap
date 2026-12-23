/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10GuestAssets

/-! Feed actual service windows directly to the queue. The only additional
inputs to the replay are a typed reader and the host identity at each
service. A missing or extra reader fails. Separately relate this execution
to a recorded sequence of source operations and its effect journal. -/
namespace SoraSwap.CodeC10GuestQueue
open CodeC10Guest (current)
open CodeC10ControlStep (Bank)
open CodeC10Policy (Loaded)
open CodeC10HostQueue (Input Origin State Pricing build enqueue submit change project)
open CodeC10HostFrame (Decoder decode Request expected)
open CodeC10HostBatch (prepared stage effects)
open CodeC10GuestAssets (Captured)
open CodeC10ByteAudit (Checked)
open CodeC10Dispatch (Table)
open CodeC10Events (service Admitted)
open CodeC10Queue (Valid Catalog)
open CodePolicy (number)
open AssetAccess (Entry Op)
open CodePublicLog (Recording)

structure Window where
  id : Nat
  regs : Bank

structure Settings (n : Nat) where
  decoder : Decoder n
  origin : Origin

variable {n : Nat}

def settings (i : Input n) : Settings n := ⟨i.decoder,i.origin⟩

def reads : List Window → List (Settings n) → Option (List (Request n))
  | [],[] => some []
  | w::ws,d::ds => do
    let req ← decode d.decoder w.id w.regs
    return req :: (← reads ws ds)
  | _,_ => none

def send (query : Option Catalog) (fees : Pricing n) (s : State n)
    (w : Window) (d : Settings n) := do
  let req ← decode d.decoder w.id w.regs
  let instr ← build query s.queued req
  enqueue fees s d.origin instr

def replay (query : Option Catalog) (fees : Pricing n) :
    State n → List Window → List (Settings n) → Option (State n × List Nat)
  | s,[],[] => some (s,[])
  | s,w::ws,d::ds => do
    let (t,g) ← send query fees s w d
    let (u,gs) ← replay query fees t ws ds
    return (u,g::gs)
  | _,_,_ => none

def Matches (files : List Loaded) (w : Window) (i : Input n) :=
  ∃ s, Captured files i.event s ∧ w.id = number i.event.card.op ∧ w.regs = current s

inductive Aligned {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Aligned R [] []
  | cons {a as' b bs} : R a b → Aligned R as' bs → Aligned R (a::as') (b::bs)

def requests (xs : List (Input n)) (os : List (Ledger.Op n)) :=
  xs.zipWith (fun i o => expected (service i.event) o) os

variable {files : List Loaded} {bundle : List Entry} {table : Table}
  {w : Window} {ws : List Window} {i : Input n} {xs : List (Input n)}
  {ds : List (Settings n)} {ops : List (Ledger.Op n)}
  {ρ : AssetInstruction.Resolution n} {query : Option Catalog} {fees : Pricing n}
  {s t : State n} {gs : List Nat}

theorem lengths (ok : replay query fees s ws ds = some (t,gs)) :
    ws.length = ds.length ∧ gs.length = ws.length := by
  induction ws generalizing ds s gs with
  | nil =>
    cases ds with
    | nil => simp [replay] at ok; simp [ok.2]
    | cons => contradiction
  | cons w ws ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      simp only [replay,bind,Option.bind_eq_some_iff,Prod.exists,pure,Option.some.injEq,
        Prod.mk.injEq] at ok
      obtain ⟨_,_,_,_,_,ran,rfl,rfl⟩ := ok
      obtain ⟨len,gas⟩ := ih ran
      simp [len,gas]

theorem admitted (ok : Checked files bundle table)
    (links : Aligned (Matches files) ws xs) : Admitted files (xs.map Input.event) := by
  induction links with
  | nil => simp [Admitted]
  | cons link _ ih =>
    obtain ⟨_,cap,_⟩ := link
    intro e mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact CodeC10ByteAudit.valid (CodeC10GuestAssets.evidence ok cap)
    · exact ih e tail

theorem equal (ok : Checked files bundle table)
    (link : Matches files w i)
    (ready : CodeC10HostFrame.Ready i.decoder (CodePublicFrame.reader ρ) i.event) :
    send query fees s w (settings i) = submit query fees s i := by
  obtain ⟨_,cap,id,regs⟩ := link
  simp only [send,settings,submit,id,regs,(CodeC10GuestAssets.live ok cap ready).1]

theorem batch (ok : Checked files bundle table)
    (links : Aligned (Matches files) ws xs) (ready : prepared ρ xs) :
    replay query fees s ws (xs.map settings) = CodeC10HostBatch.run query fees s xs := by
  induction links generalizing s with
  | nil => rfl
  | cons link _ ih =>
    simp only [List.map_cons,replay,CodeC10HostBatch.run,equal ok link (ready _ List.mem_cons_self)]
    have rest := fun t => ih (fun j h => ready j (List.mem_cons_of_mem _ h)) (s := t)
    simp only [rest]

theorem readAll (ok : Checked files bundle table)
    (links : Aligned (Matches files) ws xs) (ready : prepared ρ xs)
    (record : Recording ρ ops ((xs.map Input.event).map service)) :
    reads ws (xs.map settings) = some (requests xs ops) ∧
    (requests xs ops).map Request.op = ops ∧ ops.length = ws.length := by
  induction links generalizing ops with
  | nil => cases record; exact ⟨rfl,rfl,rfl⟩
  | @cons w tail i rest link _ ih =>
    cases record with
    | @cons op _ os _ head later =>
      obtain ⟨_,cap,id,regs⟩ := link
      have req := CodeC10GuestAssets.request ok cap (ready _ List.mem_cons_self)
        (CodePublicFrame.read head).1
      obtain ⟨all,exactOps,len⟩ := ih (fun j h => ready j (List.mem_cons_of_mem _ h)) later
      have step : requests (i::rest) (op::os) =
          expected (service i.event) op :: requests rest os := rfl
      simp only [step,reads,List.map_cons,settings,id,regs,req,Option.bind_eq_bind,
        Option.bind_some,all,exactOps,List.length_cons,len]
      exact ⟨rfl,rfl,trivial⟩

/-- Both rejection and success agree. A successful live replay appends
the exact ordered instructions, with one gas quote per service. -/
theorem ordered (ok : Checked files bundle table)
    (links : Aligned (Matches files) ws xs) (ready : prepared ρ xs)
    (record : Recording ρ ops ((xs.map Input.event).map service))
    (valid : Valid change s.queued) :
    replay query fees s ws (xs.map settings) = stage query fees s (effects xs ops) ∧
    ∀ t gs, replay query fees s ws (xs.map settings) = some (t,gs) →
      Valid change t.queued ∧ t.queued.items = s.queued.items ++ effects xs ops ∧
      (effects xs ops).mapM (fun e => project e.instruction) = some ops ∧ gs.length = ops.length := by
  have same := (batch (query := query) (fees := fees) (s := s) ok links ready).trans
    (CodeC10HostBatch.same ok.coverage (admitted ok links) ready record valid)
  refine ⟨same,?_⟩
  intro t gs pass
  obtain ⟨good,items,_⟩ := CodeC10HostBatch.ordered (same.symm.trans pass) valid
  exact ⟨good,items,CodeC10HostBatch.projects record,
    (lengths pass).2.trans (readAll ok links ready record).2.2.symm⟩

end SoraSwap.CodeC10GuestQueue
