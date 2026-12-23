/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PurposeExecution

/-! Conditional link from an audited call to its retained principal queue.
Use the exact images, ordered events, decoding and successful execution
of that call. The root here belongs to the executing image, including
for a nested call. -/
namespace SoraSwap.PurposeRetention
open StateRoot (Bytes)
open KeyedWorld (World)
open QuantityCoverage (Authority)
open QuantitySource (Entry)
open MultiSigner (Call Step ledger)
open SignerTimeline (Population)
open PurposeContract (Data Verified atBatch)
open PurposeCoverage (Batch)
open PurposePlan (Policy)
open PurposeHost (At)
open CodeC10HostQueue (Input Pricing State change)
open CodeC10HostBatch (prepared run effect)
open CodeC10Events (Admitted service)

variable {n : Nat} {pop : Population}

structure Execution (files : List CodeC10Policy.Loaded) (is : List (Input n))
    (ops : List (Ledger.Op n)) (s t : State n) : Prop where
  admitted : Admitted files (is.map Input.event)
  decoded : ∃ ρ : AssetInstruction.Resolution n, prepared ρ is ∧
    CodePublicLog.Recording ρ ops ((is.map Input.event).map service)
  queue : CodeC10Queue.Valid change s.queued
  success : ∃ query fees gs, run query fees s is = some (t,gs)

variable {c : Data pop n} {auth : Authority} {entries : List AssetAccess.Entry}
  {u v : World} {actual : List Bytes} {x : Call n} {l tail : List (Step pop n)}
  {p : Policy} {i : Nat} {y : Entry} {z : Ledger.State n} {o : Ledger.Op n}
  {left right : List (Ledger.Op n)} {s t : State n} {is : List (Input n)}
  {files : List CodeC10Policy.Loaded} {table : CodeC10Dispatch.Table}

theorem position (pass : Verified c auth entries u v actual)
    (part : c.xs = l ++ .invoke x :: tail)
    (ran : Ledger.run x.inv.auth (ledger c.s l) x.inv.ops = some z)
    (batch : Batch auth c.pin c.r c.derive c.s l c.allow c.rules c.e i x y p)
    (ops : x.inv.ops = left ++ o :: right) (hit : c.hosts[i]? = some is)
    (code : CodeC10Coverage.Verified files entries table) (exec : Execution files is x.inv.ops s t) :
    ∃ host, is[left.length]? = some host ∧
      At c.directory c.r host o p.instructions (QuantityTape.count left) ∧
      CodeLocal.Calls host.event.image.file.owner
        (CodeC10Entry.title host.event.image host.event.entry) host.event.card.name ∧
      CodeC10Origin.Selected host.event.image.file host.event.card ∧
      t.queued.items[s.queued.items.length + left.length]? = some (effect host o) := by
  obtain ⟨es,index,checked,_⟩ := atBatch pass part ran (by simp [ops]) batch
  cases Option.some.inj (index.symm.trans hit)
  rw [ops] at checked exec
  obtain ⟨admitted,⟨ρ,ready,recording⟩,queue,⟨query,fees,gs,runOk⟩⟩ := exec
  obtain ⟨host,whereAt,seen,kept⟩ :=
    PurposeHost.retained checked code admitted ready recording queue runOk
  have valid := admitted host.event (List.mem_map_of_mem (List.mem_of_getElem? whereAt))
  obtain ⟨_,image⟩ := CodeC10Entry.find code.delivery.writers.checked valid.file
  have source := CodeC10Entry.through image valid.root valid.path valid.record rfl
  exact ⟨host,whereAt,seen,source.2,(CodeC10Events.site code valid).2.2,kept⟩

end SoraSwap.PurposeRetention
