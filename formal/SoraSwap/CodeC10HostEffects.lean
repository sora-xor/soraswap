/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10HostBuild

/-! From a checked source journal to queue execution, with no assumed
reader, ABI, visibility or per-operand decoding hypothesis. The source
and machine observations, origins and memory policies remain inputs. -/
namespace SoraSwap.CodeC10HostEffects
open CodeC10HostQueue (Input Pricing State change)
open CodeC10HostBuild (Sample sample build)
open CodeC10PrincipalBatch (Policy scan)
open CodeC10PrincipalValue (context)
open CodeC10GuestTree (Tree Principal Closed)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestQueue (settings requests)
open CodeC10GuestLedger (Receipt settle commit)
open CodeC10GuestJournal (windows Effects)
open CodeC10Exposure (Run Checked Literals ops)
open CodeC10ChildJournal (compare)
open CodeC10HostFrame (Word)
open CodeC10Queue (Catalog Valid)
open IdSyntax (Profile)

variable {n : Nat} {p : Profile} {chain : UInt16} {r : Run n Word}
    {fuel : Nat} {j : Invocation} {ts : List Tree} {ms : List Policy}
    {cs : List Sample} {xs : List (Input n)} {ps : List Principal}
    {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry}
    {table : CodeC10Dispatch.Table} {names : CodePublicFrame.Names n} {lit : Literals}
    {q : State n} {query : Option Catalog} {fees : Pricing n}

def applyBatch (query : Option Catalog) (fees : Pricing n) (q : State n)
    (xs : List (Input n)) (os : List (Ledger.Op n)) (auth : Ledger.Admit n)
    (bank : Ledger.State n) : Option (Receipt n) := do
  let (next,gas) ← CodeC10HostBatch.run query fees q xs
  let final ← Ledger.run auth bank os
  return ⟨next,gas,requests xs os,final⟩

structure Certified (p : Profile) (chain : UInt16) (r : Run n Word)
    (fuel : Nat) (j : Invocation) (ts : List Tree) (ms : List Policy)
    (cs : List Sample) (xs : List (Input n)) (ps : List Principal)
    (q : State n) (query : Option Catalog) (fees : Pricing n) : Prop where
  observations : xs.map sample = cs
  prepared : CodeC10HostBatch.prepared r.d.resolve xs
  effects : Effects r xs ps q query fees
  concrete : CodeC10PrincipalLedger.Certified (context p chain r.d.resolve) fuel j ts ms xs ps
    r q query fees (xs.map settings)
  exact : ∀ auth bank, settle query fees auth q bank (windows ps) (xs.map settings) =
    applyBatch query fees q xs (ops r) auth bank

theorem certified (closed : Closed files bundle table j ts ps)
    (ok : build p chain r.d.resolve fuel j ts ms cs = some xs)
    (effects : Effects r xs ps q query fees) :
    Certified p chain r fuel j ts ms cs xs ps q query fees := by
  obtain ⟨matched,concrete,_⟩ := CodeC10HostBuild.built.mp ok
  refine ⟨matched,CodeC10HostBuild.preparedInputs ok,effects,
    CodeC10PrincipalLedger.certified closed effects ?_,?_⟩
  · simp only [CodeC10PrincipalLedger.verify,concrete,bind,Option.bind_some,
      effects.decoded,guard,↓reduceIte]; rfl
  · intro auth bank
    rw [CodeC10GuestLedger.recorded effects,applyBatch,← effects.live,effects.queue]

theorem reconstructed (code : CodeC10GuestJournal.Verified files bundle table)
    (closed : Closed files bundle table j ts ps)
    (source : Checked files bundle names lit r)
    (order : cs.map Sample.event = r.calls) (seen : compare ps r.calls = true)
    (ok : build p chain r.d.resolve fuel j ts ms cs = some xs)
    (valid : Valid change q.queued) (query : Option Catalog) (fees : Pricing n) :
    Certified p chain r fuel j ts ms cs xs ps q query fees := by
  have events := (CodeC10HostBuild.events ok).trans order
  have pairs := (CodeC10ChildJournal.exact.mp seen).1
  exact certified closed ok (code.ordered closed (events.symm ▸ pairs) source events
    (CodeC10HostBuild.preparedInputs ok) valid query fees)

theorem complete (code : CodeC10Coverage.Verified files bundle table)
    (source : Checked files bundle names lit r)
    (events : xs.map Input.event = r.calls)
    (readers : scan (context p chain r.d.resolve) fuel j ts ms xs = some (xs.map settings)) :
    build p chain r.d.resolve fuel j ts ms (xs.map sample) = some xs ↔
    CodeC10HostBatch.prepared r.d.resolve xs := by
  refine ⟨CodeC10HostBuild.preparedInputs,fun h => CodeC10HostBuild.built.mpr ⟨rfl,readers,?_⟩⟩
  exact CodeC10HostAgreement.complete code (by rw [events]; exact source.valid)
    (CodeC10HostAudit.recording code source events) h

theorem atomic (cert : Certified p chain r fuel j ts ms cs xs ps q query fees)
    {auth : Ledger.Admit n} {bank : Ledger.State n}
    (bad : CodeC10HostBatch.run query fees q xs = none ∨ Ledger.run auth bank (ops r) = none) :
    commit q bank (settle query fees auth q bank (windows ps) (xs.map settings)) = (q,bank) := by
  rw [cert.exact,applyBatch]
  rcases bad with failure | failure
  · rw [failure]; rfl
  · rw [failure]
    cases CodeC10HostBatch.run query fees q xs <;> rfl

end SoraSwap.CodeC10HostEffects
