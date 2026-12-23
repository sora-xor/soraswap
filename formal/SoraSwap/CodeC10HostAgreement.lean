/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10HostInput

/-! Check the ABI constants, recover the public service operation and
compare it with the host instruction decoded at the publication cut.
A failure by either reader is a rejection, even if both fail. -/
namespace SoraSwap.CodeC10HostAgreement
open CodeC10HostFrame (Abi Ready Bank Decoder release expected viewed visible)
open CodeC10ChildJournal (Observation)
open CodeC10Events (Valid service)
open CodePublicFrame (Reader reader recover)
open CodeC10HostQueue (Input)
open CodePolicy (number)
open AssetInstruction (Resolution)
open CodeC10HostBatch (prepared)

deriving instance DecidableEq for CodeC10HostFrame.Value

variable {n : Nat} {e : Observation} {d : Decoder n} {r : Reader n}
    {o : Ledger.Op n} {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry}
    {table : CodeC10Dispatch.Table} {ρ : Resolution n} {xs : List (Input n)}

def abi (d : Decoder n) (e : Observation) := decide (
  (e.card.op = .transfer → e.machine.a.zero = 0) ∧
  (e.card.op = .transfer → e.machine.p.publish 4 0 = 0) ∧
  (e.card.op = .register → CodeC10Publish.Sale e.image.file →
    d.read (e.machine.p.literal 69) = some (.blob "SALE")) ∧
  (e.card.op = .register → e.machine.p.number 29 = 29) ∧
  (e.card.op = .register → e.machine.p.number 1 = 1))

def check (d : Decoder n) (r : Reader n) (e : Observation) :=
  abi d e && (recover r (service e)).any fun op =>
    decide (CodeC10HostFrame.read d e = some (expected (service e) op))

def checkAll (ρ : Resolution n) (xs : List (Input n)) :=
  xs.all (fun i => check i.decoder (reader ρ) i.event)

theorem abi_iff : abi d e = true ↔ Abi d e := by
  rw [abi,decide_eq_true_eq]
  exact ⟨fun ⟨a,b,c,f,g⟩ => ⟨a,b,c,f,g⟩,fun h => ⟨h.zero,h.null,h.sale,h.spec,h.once⟩⟩

theorem agreement : check d r e = true ↔ Abi d e ∧ ∃ op,
    recover r (service e) = some op ∧
    CodeC10HostFrame.read d e = some (expected (service e) op) := by
  simp only [check,Bool.and_eq_true,abi_iff,Option.any_eq_true,decide_eq_true_eq]

theorem ready (ok : check d r e = true) : Ready d r e := by
  obtain ⟨a,op,rec,paid⟩ := agreement.mp ok
  exact CodeC10HostInput.ready a paid rec

theorem noOperation (absent : recover r (service e) = none) : check d r e = false := by
  simp [check,absent]

theorem mismatch (found : recover r (service e) = some o)
    (different : CodeC10HostFrame.read d e ≠ some (expected (service e) o)) :
    check d r e = false := by
  simp [check,found,different]

theorem hidden (off : visible d (number e.card.op) = false) : check d r e = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact Bool.noConfusion (off.symm.trans (ready ok).publicArgs)

theorem accepts (coverage : CodeC10Coverage.Verified files bundle table) (valid : Valid files e)
    (input : recover r (service e) = some o) : check d r e = true ↔ Ready d r e :=
  ⟨ready,fun h => agreement.mpr ⟨h.abi,_,input,CodeC10HostFrame.request coverage valid h input⟩⟩

theorem preparedAll (ok : checkAll ρ xs = true) : prepared ρ xs := by
  intro i hit
  exact ready (List.all_eq_true.mp ok i hit)

theorem complete (coverage : CodeC10Coverage.Verified files bundle table)
    (valid : CodeC10Events.Admitted files (xs.map Input.event))
    {os : List (Ledger.Op n)} (log : CodePublicLog.Recording ρ os ((xs.map Input.event).map service))
    (ok : prepared ρ xs) : checkAll ρ xs = true := by
  induction xs generalizing os with
  | nil => rfl
  | cons i xs ih =>
    cases log with
    | cons matchOp more =>
      exact Bool.and_eq_true_iff.mpr
        ⟨(accepts coverage (valid _ List.mem_cons_self) (CodePublicFrame.read matchOp).1).mpr
          (ok _ List.mem_cons_self),
         ih (fun _ h => valid _ (List.mem_cons_of_mem _ h)) more
           (fun _ h => ok _ (List.mem_cons_of_mem _ h))⟩

end SoraSwap.CodeC10HostAgreement
