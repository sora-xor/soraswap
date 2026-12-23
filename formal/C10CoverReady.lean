/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverFresh
import SoraSwap.CodeC10HostInput

/-! Recover one transfer from both the concrete guest registers and
the public service packet. Use their agreement to discharge the host
input conditions for the signed reserve payment. -/
namespace CoverPayment
open SoraSwap
open GuestCover (observation payment reader guest visit)
open CodeC10ChildJournal (Observation)
open CodeC10GuestCalls (Invocation place)
open CodeC10GuestHistory (Occurrence)
open CodeC10PrincipalTree (Visit)
open CodeC10HostFrame (Abi Decoder Request decode expected)
open CodeC10Events (Valid service)
set_option Elab.async false

private theorem readOne {j : Invocation} {v : Occurrence} {e : Observation}
    {d : Decoder 2} {req : Request 2}
    (ok : CodeC10ChildJournal.compare [⟨[],place j v⟩] [e] = true)
    (paid : decode d (Visit.mk j v).window.id (Visit.mk j v).window.regs = some req) :
    CodeC10HostFrame.read d e = some req := by
  rw [CodeC10ChildJournal.compare,Bool.and_eq_true,CodeC10ChildJournal.single] at ok
  obtain ⟨⟨seen,b⟩,_⟩ := ok
  obtain ⟨regs,rel⟩ := Option.isSome_iff_exists.mp b
  have id : (Visit.mk j v).window.id = CodePolicy.number e.card.op := seen.id
  rw [id] at paid
  rw [CodeC10HostFrame.read,rel,Option.bind_some,CodeC10GuestAssets.window (seen.args _ rel)]
  exact paid

theorem abi : Abi reader observation := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_,?_,?_⟩ <;>
    rw [GuestCover.kind] <;> intro h <;> contradiction

theorem readPayment :
    CodeC10HostFrame.read reader observation = some (expected (service observation) payment.op) := by
  have actual : CodeC10HostFrame.read reader observation = some payment :=
    readOne (j := guest) (v := visit) GuestCover.compared GuestCover.paid
  rw [actual,publicService]
  rfl

theorem valid : Valid compiled observation :=
  (checked paid).valid observation List.mem_cons_self

theorem hostPrepared :
    CodeC10HostBatch.prepared resolution [host observation] := by
  intro i hit
  obtain rfl := List.mem_singleton.mp hit
  exact CodeC10HostInput.ready abi readPayment recoveredPayment

theorem live : NativeC10GuestReceipt.Live compiled (host observation) :=
  NativeC10GuestReceipt.inputs (xs := [host observation]) guestAssets
    (NativeC10JournalReceipt.observed (xs := [host observation])
      GuestCover.journal.1 (recorded paid) rfl) rfl hostPrepared _ List.mem_cons_self

end CoverPayment
