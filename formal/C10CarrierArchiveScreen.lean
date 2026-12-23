/- SPDX-License-Identifier: Apache-2.0 -/
import C10CarrierArchive
import C10CarrierMarks

namespace CarrierArchiveScreen
open SoraSwap
open CarrierGate (Head Proposal check)
open CarrierSequence (replay)
open SerialGate (Policy Entry)
open SerialRun (steps receipts)
open SerialSecurity (data Screened)
open SignerTimeline (Population)
open MultiSigner (events)
open SigningFiles (Bytes)
open CodeC10Privacy (Channel)
set_option Elab.async false
open CarrierArchive (pages release)
open WireList (Capture)
open WirePrivacy (joined fields)
open WireTrace (browser)
open WriterCredentials (outputs)
open CredentialGuard (Contains allUsers)
open SignerIsolation (Item)

variable {p : Population} {n : Nat} {cfg : Policy} {start last : Head n}
  {job : Proposal p n} {jobs front rest : List (Proposal p n)} {raw : Bytes}
  {order : List (Option Channel)}
variable {v : Capture} {i : Nat} {b x y view wire msg : Bytes} {user pwd : String}

theorem guarded (ok : release cfg start jobs order = some (last,raw)) :
    Screened cfg (pages jobs) (joined (browser (events (steps (pages jobs)))) raw
      ((pages jobs).flatMap Entry.packets) order) ∧
    Screened cfg (pages jobs) (joined (receipts (pages jobs)) raw
      ((pages jobs).flatMap Entry.packets) order) ∧
    ∀ out ∈ outputs raw ((pages jobs).flatMap Entry.packets) order,
      Screened cfg (pages jobs) out := by
  exact SerialSecurity.guarded (CarrierArchive.accepted.mp ok).2

theorem marked (ok : release cfg start jobs order = some (last,raw)) (mem : job ∈ jobs)
    (included : some v ∈ job.marks) (field : b ∈ fields v) :
    Screened cfg (pages jobs) b := by
  have sent := CarrierMarks.recorded (CarrierArchive.accepted.mp ok).1 mem included
  exact AttemptScreen.narrow (guarded ok).1 (WirePrivacy.inside sent field)

theorem hidden (ok : release cfg start jobs order = some (last,raw)) (i : Nat) {s : Item}
    (sensitive : Contains p allUsers s) :
    ¬ SharedObserver.Before (events (steps (pages jobs))) i s ∧
    ¬ EdObserver.Before (events (steps (pages jobs))) i s := by
  exact SerialSecurity.hidden (CarrierArchive.accepted.mp ok).2 i sensitive

theorem withheld
    (bad : SerialRelease.release cfg start.book (pages jobs) order = none) :
    release cfg start jobs order = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  rintro ⟨fin,r⟩ ok
  rw [(CarrierArchive.accepted.mp ok).2] at bad
  contradiction

theorem password (login : cfg.secrets.login = some (user,pwd)) (nonempty : pwd ≠ "")
    (left : List.IsSuffix x (data (pages front))) (right : List.IsPrefix y (data (pages rest)))
    (found : x ++ y = ClientEcho.utf8 pwd) :
    release cfg start (front ++ rest) order = none := by
  apply withheld
  rw [pages,List.flatMap_append]
  exact SerialSecurity.password login nonempty left right found

theorem seed (hit : CredentialBinding.Uses (events (steps (pages (front ++ rest)))) i ∨
      i ∈ (pages (front ++ rest)).flatMap Entry.idle)
    (left : List.IsSuffix x (data (pages front))) (right : List.IsPrefix y (data (pages rest)))
    (reading : CurlRelease.Reading (x ++ y) view) (cut : List.IsInfix wire view)
    (encoded : SeedCompact.Spells wire msg) (leak : List.IsInfix (p.secret i).val msg) :
    release cfg start (front ++ rest) order = none := by
  apply withheld
  apply SerialSecurity.withheld hit _ reading cut encoded leak
  obtain ⟨l,first⟩ := left
  obtain ⟨r,last⟩ := right
  refine ⟨l,r,?_⟩
  rw [show data (pages (front ++ rest)) = data (pages front) ++ data (pages rest) by
    simp only [data,pages,List.flatMap_append],← first,← last]
  simp only [List.append_assoc]

theorem crossBlockKey (ok : release cfg start jobs order = some (last,raw)) (member : job ∈ jobs)
    (included : some v ∈ job.marks) (field : b ∈ fields v)
    (hit : CredentialBinding.Uses (events (steps (pages jobs))) i ∨
      i ∈ (pages jobs).flatMap Entry.idle) :
    WriterCredentials.Protected p i b ∧ SeedIntervals.Safe (p.secret i) b := by
  exact (marked ok member included field).1.profiles i
    (hit.elim Or.inl (fun idle => .inr (.inl idle)))

open Lean in
run_elab do
  for name in #[`CarrierArchiveScreen.guarded,
      `CarrierArchiveScreen.marked,
      `CarrierArchiveScreen.hidden,
      `CarrierArchiveScreen.withheld,
      `CarrierArchiveScreen.password,
      `CarrierArchiveScreen.seed,
      `CarrierArchiveScreen.crossBlockKey] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end CarrierArchiveScreen
