/- SPDX-License-Identifier: Apache-2.0 -/
import C10SerialRun
import C10SerialChronology

namespace SerialRelease
open SoraSwap
open MultiSigner (Step events ledger)
open SignerTimeline (Population Event)
open TransactionJournal (Checkpoint advance)
open TransactionOnce (stamp reserve)
open PostedHistory (Batch posted)
open WireList (Capture)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open CodeC10Privacy (Packet Channel)
open SigningFiles (Bytes)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open WireNetwork (taira)
set_option Elab.async false
open SerialGate (Entry Policy commit inspect)
open SerialRun (steps receipts run)

variable {n : Nat} {p : Population} {cfg : Policy} {a b : Entry p n}
  {start mid last : Checkpoint n} {raw out : Bytes} {v u : Capture}
  {pages front rest : List (Entry p n)} {ys xs zs : List Bytes}
  {order : List (Option Channel)}

def merge (pages : List (Entry p n)) (order : List (Option Channel)) : Entry p n :=
  ⟨steps pages,pages.flatMap Entry.idle,pages.flatMap Entry.texts,
    pages.flatMap Entry.packets,pages.flatMap Entry.rows,order,receipts pages⟩

/-- Compute privately. Recheck the combined evidence and its disclosure
policy before making any output available to a caller. -/
def release (cfg : Policy) (start : Checkpoint n) (pages : List (Entry p n))
    (order : List (Option Channel)) : Option (Checkpoint n × Bytes) :=
  (run cfg start pages).bind fun (last,_) =>
    (inspect cfg start.balances (merge pages order)).map fun raw => (last,raw)

theorem accepted : release cfg start pages order = some (last,raw) ↔
    (∃ ys, run cfg start pages = some (last,ys)) ∧
    inspect cfg start.balances (merge pages order) = some raw := by
  simp only [release,Option.bind_eq_some_iff,Prod.exists,Option.map_eq_some_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨_,ys,path,_,ok,rfl,rfl⟩
    exact ⟨⟨ys,path⟩,ok⟩
  · rintro ⟨⟨ys,path⟩,ok⟩
    exact ⟨last,ys,path,raw,ok,rfl,rfl⟩

theorem ordered (ok : run cfg start pages = some (last,ys)) :
    EarlierSend.check start.balances (steps pages) (receipts pages) = true := by
  induction pages generalizing start ys with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨mid,x,zs,head,tail,rfl⟩ := SerialRun.cons.mp ok
    have more := ih tail
    rw [(SerialGate.grant head).1] at more
    exact SerialChronology.append (AttemptGate.accepted.mp (SerialGate.accepted.mp head).1).2.1 more

theorem bytes {s : Ledger.State n} (ok : inspect cfg s a = some raw) :
    raw = a.rows.flatMap Row.bytes := by
  have screen := (WireTaira.accepted.mp (AttemptGate.accepted.mp ok).1).1
  have publish := (WriterCredentials.accepted.mp (WalletScreen.accepted.mp screen).1).1
  exact (NativeC10Stream.approved.mp (NativeC10WriterStream.accepted.mp publish).1).1

theorem collected (ok : run cfg start pages = some (last,ys)) :
    ys.flatten = (pages.flatMap Entry.rows).flatMap Row.bytes := by
  induction pages generalizing start ys with
  | nil => rw [(SerialRun.empty.mp ok).2.2]; rfl
  | cons a rest ih =>
    obtain ⟨mid,x,zs,head,tail,rfl⟩ := SerialRun.cons.mp ok
    rw [List.flatten_cons,ih tail,bytes (SerialGate.accepted.mp head).1,
      List.flatMap_cons,List.flatMap_append]

theorem exactOutput (ok : release cfg start pages order = some (last,raw)) :
    ∃ ys, run cfg start pages = some (last,ys) ∧ ys.length = pages.length ∧ raw = ys.flatten := by
  obtain ⟨⟨ys,path⟩,combined⟩ := accepted.mp ok
  exact ⟨ys,path,SerialRun.length path,(bytes combined).trans (collected path).symm⟩

theorem journal (ok : release cfg start pages order = some (last,raw)) :
    advance 369 taira start (steps pages) (receipts pages) = some last := by
  obtain ⟨⟨_,path⟩,_⟩ := accepted.mp ok
  exact SerialRun.journal path

theorem merged (ok : release cfg start pages order = some (last,raw)) :
    commit cfg start (merge pages order) = some (last,raw) :=
  SerialGate.accepted.mpr ⟨(accepted.mp ok).2,journal ok⟩

theorem sameLedger (ok : release cfg start pages order = some (last,raw)) :
    last.balances = ledger start.balances (steps pages) ∧
    last.used = start.used ++ (receipts pages).map (stamp PayloadHash.digest) ∧
    last.used.Nodup :=
  SerialGate.grant (merged ok)

theorem stale (mem : v ∈ receipts pages) (spent : stamp PayloadHash.digest v ∈ start.used) :
    release cfg start pages order = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  rintro ⟨last,out⟩ ok
  have bad := journal ok
  rw [TransactionJournal.refuse mem spent] at bad
  contradiction

open Lean in
run_elab do
  for name in #[`SerialRelease.accepted,
      `SerialRelease.ordered,
      `SerialRelease.bytes,
      `SerialRelease.collected,
      `SerialRelease.exactOutput,
      `SerialRelease.journal,
      `SerialRelease.merged,
      `SerialRelease.sameLedger,
      `SerialRelease.stale] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end SerialRelease
