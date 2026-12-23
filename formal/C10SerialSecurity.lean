/- SPDX-License-Identifier: Apache-2.0 -/
import C10SerialTrace

namespace SerialSecurity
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
open SerialRelease (merge release)
open NativeOwnerRules (owner)
open NativeC10WriterHistory (Linked)
open NativeProgram (Store)
open NativePosting (Tagged)
open NativeScale (Layout)
open AttemptRollback (trim)
open AttemptScreen (Separate)
open WirePrivacy (joined)
open WireTrace (browser)
open WriterCredentials (outputs)
open CredentialGuard (Contains allUsers)
open SignerIsolation (Item)
open WalletRegistry (InScope)

variable {n : Nat} {p : Population} {cfg : Policy} {a b : Entry p n}
  {start mid last : Checkpoint n} {raw out : Bytes} {v u : Capture}
  {pages front rest : List (Entry p n)} {ys xs zs : List Bytes}
  {order : List (Option Channel)}
  {cfgStrict : Bool} {m : Layout n} {w z h : Store} {s : Ledger.State n}
  {ts us : List Tagged} {bs cs : List (Batch n)}
  {id : Nat} {part view wire msg : Bytes}

def data (pages : List (Entry p n)) := (pages.flatMap Entry.rows).flatMap Row.bytes

def Screened (cfg : Policy) (pages : List (Entry p n)) (raw : Bytes) :=
  Separate (events (steps pages)) cfg.forms cfg.secrets (pages.flatMap Entry.idle)
    (pages.flatMap Entry.texts) (pages.flatMap Entry.rows) raw

theorem guarded (ok : release cfg start pages order = some (last,raw))
    :
    Screened cfg pages (joined (browser (events (steps pages))) raw
      (pages.flatMap Entry.packets) order) ∧
    Screened cfg pages (joined (receipts pages) raw (pages.flatMap Entry.packets) order) ∧
    ∀ out ∈ outputs raw (pages.flatMap Entry.packets) order, Screened cfg pages out :=
  AttemptScreen.guarded (SerialRelease.accepted.mp ok).2

theorem hidden (ok : release cfg start pages order = some (last,raw))
    (i : Nat) {x : Item} (sensitive : Contains p allUsers x) :
    ¬ SharedObserver.Before (events (steps pages)) i x ∧
    ¬ EdObserver.Before (events (steps pages)) i x :=
  AttemptSecurity.hidden (SerialRelease.accepted.mp ok).2 i sensitive

theorem across (ok : release cfg start pages order = some (last,raw))
    (join : pages = front ++ rest) :
    raw = data front ++ data rest ∧ Screened cfg pages (data front ++ data rest) := by
  have eq : raw = data front ++ data rest := by
    rw [SerialRelease.bytes (SerialRelease.accepted.mp ok).2,join]
    simp only [merge,data,List.flatMap_append]
  exact ⟨eq,eq ▸ (guarded ok).2.2 raw List.mem_cons_self⟩

theorem password {name pwd : String} {x y : Bytes}
    (login : cfg.secrets.login = some (name,pwd)) (nonempty : pwd ≠ "")
    (first : List.IsSuffix x (data front)) (lastPart : List.IsPrefix y (data rest))
    (found : x ++ y = ClientEcho.utf8 pwd) :
    release cfg start (front ++ rest) order = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  rintro ⟨fin,reply⟩ pass
  have safe := (across pass rfl).2.1
  have hit : List.IsInfix (ClientEcho.utf8 pwd) (data front ++ data rest) := by
    obtain ⟨l,one⟩ := first
    obtain ⟨r,two⟩ := lastPart
    exact ⟨l,r,by rw [← found,← one,← two]; simp only [List.append_assoc]⟩
  have self : List.IsInfix (ClientEcho.utf8 pwd) (ClientEcho.utf8 pwd) := ⟨[],[],by simp⟩
  exact safe.privacy.forms _ hit _ _ .literal self pwd ⟨nonempty,pwd,.password login,.inl rfl⟩ self

theorem withheld (hit : CredentialBinding.Uses (events (steps pages)) id ∨
      id ∈ pages.flatMap Entry.idle)
    (found : List.IsInfix part (data pages))
    (reading : CurlRelease.Reading part view)
    (cut : List.IsInfix wire view) (encoded : SeedCompact.Spells wire msg)
    (leak : List.IsInfix (p.secret id).val msg) :
    release cfg start pages order = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  rintro ⟨fin,reply⟩ pass
  have output := ((guarded pass).2.2 reply List.mem_cons_self).1
  have active : InScope (events (steps pages)) (pages.flatMap Entry.idle) [] id :=
    hit.elim Or.inl (fun h => .inr (.inl h))
  have eq : reply = data pages := SerialRelease.bytes (SerialRelease.accepted.mp pass).2
  rw [eq] at output
  exact (output.profiles id active).2 part view wire found reading cut ⟨[],[],by simp⟩ encoded leak

theorem shared (ok : release cfg start pages order = some (last,raw))
    (trace : SerialTrace.Consecutive cfg m cfgStrict p start.balances w z pages ts bs)
    (hit : InScope (events (steps pages)) (pages.flatMap Entry.idle) (pages.flatMap Entry.rows) id)
    (slice : List.IsInfix part raw) :
    WriterCredentials.Protected p id part ∧ SeedIntervals.Safe (p.secret id) part := by
  have records := SerialTrace.linked trace
  have safe := (AttemptGate.safe records (SerialRelease.accepted.mp ok).2).2.2 raw List.mem_cons_self
  exact (WirePrivacy.narrow safe slice).profiles id hit

open Lean in
run_elab do
  for name in #[`SerialSecurity.guarded,
      `SerialSecurity.hidden,
      `SerialSecurity.across,
      `SerialSecurity.password,
      `SerialSecurity.withheld,
      `SerialSecurity.shared] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end SerialSecurity
