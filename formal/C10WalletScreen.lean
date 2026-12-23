/- SPDX-License-Identifier: Apache-2.0 -/
import C10WalletRegistry

namespace WalletScreen
open SoraSwap
open NativeC10WriterHistory (Linked Published)
open NativeC10WriterStream (publish)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store)
open NativePosting (Tagged)
open MultiSigner (Step events)
open PostedHistory (Batch)
open CodeC10Privacy (Packet)
open CodeC10Policy (Loaded)
open SignerTimeline (Population Event)
open CredentialBinding (Uses)
open SigningFiles (Bytes)
open ClientEcho (Credentials utf8)
open ResponseTokens (Codecs)
open CurlRelease (Reading)
set_option Elab.async false

variable {n : Nat} {files : List Loaded} {codes : List Nat} {entries : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {messages : List Bytes} {enc : Encoding} {chain : UInt16}
  {m : Layout n} {protect : Users} {strict : Bool} {network : Bytes} {p : Population}
  {s : Ledger.State n} {w v : Store} {steps : List (Step p n)} {ts : List Tagged}
  {bs : List (Batch n)} {ps : List Packet} {rows : List Row} {raw : Bytes}
  {c : Codecs} {secrets : Credentials} {idle : List Nat} {texts : List String}


open CodeC10Privacy (Channel)
open WriterCredentials (outputs Screened Confidential Protected)
open WalletRegistry (ids InScope valid)
variable {order : List (Option Channel)} {b : Bytes} {i : Nat}

def test (c : Codecs) (k : Credentials) (rows : List Row) (b : Bytes) :=
  SeedIntervals.check c k b &&
    rows.all fun a => SeedIntervals.check a.policy.forms a.policy.credentials b

/-- Use the same population and protection policy as the linked records.
Screen every complete stream under every policy, including the requested join. -/
def release (enc : Encoding) (protect : Users) (s : Ledger.State n) (steps : List (Step p n))
    (c : Codecs) (secrets : Credentials) (idle : List Nat) (texts : List String)
    (ps : List Packet) (rows : List Row) (order : List (Option Channel)) :=
  (WriterCredentials.release enc s steps c secrets idle texts ps rows order).filter fun raw =>
    valid enc protect p (ids (events steps) idle rows) &&
      (outputs raw ps order).all (test c secrets rows)

theorem accepted :
    release enc protect s steps c secrets idle texts ps rows order = some raw ↔
    WriterCredentials.release enc s steps c secrets idle texts ps rows order = some raw ∧
    valid enc protect p (ids (events steps) idle rows) = true ∧
    ∀ out ∈ outputs raw ps order, SeedIntervals.check c secrets out = true ∧
      ∀ a ∈ rows, SeedIntervals.check a.policy.forms a.policy.credentials out = true := by
  simp only [release,Option.filter_eq_some_iff,Bool.and_eq_true,List.all_eq_true,test]

theorem missing (hit : InScope (events steps) idle rows i)
    (miss : protect (NativeOwnerRules.owner enc (p.verification i)) = false) :
    release enc protect s steps c secrets idle texts ps rows order = none := by
  cases h : release enc protect s steps c secrets idle texts ps rows order with
  | none => rfl
  | some raw =>
    have valid := WalletRegistry.valid_iff.mp (accepted.mp h).2.1
    exact absurd (valid.2.1 i (WalletRegistry.member.mpr hit)) (by simp [miss])

theorem rowProtection
    (history : Linked files codes entries table messages enc chain m protect strict network p
      s w v steps ts bs ps rows)
    (ok : Screened rows b)
    (pass : ∀ a ∈ rows, SeedIntervals.check a.policy.forms a.policy.credentials b = true)
    (hit : ∃ a ∈ rows, i ∈ a.policy.idle) : SeedIntervals.Safe (p.secret i) b := by
  induction history with
  | nil => simp at hit
  | cons recd net released hub rest ih =>
    obtain ⟨a,mem,idx⟩ := hit
    rcases List.mem_cons.mp mem with same|later
    · subst a
      have head := ok _ List.mem_cons_self
      have clear := PrivateCoverage.ready_iff.mp (Bool.and_eq_true_iff.mp head).1
      exact SeedIntervals.safe clear (pass _ List.mem_cons_self) (.inr idx)
    · exact ih (fun a h => ok a (List.mem_cons_of_mem _ h))
        (fun a h => pass a (List.mem_cons_of_mem _ h)) ⟨a,later,idx⟩

structure Safe (p : Population) (es : List (Event p)) (c : Codecs) (k : Credentials)
    (idle : List Nat) (texts : List String) (rows : List Row) (out : Bytes) : Prop where
  privacy : Confidential p es c k idle texts rows out
  profiles : ∀ i, InScope es idle rows i →
    Protected p i out ∧ SeedIntervals.Safe (p.secret i) out

theorem guarded
    (history : Linked files codes entries table messages enc chain m protect strict network p
      s w v steps ts bs ps rows)
    (ok : release enc protect s steps c secrets idle texts ps rows order = some raw)
    (mem : b ∈ outputs raw ps order) :
    Safe p (events steps) c secrets idle texts rows b := by
  obtain ⟨old,_,screens⟩ := accepted.mp ok
  have privacy := WriterCredentials.confidential history old mem
  refine ⟨privacy,fun i hit => ⟨privacy.keys i hit,?_⟩⟩
  obtain ⟨main,localPass⟩ := screens b mem
  rcases hit with active|extra|row
  · exact SeedIntervals.safe privacy.complete main (.inl active)
  · exact SeedIntervals.safe privacy.complete main (.inr extra)
  · exact rowProtection history ((WriterCredentials.accepted.mp old).2.2 b mem).2 localPass row

/-- The leak can span a receipt or channel boundary. The exposed profile
can be idle under the policy of a different receipt. -/
theorem withheld {part view wire msg : Bytes}
    (history : Linked files codes entries table messages enc chain m protect strict network p
      s w v steps ts bs ps rows)
    (original : WriterCredentials.release enc s steps c secrets idle texts ps rows order = some raw)
    (mem : b ∈ outputs raw ps order) (hit : InScope (events steps) idle rows i)
    (pos : List.IsInfix part b) (seen : Reading part view)
    (cut : List.IsInfix wire view) (encoded : SeedCompact.Spells wire msg)
    (leak : List.IsInfix (p.secret i).val msg) :
    release enc protect s steps c secrets idle texts ps rows order = none := by
  cases h : release enc protect s steps c secrets idle texts ps rows order with
  | none => rfl
  | some out =>
    cases Option.some.inj (original.symm.trans (accepted.mp h).1)
    have safe := ((guarded history h mem).profiles i hit).2
    exact False.elim (safe _ _ _ pos seen cut ⟨[],[],by simp⟩ encoded leak)

open Lean in
run_elab do
  for name in #[`WalletScreen.accepted,
      `WalletScreen.missing,
      `WalletScreen.rowProtection,
      `WalletScreen.guarded,
      `WalletScreen.withheld] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WalletScreen
